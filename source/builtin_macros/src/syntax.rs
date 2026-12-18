#![allow(unused_macros)]
use std::collections::BTreeSet;

use crate::EraseGhost;
use crate::internal_attrs::VERUS_INTERNAL;
use crate::rustdoc::env_rustdoc;
use crate::{VstdKind, vstd_kind};
use convert_case::{Case, Casing};
use proc_macro2::Group;
use proc_macro2::Span;
use proc_macro2::TokenStream;
use proc_macro2::TokenTree;
use quote::ToTokens;
use quote::format_ident;
use quote::{quote, quote_spanned};
use syn::token::Comma;
use syn::visit::Visit as SynVisit;
use verus_syn::ExprForLoop;
use verus_syn::Generics;
use verus_syn::parse::{Parse, ParseStream};
use verus_syn::parse_quote_spanned;
use verus_syn::punctuated::Punctuated;
use verus_syn::spanned::Spanned;
use verus_syn::token;
use verus_syn::token::{Brace, Bracket, Paren, Semi};
use verus_syn::visit::Visit as VerusVisit;
use verus_syn::visit_mut::{
    VisitMut, visit_block_mut, visit_expr_loop_mut, visit_expr_mut, visit_expr_while_mut,
    visit_field_mut, visit_impl_item_const_mut, visit_impl_item_fn_mut, visit_item_const_mut,
    visit_item_enum_mut, visit_item_fn_mut, visit_item_static_mut, visit_item_struct_mut,
    visit_item_union_mut, visit_local_mut, visit_specification_mut, visit_trait_item_fn_mut,
};
use verus_syn::{
    AssumeSpecification, AtomicSpec, AtomicallyBlock, Attribute, BareFnArg, BinOp, Block,
    BoundLifetimes, BroadcastUse, DataMode, Decreases, DefaultEnsures, Ensures, Expr, ExprBinary,
    ExprBlock, ExprCall, ExprLit, ExprLoop, ExprMatches, ExprMethodCall, ExprTuple, ExprUnary,
    ExprWhile, Field, FnArg, FnArgKind, FnMode, GenericArgument, GenericParam, Global, Ident,
    ImplItem, ImplItemFn, Invariant, InvariantEnsures, InvariantExceptBreak, InvariantNameSet,
    InvariantNameSetList, InvariantNameSetListCompl, InvariantNameSetSet, Item, ItemBroadcastGroup,
    ItemConst, ItemEnum, ItemFn, ItemImpl, ItemMod, ItemStatic, ItemStruct, ItemTrait, ItemUnion,
    Lifetime, Lit, Local, MatchesOpExpr, MatchesOpToken, Meta, MetaList, ModeSpec, ModeSpecChecked,
    Pat, PatIdent, PatType, Path, PathArguments, Publish, Receiver, Recommends, Requires,
    ReturnType, Returns, Signature, SignatureDecreases, SignatureInvariants, SignatureSpec,
    SignatureSpecAttr, SignatureUnwind, Stmt, Token, TraitItem, TraitItemFn, Type, TypeFnProof,
    TypeFnSpec, TypeParamBound, TypePath, TypeReference, UnOp, Visibility, braced, bracketed,
    parenthesized, parse_macro_input,
};

pub(crate) const VERUS_SPEC: &str = "VERUS_SPEC__";
const VERUS_PARAM: &str = "__verus_param_";

fn take_expr(expr: &mut Expr) -> Expr {
    let dummy: Expr = Expr::Verbatim(TokenStream::new());
    std::mem::replace(expr, dummy)
}

fn take_type(expr: &mut Type) -> Type {
    let dummy: Type = Type::Verbatim(TokenStream::new());
    std::mem::replace(expr, dummy)
}

fn take_pat(pat: &mut Pat) -> Pat {
    let dummy: Pat = Pat::Verbatim(TokenStream::new());
    std::mem::replace(pat, dummy)
}

fn take_ghost<T: Default>(erase_ghost: EraseGhost, dest: &mut T) -> T {
    if erase_ghost.erase() {
        *dest = T::default();
        T::default()
    } else {
        std::mem::take(dest)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum InsideArith {
    None,
    Widen,
    Fixed,
    Int,
}

pub(crate) struct Visitor {
    pub(crate) erase_ghost: EraseGhost,
    // TODO: this should always be true
    use_spec_traits: bool,
    // inside_ghost > 0 means we're currently visiting ghost code
    inside_ghost: u32,
    // inside_pat > 0 means we're currently visiting a pattern
    inside_pat: u32,
    // inside_type > 0 means we're currently visiting a type
    inside_type: u32,
    // inside_external_code > 0 means we're currently visiting an external or external_body body
    inside_external_code: u32,
    // visiting a constant, for which we have to translate ghost code even when erasing
    inside_const: bool,
    // Widen means we're a direct subexpression in an arithmetic expression that will widen the result.
    // (e.g. "x" or "3" in x + 3 or in x < (3), but not in f(x) + g(3)).
    // When we see a constant in inside_arith, we preemptively give it type "int" rather than
    // asking Rust to infer an integer type, since the inference would usually fail.
    // We also use Widen inside "... as typ".
    // It is inherited through parentheses, if/else, match, and blocks.
    // Fixed is used for bitwise operations, where we use Rust's native integer literals
    // rather than an int literal.
    inside_arith: InsideArith,
    // assign_to == true means we're an expression being assigned to by Assign
    assign_to: bool,
    // Add extra verus signature information to the docstring
    pub(crate) rustdoc: bool,
    // The current `Self` type taken from the surrounding impl block
    inside_impl: Option<Box<(Generics, Box<Type>)>>,
    // The current trait as `<Self as Trait<..>>`, taken from the surrounding trait declaration
    inside_trait: Option<TokenStream>,
    // A place to put items that are emitted while visiting
    additional_items: Vec<Item>,
    pub(crate) source_erasure: Option<crate::source_erase::SourceErasure>,
}

// For exec "let pat = init" declarations, recursively find Tracked(x), Ghost(x), x in pat
#[derive(Default)]
struct ExecGhostPatVisitor<'a> {
    inside_ghost: u32,
    tracked: Option<Token![tracked]>,
    ghost: Option<Token![ghost]>,
    x_decls: Vec<Stmt>,
    x_assigns: Vec<Stmt>,
    source_erasure: Option<&'a mut crate::source_erase::SourceErasure>,
    source_temporaries: std::collections::HashMap<String, Ident>,
}

fn ghost_temporary_ident(ident: &Ident, span: Span) -> Ident {
    let name = ident.to_string();
    let name = name.strip_prefix("r#").unwrap_or(&name);
    Ident::new(&format!("verus_tmp_{name}"), Span::mixed_site().located_at(span))
}

fn erased_ghost_constructor_suffix(span: Span) -> TokenStream {
    quote_spanned!(span => ::assume_new_fallback(|| unreachable!()))
}

fn data_mode_attrs(mode: &DataMode) -> Vec<Attribute> {
    match mode {
        DataMode::Default => vec![],
        DataMode::Ghost(token) => {
            vec![mk_verus_attr(token.ghost_token.span, quote! { spec })]
        }
        DataMode::Tracked(token) => {
            vec![mk_verus_attr(token.tracked_token.span, quote! { proof })]
        }
        DataMode::Exec(token) => {
            vec![mk_verus_attr(token.exec_token.span, quote! { exec })]
        }
    }
}

fn path_is_ident(path: &Path, s: &str) -> bool {
    let segments = &path.segments;
    segments.len() == 1 && segments.first().unwrap().ident == s
}

fn path_matches_idents(path: &Path, expected: &[&str]) -> bool {
    let segments = &path.segments;
    segments.len() == expected.len()
        && segments
            .iter()
            .zip(expected.iter())
            .all(|(segment, expected)| segment.ident == *expected)
}

/// A stub keeps ghost item names in scope (e.g., for imports to be valid). Its body panics if called.
///
/// A `cfg` condition may remove a ghost function during verification. We must
/// keep that condition on the exec stub too, otherwise, the placeholder could
/// hide an imported function with the same name, and the compiled program could
/// call a different function (the stub) from the one Verus verified.
///
/// `test` is special because it removes an item from ordinary builds, but copying it would make
/// the test harness run the panicking placeholder so we replace it with `cfg(test)` instead
/// (though I can't think of use cases where ghost code will be marked as #[test]).
/// Remove `ignore` and `should_panic` too, since the placeholder is no longer a test.
/// Preserve all other attributes.
fn filter_ghost_stub_attrs(attrs: &mut Vec<Attribute>) {
    /// Rewrite an attribute, returning false if it should be removed.
    fn rewrite_attribute(meta: &mut Meta) -> bool {
        match meta {
            Meta::Path(path) if path_is_ident(path, "test") => {
                *meta = parse_quote_spanned!(path.span() => cfg(test));
                true
            }
            _ if path_is_ident(meta.path(), "ignore")
                || path_is_ident(meta.path(), "should_panic") =>
            {
                false
            }
            Meta::List(list) if path_is_ident(&list.path, "cfg_attr") => {
                let parsed = list.parse_args_with(|input: ParseStream| {
                    // Copy the condition unchanged; only the attributes need rewriting.
                    let mut condition = TokenStream::new();
                    while !input.peek(Token![,]) {
                        condition.extend([input.parse::<TokenTree>()?]);
                    }
                    input.parse::<Token![,]>()?;
                    let nested_attrs = Punctuated::<Meta, Token![,]>::parse_terminated(input)?;
                    Ok((condition, nested_attrs))
                });
                // Leave attributes we cannot parse unchanged. An outer cfg_attr may
                // disable them; otherwise rustc can report the error.
                let Ok((condition, nested_attrs)) = parsed else { return true };
                if condition.is_empty() {
                    return true;
                }
                let mut nested_attrs: Vec<_> = nested_attrs.into_iter().collect();
                nested_attrs.retain_mut(rewrite_attribute);
                list.tokens = quote! { #condition, #(#nested_attrs),* };
                !nested_attrs.is_empty()
            }
            _ => true,
        }
    }

    attrs.retain_mut(|attr| rewrite_attribute(&mut attr.meta));
}

fn split_off_proof_note_attrs(attrs: Vec<Attribute>) -> (Vec<Attribute>, Vec<Attribute>) {
    let (mut proof_note_attrs, other_attrs): (Vec<Attribute>, Vec<Attribute>) =
        attrs.into_iter().partition(|attr| {
            path_matches_idents(&attr.path(), &["verifier", "proof_note"])
                || path_matches_idents(&attr.path(), &["verifier", "custom_err"])
        });
    for attr in &mut proof_note_attrs {
        attr.style = verus_syn::AttrStyle::Outer;
    }
    (proof_note_attrs, other_attrs)
}

fn wrap_expr_with_attrs(expr: Expr, attrs: Vec<Attribute>) -> Expr {
    if attrs.is_empty() {
        return expr;
    }
    Expr::Paren(verus_syn::ExprParen {
        attrs,
        paren_token: Paren(expr.span()),
        expr: Box::new(expr),
    })
}

pub(crate) fn into_spans(span: Span) -> proc_macro2::extra::DelimSpan {
    let mut group = proc_macro2::Group::new(proc_macro2::Delimiter::None, TokenStream::new());
    group.set_span(span);
    group.delim_span()
}

macro_rules! stmt_with_semi {
    ($b:ident, $span:expr => $($tok:tt)*) => {
        {
            let sp = $span;
            let $b = crate::syntax::Builtin(sp);
            stmt_with_semi!{ sp => $($tok)* }
        }
    };
    ($span:expr => $($tok:tt)*) => {
        ::verus_syn::Stmt::Expr(
            ::verus_syn::Expr::Verbatim(quote_spanned!{ $span => $($tok)* }),
            Some(::verus_syn::token::Semi { spans: [ $span ] }),
        )
    };
}

macro_rules! quote_verbatim {
    ($b: ident, $span:expr, $attrs:tt => $($tok:tt)*) => {
        {
            let sp = $span;
            let $b = crate::syntax::Builtin(sp);
            quote_verbatim!{ $span, $attrs => $($tok)* }
        }
    };
    ($span:expr, $attrs:tt => $($tok:tt)*) => {
        Expr::Verbatim(quote_spanned!{ $span => #(#$attrs)* $($tok)* })
    }
}

macro_rules! quote_spanned_builtin {
    ($b:ident, $span:expr => $($tt:tt)*) => {
        {
            let sp = $span;
            let $b = crate::syntax::Builtin(sp);
            ::quote::quote_spanned!{ sp => $($tt)* }
        }
    }
}

macro_rules! parse_quote_spanned_builtin {
    ($b:ident, $span:expr => $($tt:tt)*) => {
        {
            let sp = $span;
            let $b = crate::syntax::Builtin(sp);
            ::verus_syn::parse_quote_spanned!{ sp => $($tt)* }
        }
    }
}

macro_rules! quote_spanned_builtin_builtin_macros {
    ($b:ident, $m:ident, $span:expr => $($tt:tt)*) => {
        {
            let sp = $span;
            let $b = crate::syntax::Builtin(sp);
            let $m = crate::syntax::BuiltinMacros(sp);
            ::quote::quote_spanned!{ sp => $($tt)* }
        }
    }
}

macro_rules! quote_spanned_builtin_builtin_macros_vstd {
    ($b:ident, $m:ident, $v:ident, $span:expr => $($tt:tt)*) => {
        {
            let sp = $span;
            let $b = crate::syntax::Builtin(sp);
            let $m = crate::syntax::BuiltinMacros(sp);
            let $v = crate::syntax::Vstd(sp);
            ::quote::quote_spanned!{ sp => $($tt)* }
        }
    }
}

macro_rules! parse_quote_spanned_builtin_builtin_macros_vstd {
    ($b:ident, $m:ident, $v:ident, $span:expr => $($tt:tt)*) => {
        {
            let sp = $span;
            let $b = crate::syntax::Builtin(sp);
            let $m = crate::syntax::BuiltinMacros(sp);
            let $v = crate::syntax::Vstd(sp);
            ::verus_syn::parse_quote_spanned!{ sp => $($tt)* }
        }
    }
}

macro_rules! quote_spanned_builtin_vstd {
    ($b:ident, $v:ident, $span:expr => $($tt:tt)*) => {
        {
            let sp = $span;
            let $b = crate::syntax::Builtin(sp);
            let $v = crate::syntax::Vstd(sp);
            ::quote::quote_spanned!{ sp => $($tt)* }
        }
    }
}

macro_rules! parse_quote_spanned_builtin_vstd {
    ($b:ident, $v:ident, $span:expr => $($tt:tt)*) => {
        {
            let sp = $span;
            let $b = crate::syntax::Builtin(sp);
            let $v = crate::syntax::Vstd(sp);
            ::verus_syn::parse_quote_spanned!{ sp => $($tt)* }
        }
    }
}

macro_rules! quote_vstd {
    ($b:ident => $($tt:tt)*) => {
        {
            let sp = ::proc_macro2::Span::call_site();
            let $b = crate::syntax::Vstd(sp);
            ::quote::quote!{ $($tt)* }
        }
    }
}

macro_rules! quote_builtin {
    ($b:ident => $($tt:tt)*) => {
        {
            let sp = ::proc_macro2::Span::call_site();
            let $b = crate::syntax::Builtin(sp);
            ::quote::quote!{ $($tt)* }
        }
    }
}

macro_rules! quote_spanned_vstd {
    ($b:ident, $span:expr => $($tt:tt)*) => {
        {
            let sp = $span;
            let $b = crate::syntax::Vstd(sp);
            ::quote::quote_spanned!{ sp => $($tt)* }
        }
    }
}

macro_rules! parse_quote_spanned_vstd {
    ($b:ident, $span:expr => $($tt:tt)*) => {
        {
            let sp = $span;
            let $b = crate::syntax::Vstd(sp);
            ::verus_syn::parse_quote_spanned!{ sp => $($tt)* }
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum ProofFnUsage {
    FnOnce,
    FnMut,
    Fn,
}

impl Default for ProofFnUsage {
    fn default() -> Self {
        ProofFnUsage::Fn
    }
}

#[derive(Default)]
struct ProofFnOptions {
    usage: ProofFnUsage,
    req_ens: Option<Type>,
    copy: bool,
    send: bool,
    sync: bool,
    opens: bool,
}

enum ProofFnTypeArg {
    Usage(ProofFnUsage),
    ReqEns(Option<Box<Type>>),
    Copy,
    Send,
    Sync,
    Opens,
    Tracked,
    Ghost,
    Zero,
}

const PROOF_FN_ONCE: u8 = 1;
const PROOF_FN_MUT: u8 = 2;
const PROOF_FN: u8 = 3;
const PROOF_FN_COPY: u8 = 4;
const PROOF_FN_SEND: u8 = 5;
const PROOF_FN_SYNC: u8 = 6;
const PROOF_FN_OPENS: u8 = 7;

impl ProofFnTypeArg {
    fn to_type(&self, span: Span) -> Type {
        let (s, n) = match self {
            ProofFnTypeArg::Usage(ProofFnUsage::FnOnce) => (None, Some(PROOF_FN_ONCE)),
            ProofFnTypeArg::Usage(ProofFnUsage::FnMut) => (None, Some(PROOF_FN_MUT)),
            ProofFnTypeArg::Usage(ProofFnUsage::Fn) => (None, Some(PROOF_FN)),
            ProofFnTypeArg::ReqEns(Some(_)) => (Some("RqEn".to_string()), None),
            ProofFnTypeArg::ReqEns(None) => (None, None),
            ProofFnTypeArg::Copy => (None, Some(PROOF_FN_COPY)),
            ProofFnTypeArg::Send => (None, Some(PROOF_FN_SEND)),
            ProofFnTypeArg::Sync => (None, Some(PROOF_FN_SYNC)),
            ProofFnTypeArg::Opens => (None, Some(PROOF_FN_OPENS)),
            ProofFnTypeArg::Tracked => (Some("Trk".to_string()), None),
            ProofFnTypeArg::Ghost => (None, None),
            ProofFnTypeArg::Zero => (None, Some(0)),
        };
        let s = s.map(|s| format_ident!("{}", s));
        let stream = match (self, s, n) {
            (ProofFnTypeArg::ReqEns(t), Some(s), None) => {
                quote_spanned_builtin!(verus_builtin, span => #verus_builtin::#s<#t>)
            }
            (_, Some(s), _) => {
                quote_spanned_builtin!(verus_builtin, span => #verus_builtin::#s)
            }
            (_, _, Some(n)) => {
                quote_spanned!(span => #n)
            }
            (_, None, None) => {
                quote_spanned!(span => ())
            }
        };
        Type::Verbatim(stream)
    }
}

impl ProofFnOptions {
    fn parse<'a>(iter: impl Iterator<Item = &'a verus_syn::PathSegment>) -> Result<Self, String> {
        let mut options = ProofFnOptions::default();
        for path in iter {
            use verus_syn::{GenericArgument, PathArguments};
            match (path.ident.to_string().as_str(), &path.arguments) {
                ("Once", PathArguments::None) if options.usage == ProofFnUsage::Fn => {
                    options.usage = ProofFnUsage::FnOnce;
                }
                ("Mut", PathArguments::None) if options.usage == ProofFnUsage::Fn => {
                    options.usage = ProofFnUsage::FnMut;
                }
                ("ReqEns", PathArguments::AngleBracketed(args))
                    if options.req_ens.is_none()
                        && args.colon2_token.is_none()
                        && args.args.len() == 1
                        && matches!(args.args[0], GenericArgument::Type(_)) =>
                {
                    match &args.args[0] {
                        GenericArgument::Type(t) => options.req_ens = Some(t.clone()),
                        _ => unreachable!(),
                    }
                }
                ("Copy", PathArguments::None) if !options.copy => options.copy = true,
                ("Send", PathArguments::None) if !options.send => options.send = true,
                ("Sync", PathArguments::None) if !options.sync => options.sync = true,
                ("OpensInvariants", PathArguments::None) if !options.opens => options.opens = true,
                _ => {
                    return Err(format!("unexpected option {}", path.ident));
                }
            }
        }
        Ok(options)
    }

    fn parse_opt(opt: &Option<verus_syn::FnProofOptions>) -> Result<Self, String> {
        if let Some(opt) = opt {
            Self::parse(opt.options.iter())
        } else {
            Ok(ProofFnOptions::default())
        }
    }

    fn to_types(&self, span: Span) -> (Type, Type, Type, Type, Type, Type) {
        let usage = ProofFnTypeArg::Usage(self.usage).to_type(span);
        let req_ens = match &self.req_ens {
            None => ProofFnTypeArg::ReqEns(None).to_type(span),
            Some(t) => ProofFnTypeArg::ReqEns(Some(Box::new(t.clone()))).to_type(span),
        };
        let f = |b: bool, arg: ProofFnTypeArg| {
            (if b { arg } else { ProofFnTypeArg::Zero }).to_type(span)
        };
        let copy = f(self.copy, ProofFnTypeArg::Copy);
        let send = f(self.send, ProofFnTypeArg::Send);
        let sync = f(self.sync, ProofFnTypeArg::Sync);
        let opens = f(self.opens, ProofFnTypeArg::Opens);
        (usage, req_ens, copy, send, sync, opens)
    }
}

fn proof_fn_track_to_type(span: Span, is_tracked: bool) -> Type {
    let arg = if is_tracked { ProofFnTypeArg::Tracked } else { ProofFnTypeArg::Ghost };
    arg.to_type(span)
}

fn proof_fn_tracks_to_type(span: Span, tracks: impl Iterator<Item = bool>) -> Type {
    // build a tuple type (t1, ..., tn)
    // where each tk is Trk or ()
    let mut elems = Punctuated::new();
    for tracked in tracks {
        elems.push(proof_fn_track_to_type(span, tracked));
    }
    let paren_token = Paren { span: into_spans(span) };
    Type::Tuple(verus_syn::TypeTuple { paren_token, elems })
}

pub(crate) fn rewrite_exe_pat(pat: &mut Pat) -> (Vec<Stmt>, Vec<Stmt>) {
    let mut visit_pat = ExecGhostPatVisitor::default();

    visit_pat.visit_pat_mut(pat);
    let ExecGhostPatVisitor { x_decls, x_assigns, .. } = visit_pat;
    return (x_decls, x_assigns);
}

pub(crate) fn rewrite_exe_pat_source(
    pat: &mut Pat,
    source: &mut crate::source_erase::SourceErasure,
) {
    ExecGhostPatVisitor { source_erasure: Some(source), ..Default::default() }.visit_pat_mut(pat);
}

pub(crate) fn rewrite_args_unwrap_ghost_tracked(
    erase_ghost: &EraseGhost,
    arg: &mut FnArg,
    source: Option<&mut crate::source_erase::SourceErasure>,
) -> Vec<Stmt> {
    // Check for Ghost(x) or Tracked(x) argument
    let mut unwrap_ghost_tracked = Vec::new();
    if let FnArgKind::Typed(PatType { pat, .. }) = &mut arg.kind {
        let pat = &mut **pat;
        let mut tracked_wrapper = false;
        let mut wrapped_pat_id = None;
        if let Pat::TupleStruct(tup) = &*pat {
            let ghost_wrapper = path_is_ident(&tup.path, "Ghost");
            tracked_wrapper = path_is_ident(&tup.path, "Tracked");
            if (ghost_wrapper || tracked_wrapper) && tup.elems.len() == 1 {
                if let Pat::Ident(id) = &tup.elems[0] {
                    wrapped_pat_id = Some(id.clone());
                }
            }
        }
        if let Some(mut wrapped_pat_id) = wrapped_pat_id {
            // Change
            //   fn f(x: Tracked<T>) {
            // to
            //   fn f(verus_tmp_x: Tracked<T>) {
            //       #[verus::internal(header_unwrap_parameter)] let t;
            //       #[verifier::proof_block] { t = verus_tmp_x.get() };
            let span = pat.span();
            let x = wrapped_pat_id.ident;
            let tmp_id = ghost_temporary_ident(&x, pat.span());
            wrapped_pat_id.ident = tmp_id.clone();
            let mut lowered = Pat::Ident(wrapped_pat_id);
            if let (Some(source), Pat::TupleStruct(original)) = (source, &*pat) {
                source.record_ghost_pattern(original, &mut lowered, &mut Default::default());
            }
            *pat = lowered;
            if erase_ghost.keep() {
                unwrap_ghost_tracked.push(stmt_with_semi!(
                    span => #[#VERUS_INTERNAL(header_unwrap_parameter)] let #x));
                if tracked_wrapper {
                    unwrap_ghost_tracked.push(stmt_with_semi!(
                        span => #[verifier::proof_block] { #x = #tmp_id.get() }));
                } else {
                    unwrap_ghost_tracked.push(stmt_with_semi!(
                        span => #[verifier::proof_block] { #x = #tmp_id.view() }));
                }
            }
        }
    }
    unwrap_ghost_tracked
}

/// Remove lifetime parameters from types for spec-mode code
///
/// Verus does not check the lifetimes in spec-mode code, but every lifetime
/// annotation used in a type must still resolve to a binder. This means, even
/// in spec-mode code, types like `&'a T` or `Foo<'a>` can only be used when
/// a binder for `'a` is in scope.
///
/// This helper rewrites types such that they can be used freely in spec-mode
/// code, either by removing lifetimes or replacing them with `'static`.
struct GhostLifetimeRewriter {
    scopes: Vec<BTreeSet<Lifetime>>,
    removed: BTreeSet<Lifetime>,
    error_spans: Vec<Span>,
}

impl GhostLifetimeRewriter {
    fn new() -> Self {
        Self { scopes: Vec::new(), removed: BTreeSet::new(), error_spans: Vec::new() }
    }

    fn push_scope(&mut self) {
        self.scopes.push(Default::default());
    }

    fn pop_scope(&mut self) {
        debug_assert!(self.scopes.pop().is_some());
    }

    fn bind(&mut self, lifetime: Lifetime) {
        self.scopes.last_mut().unwrap().insert(lifetime);
    }

    fn has_bound_for(&self, lifetime: &Lifetime) -> bool {
        self.scopes.iter().any(|set| set.contains(&lifetime))
    }

    fn handle_bound_lifetimes(&mut self, bound_lifetimes: &mut BoundLifetimes) {
        for generic_param in bound_lifetimes.lifetimes.iter_mut() {
            let GenericParam::Lifetime(lifetime_param) = generic_param else {
                // The `for<..>` binder only supports lifetime parameters in Rust
                // https://doc.rust-lang.org/stable/reference/trait-bounds.html#higher-ranked-trait-bounds
                continue;
            };

            lifetime_param.bounds.clear();
            lifetime_param.colon_token = None;
            self.bind(lifetime_param.lifetime.clone());
        }
    }

    fn rewrite_type_param_bounds<P>(&mut self, bounds: &mut Punctuated<TypeParamBound, P>) {
        bounds.retain_mut(|bound, _| match bound {
            TypeParamBound::Trait(trait_bound) => {
                self.push_scope();
                if let Some(bound_lifetimes) = &mut trait_bound.lifetimes {
                    self.handle_bound_lifetimes(bound_lifetimes);
                }
                self.rewrite_path(&mut trait_bound.path);
                self.pop_scope();
                true
            }
            TypeParamBound::Lifetime(_) | TypeParamBound::PreciseCapture(_) => {
                // We can simply remove extraneous lifetime bounds
                false
            }
            TypeParamBound::Verbatim(_) => {
                // Since this could contain macro calls,
                // there is not much we can do here.
                self.error_spans.push(bound.span());
                true
            }
            _ => unreachable!(),
        });
    }

    fn rewrite_generic_arguments<P>(
        &mut self,
        generic_arguments: &mut Punctuated<GenericArgument, P>,
    ) {
        for generic_argument in generic_arguments.iter_mut() {
            match generic_argument {
                GenericArgument::Lifetime(lifetime) => {
                    if !self.has_bound_for(lifetime) {
                        self.removed.insert(lifetime.clone());
                        *lifetime = parse_quote_spanned!(lifetime.span() => 'static);
                    }
                }
                GenericArgument::Type(ty) => self.rewrite_type(ty),
                GenericArgument::Const(_) => {}
                GenericArgument::AssocType(assoc_type) => self.rewrite_type(&mut assoc_type.ty),
                GenericArgument::AssocConst(_) => {}
                GenericArgument::Constraint(constraint) => {
                    self.rewrite_type_param_bounds(&mut constraint.bounds)
                }
                _ => unreachable!(),
            }
        }
    }

    fn rewrite_path(&mut self, path: &mut Path) {
        for path_segment in &mut path.segments {
            match &mut path_segment.arguments {
                PathArguments::None => continue,
                PathArguments::AngleBracketed(inner) => {
                    self.rewrite_generic_arguments(&mut inner.args)
                }
                PathArguments::Parenthesized(inner) => {
                    for arg_ty in inner.inputs.iter_mut() {
                        self.rewrite_type(arg_ty);
                    }
                    if let ReturnType::Type(.., ret_ty) = &mut inner.output {
                        self.rewrite_type(ret_ty);
                    }
                }
            }
        }
    }

    fn rewrite_type(&mut self, ty: &mut Type) {
        match ty {
            Type::Array(type_array) => self.rewrite_type(&mut type_array.elem),
            Type::BareFn(type_bare_fn) => {
                self.push_scope();
                if let Some(bound_lifetimes) = &mut type_bare_fn.lifetimes {
                    self.handle_bound_lifetimes(bound_lifetimes);
                }
                for arg in type_bare_fn.inputs.iter_mut() {
                    self.rewrite_type(&mut arg.ty);
                }
                if let ReturnType::Type(.., ret_ty) = &mut type_bare_fn.output {
                    self.rewrite_type(ret_ty);
                }
                self.pop_scope();
            }
            Type::Group(type_group) => self.rewrite_type(&mut type_group.elem),
            Type::ImplTrait(type_impl_trait) => {
                self.rewrite_type_param_bounds(&mut type_impl_trait.bounds);
            }
            Type::Infer(_) => {}
            Type::Macro(_) => {
                // There is nothing we can realistically do here, because macros are
                // not hygienic for lifetimes, i.e. the following is valid Rust code:
                // ```
                // macro_rules! my_type {
                //     () => { &'a () }
                // }
                //
                // fn example<'a>(_x: my_type!()) {}
                // ```
                // and because the arguments to a macro call could be a completely
                // arbitrary token stream that uses the lifetime-or-label token
                // for something other than lifetimes.
                self.error_spans.push(ty.span());
            }
            Type::Never(_) => {}
            Type::Paren(type_paren) => self.rewrite_type(&mut type_paren.elem),
            Type::Path(type_path) => {
                if let Some(qself) = &mut type_path.qself {
                    self.rewrite_type(&mut qself.ty);
                }
                self.rewrite_path(&mut type_path.path);
            }
            Type::Ptr(type_ptr) => self.rewrite_type(&mut type_ptr.elem),
            Type::Reference(type_reference) => {
                if type_reference.lifetime.as_ref().is_none_or(|lt| !self.has_bound_for(lt)) {
                    if let Some(lifetime) = type_reference.lifetime.clone() {
                        self.removed.insert(lifetime.clone());
                    }

                    let span = type_reference.and_token.span();
                    type_reference.lifetime = Some(parse_quote_spanned!(span => 'static));
                }
                self.rewrite_type(&mut type_reference.elem)
            }
            Type::Slice(type_slice) => self.rewrite_type(&mut type_slice.elem),
            Type::TraitObject(type_trait_object) => {
                self.rewrite_type_param_bounds(&mut type_trait_object.bounds);
            }
            Type::Tuple(type_tuple) => {
                for elem in type_tuple.elems.iter_mut() {
                    self.rewrite_type(elem);
                }
            }
            Type::Verbatim(_) => {
                // Since this could contain macro calls,
                // there is once again nothing we can do here.
                self.error_spans.push(ty.span());
            }
            Type::FnSpec(type_fn_spec) => {
                for arg in type_fn_spec.inputs.iter_mut() {
                    self.rewrite_type(&mut arg.ty);
                }
                if let ReturnType::Type(.., ret_ty) = &mut type_fn_spec.output {
                    self.rewrite_type(ret_ty);
                }
            }
            Type::FnProof(type_fn_proof) => {
                self.push_scope();
                if let Some(generics) = &mut type_fn_proof.generics {
                    self.rewrite_generic_arguments(&mut generics.args);
                }
                for arg in type_fn_proof.inputs.iter_mut() {
                    self.rewrite_type(&mut arg.arg.ty);
                }
                if let ReturnType::Type(.., ret_ty) = &mut type_fn_proof.output {
                    self.rewrite_type(ret_ty);
                }
                self.pop_scope();
            }
            _ => unreachable!(),
        }
    }
}

impl Visitor {
    fn take_ghost<T: Default + ToTokens>(&mut self, dest: &mut T) -> T {
        self.record_erasure(dest);
        take_ghost(self.erase_ghost, dest)
    }

    fn maybe_erase_expr(&self, span: Span, e: Expr) -> Expr {
        if self.erase_ghost.erase() { Expr::Verbatim(quote_spanned!(span => {})) } else { e }
    }

    fn filter_attrs(&mut self, attrs: &mut Vec<Attribute>) {
        if self.source_erasure.is_some() {
            return;
        }
        if self.erase_ghost.erase_all() {
            // Remove verus:: and verifier:: attributes to make it easier for
            // standard rustc to compile the code
            attrs.retain(|attr| {
                let prefix = attr.path().segments[0].ident.to_string();
                prefix != "verus" && prefix != "verifier"
            });
        }
    }

    fn visit_loop_spec(&mut self, spec: &mut verus_syn::LoopSpec) {
        let mut visit_spec = |exprs: &mut verus_syn::Specification| {
            for expr in exprs.exprs.iter_mut() {
                self.visit_expr_mut(expr);
            }
        };
        if let Some(exprs) = spec.invariants.as_mut() {
            visit_spec(&mut exprs.exprs);
        }
        if let Some(exprs) = spec.invariant_except_breaks.as_mut() {
            visit_spec(&mut exprs.exprs);
        }
        if let Some(exprs) = spec.ensures.as_mut() {
            visit_spec(&mut exprs.exprs);
        }
        if let Some(exprs) = spec.decreases.as_mut() {
            visit_spec(&mut exprs.exprs);
        }
    }

    fn resolve_receiver(&self, receiver: &Receiver, name: &Ident) -> PatType {
        match &receiver.colon_token {
            None => {
                let Some((_, ty)) = self.inside_impl.as_deref() else {
                    let span = receiver.span();
                    let err = "cannot resolve type of `self` in function definition";
                    return parse_quote_spanned!(span => _: ::core::compile_error!(#err));
                };

                let mut ty = ty.clone();
                let mut rec_mut = receiver.mutability.clone();
                if let Some((and_token, lifetime)) = receiver.reference.clone() {
                    ty = Box::new(Type::Reference(TypeReference {
                        and_token,
                        lifetime,
                        mutability: rec_mut.take(),
                        elem: ty,
                    }));
                }

                let pat_ident = verus_syn::PatIdent {
                    attrs: Vec::new(),
                    by_ref: None,
                    mutability: rec_mut,
                    ident: name.clone(),
                    subpat: None,
                };

                PatType {
                    attrs: receiver.attrs.clone(),
                    pat: Box::new(Pat::Ident(pat_ident)),
                    colon_token: parse_quote_spanned!(receiver.span() => :),
                    ty,
                }
            }

            Some(_colon) => todo!(),
        }
    }

    fn inv_name_set_to_mask_expr(&mut self, set: InvariantNameSet) -> TokenStream {
        match set {
            InvariantNameSet::Any(any) => {
                quote_spanned_builtin!(verus_builtin, any.span() =>
                    #verus_builtin::inv_mask_any()
                )
            }

            InvariantNameSet::None(none) => {
                quote_spanned_builtin!(verus_builtin, none.span() =>
                    #verus_builtin::inv_mask_none()
                )
            }

            InvariantNameSet::List(InvariantNameSetList { bracket_token, mut exprs }) => {
                for expr in exprs.iter_mut() {
                    self.visit_expr_mut(expr);
                }

                quote_spanned_builtin!(verus_builtin, bracket_token.span.join() =>
                    #verus_builtin::inv_mask_list([#exprs])
                )
            }

            InvariantNameSet::ListCompl(InvariantNameSetListCompl {
                bracket_token,
                mut exprs,
                ..
            }) => {
                for expr in exprs.iter_mut() {
                    self.visit_expr_mut(expr);
                }

                quote_spanned_builtin!(verus_builtin, bracket_token.span.join() =>
                    #verus_builtin::inv_mask_list_compl([#exprs])
                )
            }

            InvariantNameSet::Set(InvariantNameSetSet { mut expr }) => {
                self.visit_expr_mut(&mut expr);
                let typ = quote_vstd! { vstd => #vstd::iset::ISet<#vstd::prelude::int> };
                quote_spanned_builtin!(verus_builtin, expr.span() =>
                    #verus_builtin::inv_mask_set::<_, #typ>(#expr)
                )
            }
        }
    }

    fn handle_atomic_spec(
        &mut self,
        sig: &mut Signature,
        vis: Option<&Visibility>,
        stmts: &mut Vec<Stmt>,
    ) -> Option<(verus_syn::Ident, verus_syn::PermClause)> {
        let Some(atomic_spec) = sig.spec.atomic_spec.take() else { return None };
        let full_span = atomic_spec.span();

        fn replace_self_with_ident(stream: TokenStream, ident: &Ident) -> TokenStream {
            stream
                .into_iter()
                .map(|tt| match tt {
                    TokenTree::Ident(curr) if curr == "self" => {
                        let mut ident = ident.clone();
                        ident.set_span(curr.span());
                        TokenTree::Ident(ident)
                    }

                    TokenTree::Group(group) => {
                        let inner = replace_self_with_ident(group.stream(), ident);
                        let group = Group::new(group.delimiter(), inner);
                        TokenTree::Group(group)
                    }

                    token => token,
                })
                .collect()
        }

        let AtomicSpec {
            atomic_update,
            type_clause,
            perm_clause,
            requires,
            ensures,
            outer_mask,
            inner_mask,
            ..
        } = atomic_spec;

        let mut old_ty = TokenStream::new();
        let mut new_ty = TokenStream::new();
        perm_clause.old_perms.to_type_tokens(&mut old_ty);
        perm_clause.new_perms.to_type_tokens(&mut new_ty);

        let pred_ident = match type_clause {
            Some(clause) => clause.ident,
            None => {
                let mut pred_name = sig.ident.to_string().to_case(Case::Pascal);
                pred_name.push_str("AtomicUpdatePredicate");
                Ident::new(&pred_name, sig.ident.span())
            }
        };

        let mut args_ty_tokens = TokenStream::new();
        let mut args_pat_tokens = TokenStream::new();
        let mut args_use_tokens = TokenStream::new();
        let mut args_full_tokens = TokenStream::new();

        let mut self_ident = None;
        let mut rewriter = GhostLifetimeRewriter::new();
        for (k, pair) in sig.inputs.pairs().enumerate() {
            let (fn_arg, comma) = pair.into_tuple();
            match &fn_arg.kind {
                FnArgKind::Typed(pat_type) => {
                    let mut pat_ty = pat_type.ty.clone();
                    rewriter.rewrite_type(&mut pat_ty);

                    if let Type::ImplTrait(..) = &*pat_ty {
                        let error_span = pat_ty.span();
                        let name = format!("_IMPL_TRAIT_ERROR_{k}");
                        let ident = Ident::new(&name, error_span);
                        self.additional_items.push(parse_quote_spanned!(
                            error_span => const #ident: () = compile_error!(
                                "impl-trait in argument position is not \
                                supported for logically atomic functions; \
                                please use generics and trait bounds instead"
                            );
                        ));
                    }

                    pat_type.pat.to_tokens(&mut args_use_tokens);
                    pat_type.pat.to_tokens(&mut args_pat_tokens);
                    pat_type.pat.to_tokens(&mut args_full_tokens);

                    pat_type.colon_token.to_tokens(&mut args_full_tokens);

                    pat_ty.to_tokens(&mut args_ty_tokens);
                    pat_ty.to_tokens(&mut args_full_tokens);
                }

                FnArgKind::Receiver(receiver) => {
                    if self.inside_impl.is_none() {
                        let err = "failed to resolve `self` type; \
                            make sure the `verus!` macro is applied to \
                            the entire impl block, not just this method";
                        self.additional_items.push(parse_quote_spanned!(
                            receiver.self_token.span() =>
                                const _FAILED_TO_RESOLVE_SELF: () = ::core::compile_error!(#err);
                        ));
                        return None;
                    }

                    let ident = Ident::new("this", receiver.self_token.span());
                    let mut pat_type = self.resolve_receiver(receiver, &ident);
                    rewriter.rewrite_type(&mut pat_type.ty);
                    self_ident = Some(ident);

                    receiver.self_token.to_tokens(&mut args_use_tokens);
                    pat_type.pat.to_tokens(&mut args_pat_tokens);
                    pat_type.pat.to_tokens(&mut args_full_tokens);

                    pat_type.colon_token.to_tokens(&mut args_full_tokens);

                    pat_type.ty.to_tokens(&mut args_ty_tokens);
                    pat_type.ty.to_tokens(&mut args_full_tokens);
                }
            };

            comma.to_tokens(&mut args_ty_tokens);
            comma.to_tokens(&mut args_pat_tokens);
            comma.to_tokens(&mut args_use_tokens);
            comma.to_tokens(&mut args_full_tokens);
        }

        let mut generics = self
            .inside_impl
            .as_deref()
            .map(|(generics, _type)| generics.clone())
            .unwrap_or_default();
        generics.params.extend(sig.generics.params.clone());
        if let Some(where_clause) = &sig.generics.where_clause {
            generics.make_where_clause().predicates.extend(where_clause.predicates.clone());
        }

        let mut generics_stripped = generics.clone();
        let mut residual_lifetimes_count = 0;
        generics_stripped.params.retain_mut(|param, _| match param {
            GenericParam::Lifetime(lifetime_param) => {
                let removed = rewriter.removed.contains(&lifetime_param.lifetime);
                residual_lifetimes_count += usize::from(!removed);
                false
            }
            GenericParam::Type(type_param) => {
                type_param.bounds.clear();
                true
            }
            GenericParam::Const(_) => true,
        });

        if residual_lifetimes_count > 0 {
            for (k, error_span) in rewriter.error_spans.into_iter().enumerate() {
                let name = format!("_LIFETIME_REWRITE_ERROR_{k}");
                let ident = Ident::new(&name, error_span);
                self.additional_items.push(parse_quote_spanned!(
                    error_span => const #ident: () = compile_error!(
                        "failed to remove lifetimes from type"
                    );
                ));
            }
        }

        let (impl_generics, _, where_clause) = generics.split_for_impl();
        let (impl_generics_stripped, ty_generics_stripped, _) = generics_stripped.split_for_impl();
        let type_params = generics.type_params().map(|param| &param.ident).collect::<Vec<_>>();

        self.additional_items.push(parse_quote_spanned!(full_span =>
            #[verifier::external_body]
            #(#[verifier::reject_recursive_types(#type_params)])*
            #vis struct #pred_ident #impl_generics_stripped {
                _marker: ::core::marker::PhantomData<( #(#type_params,)* )>,
            }
        ));

        let mut old_pat = TokenStream::new();
        let mut new_pat = TokenStream::new();
        perm_clause.old_perms.to_pattern_tokens(&mut old_pat);
        perm_clause.new_perms.to_pattern_tokens(&mut new_pat);

        let mut atomic_req = quote!(true);
        let mut atomic_ens = quote!(true);

        if let Some(requires) = &requires {
            for req in &requires.exprs.exprs {
                quote_spanned!(requires.token.span => && ( #req )).to_tokens(&mut atomic_req);
            }
        }

        if let Some(ensures) = &ensures {
            for ens in &ensures.exprs.exprs {
                quote_spanned!(ensures.token.span => && ( #ens )).to_tokens(&mut atomic_ens);
            }
        }

        if let Some(ident) = &self_ident {
            args_pat_tokens = replace_self_with_ident(args_pat_tokens, ident);
            args_full_tokens = replace_self_with_ident(args_full_tokens, ident);
            atomic_req = replace_self_with_ident(atomic_req, ident);
            atomic_ens = replace_self_with_ident(atomic_ens, ident);
        }

        self.additional_items.push(parse_quote_spanned_vstd!(vstd, full_span =>
            impl #impl_generics #pred_ident #ty_generics_stripped #where_clause {
                #[allow(private_interfaces)]
                pub open spec fn args(self, #args_full_tokens ) -> ::core::primitive::bool {
                    #vstd::atomic::pred_args::< Self, ( #args_ty_tokens ) >(self)
                        == ( #args_pat_tokens )
                }
            }
        ));

        let mut impl_members = quote_spanned_vstd!(vstd, full_span =>
            open spec fn req(self, #old_pat: #old_ty) -> ::core::primitive::bool {
                let ( #args_pat_tokens ) = #vstd::atomic::pred_args::< #pred_ident #ty_generics_stripped , ( #args_ty_tokens ) >(self);
                #atomic_req
            }

            open spec fn ens(self, #old_pat: #old_ty, #new_pat: #new_ty) -> ::core::primitive::bool {
                let ( #args_pat_tokens ) = #vstd::atomic::pred_args::< #pred_ident #ty_generics_stripped , ( #args_ty_tokens ) >(self);
                #atomic_ens
            }
        );

        // The `outer_mask` and `inner_mask` functions have a default implementation,
        // so we can select the default behavior by not generating anything

        if let Some(outer_mask) = outer_mask {
            let mask_expr = self.inv_name_set_to_mask_expr(outer_mask.set);
            let fn_tokens = &quote_spanned_vstd!(vstd, outer_mask.token.span =>
                open spec fn outer_mask(self) -> #vstd::iset::ISet<#vstd::prelude::int> {
                    let ( #args_pat_tokens ) = #vstd::atomic::pred_args::< #pred_ident #ty_generics_stripped , ( #args_ty_tokens ) >(self);
                    #mask_expr
                }
            );

            fn_tokens.to_tokens(&mut impl_members);
        }

        if let Some(inner_mask) = inner_mask {
            let mask_expr = self.inv_name_set_to_mask_expr(inner_mask.set);
            let fn_tokens = &quote_spanned_vstd!(vstd, inner_mask.token.span =>
                open spec fn inner_mask(self) -> #vstd::iset::ISet<#vstd::prelude::int> {
                    let ( #args_pat_tokens ) = #vstd::atomic::pred_args::< #pred_ident #ty_generics_stripped , ( #args_ty_tokens ) >(self);
                    #mask_expr
                }
            );

            fn_tokens.to_tokens(&mut impl_members);
        }

        self.additional_items.push(parse_quote_spanned_vstd!(vstd, full_span =>
            impl #impl_generics #vstd::atomic::UpdatePredicate<#old_ty, #new_ty>
            for #pred_ident #ty_generics_stripped #where_clause { #impl_members }
        ));

        // This is desugared by `rewrite_args_unwrap_ghost_tracked` later.
        sig.inputs.push(parse_quote_spanned_vstd!(vstd, full_span =>
            Tracked(#atomic_update): Tracked<#vstd::atomic::AtomicUpdate<
                #old_ty, #new_ty, #pred_ident #ty_generics_stripped>>
        ));

        if self.erase_ghost == EraseGhost::Keep {
            stmts.push(Stmt::Expr(
                Expr::Verbatim(quote_spanned_builtin!(builtin, full_span =>
                    #builtin::atomic_spec( #atomic_update )
                )),
                Some(Semi { spans: [full_span] }),
            ));
        }

        Some((atomic_update, perm_clause))
    }

    fn take_sig_specs<TType: ToTokens>(
        &mut self,
        spec: &mut SignatureSpec,
        ret_pat: Option<&Pat>,
        ret_ty: Option<&TType>,
        _span: Span,
        // is the function a ImplItemFn or TraitImplFn
        is_impl_fn: bool,
        // some closures also use this function to handle
        is_closure: bool,
        // function name
        fn_ident: &Ident,
        // `<Self as Trait<..>>` if the function must be called through its trait
        trait_self: Option<&TokenStream>,
        generics: Option<impl ToTokens>,
        inputs: (Option<impl ToTokens>, impl ToTokens), // optional self and args
        is_async_fn: bool,                              // is the function an async function
        atomic_perm_clause: Option<(verus_syn::Ident, verus_syn::PermClause)>,
    ) -> Vec<Stmt> {
        let requires = self.take_ghost(&mut spec.requires);
        let recommends = self.take_ghost(&mut spec.recommends);
        let ensures = self.take_ghost(&mut spec.ensures);
        let default_ensures = self.take_ghost(&mut spec.default_ensures);
        let returns = self.take_ghost(&mut spec.returns);
        let decreases = self.take_ghost(&mut spec.decreases);
        let opens_invariants = self.take_ghost(&mut spec.invariants);
        let unwind = self.take_ghost(&mut spec.unwind);
        debug_assert!(spec.atomic_spec.is_none());

        let (self_token_op, args) = inputs;

        // Either the single identifier in the return pattern, or a fresh one if it shadows fn_ident
        let ret_val_ident: &Ident = match ret_pat {
            Some(Pat::Ident(pat)) if trait_self.is_some() || pat.ident != *fn_ident => &pat.ident,
            _ => &Ident::new("_VERUS_ret_ident", Span::call_site()),
        };

        fn wrap_with_ret_binding_pat(expr: &mut Expr, ret_val_ident: &Ident, ret_pat: &Pat) {
            if let Pat::Ident(pat) = ret_pat {
                if pat.ident == *ret_val_ident {
                    // The binding would be unnecessary.
                    return;
                }
            }
            let expr_span = expr.span();
            let attrs = expr.replace_attrs(Vec::new());
            let inner = take_expr(expr);
            let wrapped: Expr =
                parse_quote_spanned!(expr_span => { let #ret_pat = #ret_val_ident; #inner });
            *expr = wrap_expr_with_attrs(wrapped, attrs);
        }

        // Rewrite each `ensures` clause to allow a pattern to bind the return value.
        let ensures = ensures.map(|mut ensures| {
            if let Some(ret_pat) = ret_pat {
                for expr in &mut ensures.exprs.exprs {
                    wrap_with_ret_binding_pat(expr, ret_val_ident, ret_pat);
                }
            }
            ensures
        });

        // Rewrite each `default_ensures` clause to allow a pattern to bind the return value.
        let ensures = {
            let mut ensures = ensures;
            if let Some(DefaultEnsures { token, mut exprs }) = default_ensures {
                for expr in exprs.exprs.iter_mut() {
                    let span = expr.span();
                    if let Some(ret_pat) = ret_pat {
                        wrap_with_ret_binding_pat(expr, ret_val_ident, ret_pat);
                    }
                    *expr = parse_quote_spanned_builtin!(verus_builtin, span => #verus_builtin::default_ensures(#expr));
                }
                if let Some(ensures_inner) = ensures.as_mut() {
                    ensures_inner.exprs.exprs.extend(exprs.exprs.into_iter());
                } else {
                    let token = Token![ensures](token.span());
                    ensures = Some(Ensures { attrs: vec![], token, exprs });
                }
            }
            ensures
        };

        let mut spec_stmts = Vec::new();
        // TODO: wrap specs inside ghost blocks
        if let Some(Requires { token, mut exprs }) = requires {
            if exprs.exprs.len() > 0 {
                for expr in exprs.exprs.iter_mut() {
                    self.visit_expr_mut(expr);
                }
                spec_stmts.push(Stmt::Expr(
                    Expr::Verbatim(
                        quote_spanned_builtin!(verus_builtin, token.span => #verus_builtin::requires([#exprs])),
                    ),
                    Some(Semi { spans: [token.span] }),
                ));
            }
        }
        if let Some(Recommends { token, mut exprs, via }) = recommends {
            if exprs.exprs.len() > 0 {
                for expr in exprs.exprs.iter_mut() {
                    self.visit_expr_mut(expr);
                }
                spec_stmts.push(Stmt::Expr(
                    Expr::Verbatim(quote_spanned_builtin!(verus_builtin, token.span => #verus_builtin::recommends([#exprs]))),
                    Some(Semi { spans: [token.span] }),
                ));
            }
            if let Some((via_token, via_expr)) = via {
                spec_stmts.push(Stmt::Expr(
                    Expr::Verbatim(
                        quote_spanned_builtin!(verus_builtin, via_expr.span() => #verus_builtin::recommends_by(#via_expr)),
                    ),
                    Some(Semi { spans: [via_token.span] }),
                ));
            }
        }
        if let Some(Ensures { attrs, token, mut exprs }) = ensures {
            if exprs.exprs.len() > 0 {
                for expr in exprs.exprs.iter_mut() {
                    self.visit_expr_mut(expr);
                }
                let cont = match self.extract_quant_triggers(attrs, token.span) {
                    Ok(ExtractQuantTriggersFound::None) => true,
                    Ok(found) => {
                        if exprs.exprs.len() == 0 {
                            let err =
                                "when using #![trigger f(x)], at least one ensures is required";
                            let expr = Expr::Verbatim(
                                quote_spanned!(token.span => ::core::compile_error!(#err)),
                            );
                            spec_stmts.push(Stmt::Expr(expr, Some(Semi { spans: [token.span] })));
                            false
                        } else {
                            let span = exprs.exprs[0].span();
                            let e = take_expr(&mut exprs.exprs[0]);
                            match found {
                                ExtractQuantTriggersFound::Auto => {
                                    exprs.exprs[0] = Expr::Verbatim(
                                        quote_spanned!(span => #[#VERUS_INTERNAL(auto_trigger)] (#e)),
                                    );
                                }
                                ExtractQuantTriggersFound::AllTriggers => {
                                    exprs.exprs[0] = Expr::Verbatim(
                                        quote_spanned!(span => #[#VERUS_INTERNAL(all_triggers)] (#e)),
                                    );
                                }
                                ExtractQuantTriggersFound::Triggers(tuple) => {
                                    exprs.exprs[0] = Expr::Verbatim(
                                        quote_spanned_builtin!(verus_builtin, span => #verus_builtin::with_triggers(#tuple, #e)),
                                    );
                                }
                                ExtractQuantTriggersFound::None => unreachable!(),
                            }
                            true
                        }
                    }
                    Err(err_expr) => {
                        spec_stmts.push(Stmt::Expr(*err_expr, Some(Semi { spans: [token.span] })));
                        false
                    }
                };
                if cont {
                    if let Some((au_ident, perm_clause)) = atomic_perm_clause {
                        let colon: Token![:] = parse_quote_spanned!(perm_clause.span() => :);

                        let mut old_pat = TokenStream::new();
                        let mut new_pat = TokenStream::new();
                        perm_clause.old_perms.to_value_tokens(&mut old_pat);
                        perm_clause.new_perms.to_value_tokens(&mut new_pat);
                        colon.to_tokens(&mut old_pat);
                        colon.to_tokens(&mut new_pat);
                        perm_clause.old_perms.to_type_tokens(&mut old_pat);
                        perm_clause.new_perms.to_type_tokens(&mut new_pat);

                        for expr in exprs.exprs.iter_mut() {
                            *expr = Expr::Verbatim(quote_spanned_vstd!(vstd, token.span => {
                                let #old_pat = #vstd::atomic::AtomicUpdate::input(#au_ident);
                                let #new_pat = #vstd::atomic::AtomicUpdate::output(#au_ident);
                                #expr
                            }))
                        }
                    }
                    if let Some(ty) = ret_ty {
                        if is_closure {
                            // closures cannot return impl xxx so it's safe to
                            spec_stmts.push(Stmt::Expr(
                                Expr::Verbatim(
                                    quote_spanned_builtin!(verus_builtin, token.span => #verus_builtin::ensures(|#ret_val_ident: #ty| [#exprs])),
                                ),
                                Some(Semi { spans: [token.span] }),
                            ));
                        } else {
                            let constrain_type = {
                                let generics_token = {
                                    match generics {
                                        Some(generics) => {
                                            Some(quote_spanned!(token.span => ::#generics))
                                        }
                                        None => None,
                                    }
                                };
                                let receiver_token = {
                                    match (is_impl_fn, &self_token_op) {
                                        (true, None) => Some(quote_spanned!(token.span => Self::)),
                                        (true, Some(self_token)) => {
                                            Some(quote_spanned!(token.span => #self_token.))
                                        }
                                        (false, None) => None,
                                        (false, Some(self_token)) => {
                                            Some(quote_spanned!(token.span => #self_token.))
                                        }
                                    }
                                };
                                let call = match (trait_self, &self_token_op) {
                                    (Some(trait_self), None) => {
                                        quote_spanned!(token.span => #trait_self::#fn_ident #generics_token(#args))
                                    }
                                    (Some(trait_self), Some(self_token)) => {
                                        quote_spanned!(token.span => #trait_self::#fn_ident #generics_token(#self_token, #args))
                                    }
                                    (None, _) => {
                                        quote_spanned!(token.span => #receiver_token #fn_ident #generics_token(#args))
                                    }
                                };
                                if is_async_fn {
                                    quote_spanned_builtin!(verus_builtin, token.span => #verus_builtin::constrain_type(#ret_val_ident, #verus_builtin::get_future_output_type(#call)))
                                } else {
                                    quote_spanned_builtin!(verus_builtin, token.span => #verus_builtin::constrain_type(#ret_val_ident, #call))
                                }
                            };
                            let contrain_typ_expr = Expr::Verbatim(constrain_type);
                            spec_stmts.push(Stmt::Expr(
                                    Expr::Verbatim(
                                        quote_spanned_builtin!(verus_builtin, token.span => #verus_builtin::ensures(|#ret_val_ident| [#contrain_typ_expr, #exprs])),
                                    ),
                                    Some(Semi { spans: [token.span] }),
                                ));
                        }
                    } else {
                        spec_stmts.push(Stmt::Expr(
                            Expr::Verbatim(quote_spanned_builtin!(verus_builtin, token.span =>
                                #verus_builtin::ensures([#exprs])
                            )),
                            Some(Semi { spans: [token.span] }),
                        ));
                    }
                }
            }
        }
        if let Some(Returns { token, mut exprs }) = returns {
            if exprs.exprs.len() > 0 {
                for expr in exprs.exprs.iter_mut() {
                    self.visit_expr_mut(expr);
                }
                spec_stmts.push(Stmt::Expr(
                    Expr::Verbatim(
                        quote_spanned_builtin!(verus_builtin, token.span => #verus_builtin::returns([#exprs])),
                    ),
                    Some(Semi { spans: [token.span] }),
                ));
            }
        }
        if let Some(SignatureDecreases { decreases: Decreases { token, mut exprs }, when, via }) =
            decreases
        {
            for expr in exprs.exprs.iter_mut() {
                self.visit_expr_mut(expr);
                if matches!(expr, Expr::Tuple(..)) {
                    let err = "decreases cannot be a tuple; use `decreases x, y` rather than `decreases (x, y)`";
                    let expr =
                        Expr::Verbatim(quote_spanned!(token.span => ::core::compile_error!(#err)));
                    spec_stmts.push(Stmt::Expr(expr, Some(Semi { spans: [token.span] })));
                }
            }
            spec_stmts.push(Stmt::Expr(
                Expr::Verbatim(
                    quote_spanned_builtin!(verus_builtin, token.span => #verus_builtin::decreases((#exprs))),
                ),
                Some(Semi { spans: [token.span] }),
            ));
            if let Some((when_token, mut when_expr)) = when {
                self.visit_expr_mut(&mut when_expr);
                spec_stmts.push(Stmt::Expr(
                    Expr::Verbatim(
                        quote_spanned_builtin!(verus_builtin, when_expr.span() => #verus_builtin::decreases_when(#when_expr)),
                    ),
                    Some(Semi { spans: [when_token.span] }),
                ));
            }
            if let Some((via_token, via_expr)) = via {
                spec_stmts.push(Stmt::Expr(
                    Expr::Verbatim(
                        quote_spanned_builtin!(verus_builtin, via_expr.span() => #verus_builtin::decreases_by(#via_expr)),
                    ),
                    Some(Semi { spans: [via_token.span] }),
                ));
            }
        }
        if let Some(SignatureInvariants { set, .. }) = opens_invariants {
            let full_span = set.span();
            let mask_expr = self.inv_name_set_to_mask_expr(set);
            spec_stmts.push(Stmt::Expr(
                Expr::Verbatim(quote_spanned_builtin!(verus_builtin, full_span =>
                    #verus_builtin::opens_invariant_mask(#mask_expr)
                )),
                Some(Semi { spans: [full_span] }),
            ));
        }

        if let Some(SignatureUnwind { token, when }) = unwind {
            if let Some((when_token, mut when_expr)) = when {
                self.visit_expr_mut(&mut when_expr);
                spec_stmts.push(Stmt::Expr(
                    Expr::Verbatim(
                        quote_spanned_builtin!(verus_builtin, when_expr.span() => #verus_builtin::no_unwind_when(#when_expr)),
                    ),
                    Some(Semi { spans: [when_token.span] }),
                ));
            } else {
                spec_stmts.push(Stmt::Expr(
                    Expr::Verbatim(
                        quote_spanned_builtin!(verus_builtin, token.span() => #verus_builtin::no_unwind()),
                    ),
                    Some(Semi { spans: [token.span] }),
                ));
            }
        }

        spec_stmts
    }

    fn visit_fn(
        &mut self,
        attrs: &mut Vec<Attribute>,
        vis: Option<&Visibility>,
        sig: &mut Signature,
        semi_token: Option<Token![;]>,
        is_trait: bool,
        is_impl_fn: bool,
    ) -> Vec<Stmt> {
        let mut stmts: Vec<Stmt> = Vec::new();
        let mut unwrap_ghost_tracked: Vec<Stmt> = Vec::new();

        let has_body = semi_token.is_none();
        if self.erase_ghost.erase()
            && has_body
            && !matches!(sig.mode, FnMode::Exec(_) | FnMode::Default)
        {
            filter_ghost_stub_attrs(attrs);
        }
        let atomic_perm_clause = self.handle_atomic_spec(sig, vis, &mut stmts);

        // attrs.push(mk_verus_attr(sig.fn_token.span, quote! { verus_macro }));
        if self.erase_ghost.keep() {
            attrs.push(mk_verus_attr(sig.fn_token.span, quote! { verus_macro }));
        }

        for arg in &mut sig.inputs {
            match (arg.tracked, &mut arg.kind) {
                _ if self.erase_ghost.erase_all() => {}
                (None, _) => {}
                (Some(token), FnArgKind::Receiver(receiver)) => {
                    receiver.attrs.push(mk_verus_attr(token.span, quote! { proof }));
                }
                (Some(token), FnArgKind::Typed(typed)) => {
                    typed.attrs.push(mk_verus_attr(token.span, quote! { proof }));
                }
            }

            // Check for Ghost(x) or Tracked(x) argument
            unwrap_ghost_tracked.extend(rewrite_args_unwrap_ghost_tracked(
                &self.erase_ghost,
                arg,
                None,
            ));

            arg.tracked = None;
        }
        // The VERUS_SPEC__ copy of a trait method (see split_trait_method) holds only the specs
        // of the method, so it gets no return type, return mode, or async-ness of its own
        let specified_method = if is_trait {
            sig.ident.to_string().strip_prefix(VERUS_SPEC).map(|x| Ident::new(x, sig.ident.span()))
        } else {
            None
        };
        let (ret_pat, ret_ty) = match &mut sig.output {
            ReturnType::Default => (None, None),
            ReturnType::Type(_, ref mut tracked, ref mut ret_opt, ref mut ty) => {
                self.visit_type_mut(ty);
                if let Some(token) = tracked {
                    if !self.erase_ghost.erase_all() && specified_method.is_none() {
                        attrs.push(mk_verus_attr(token.span, quote! { returns(proof) }));
                    }
                    *tracked = None;
                }
                match std::mem::take(ret_opt) {
                    None => (None, None),
                    Some(ret) => (Some(ret.1), Some(*ty.clone())),
                }
            }
        };

        match (vis, &sig.publish, &sig.mode, &semi_token, self.erase_ghost.erase()) {
            (Some(Visibility::Inherited), _, _, _, _) => {}
            (
                Some(_),
                Publish::Default,
                FnMode::Spec(ModeSpec { spec_token })
                | FnMode::SpecChecked(ModeSpecChecked { spec_token, .. }),
                None,
                false,
            ) => {
                stmts.push(stmt_with_semi!(
                    spec_token.span =>
                    ::core::compile_error!("non-private spec function must be marked open or closed to indicate whether the function body is public (pub open) or private (pub closed)")
                ));
            }
            _ => {}
        }

        if matches!(
            sig.mode,
            FnMode::Default | FnMode::Exec(_) | FnMode::Proof(_) | FnMode::ProofAxiom(_)
        ) && !matches!(sig.publish, Publish::Default)
            && !is_encoded_const(attrs)
        {
            let publish_span = sig.publish.span();
            stmts.push(stmt_with_semi!(
                publish_span =>
                ::core::compile_error!("only `spec` functions can be marked `open`, `closed`, or `uninterp`")
            ));
        }

        if sig.broadcast.is_some() && !matches!(sig.mode, FnMode::Proof(_) | FnMode::ProofAxiom(_))
        {
            let broadcast_span = sig.broadcast.span();
            stmts.push(stmt_with_semi!(
                broadcast_span =>
                ::core::compile_error!("only `proof` functions can be marked `broadcast`")
            ));
        }

        if !is_trait && matches!(sig.mode, FnMode::Proof(_)) && !has_body {
            stmts.push(stmt_with_semi!(
                sig.mode.span() =>
                ::core::compile_error!("a `proof` function must have a body (if you intentionally want to omit the body, use the `axiom` keyword)")
            ));
        }

        if matches!(sig.mode, FnMode::ProofAxiom(_)) && has_body && !self.erase_ghost.erase() {
            stmts.push(stmt_with_semi!(
                sig.mode.span() =>
                ::core::compile_error!("an `axiom` should not have a body")
            ));
        }

        if is_trait && matches!(sig.mode, FnMode::ProofAxiom(_)) {
            stmts.push(stmt_with_semi!(
                sig.mode.span() =>
                ::core::compile_error!("`axiom` keyword unexpected in trait declarations")
            ));
        }

        let broadcast_attrs = if let Some(b) = sig.broadcast {
            vec![mk_verus_attr(b.span, quote! { broadcast_forall })]
        } else {
            vec![]
        };

        let publish_attrs = match &sig.publish {
            Publish::Default => vec![],
            Publish::Closed(o) => vec![mk_verus_attr(o.token.span, quote! { closed })],
            Publish::Open(o) => vec![mk_verus_attr(o.token.span, quote! { open })],
            Publish::Uninterp(o) => vec![mk_verus_attr(o.token.span, quote! { uninterp })],
            Publish::OpenRestricted(o) => {
                let in_token = &o.in_token;
                let p = &o.path;
                stmts.push(stmt_with_semi!(
                    o.path.span() =>
                    #[#VERUS_INTERNAL(open_visibility_qualifier)]
                    pub(#in_token #p) use crate as _
                ));
                vec![mk_verus_attr(o.open_token.span, quote! { open })]
            }
        };

        let (unimpl, ext_attrs) = match (&sig.mode, semi_token, is_trait) {
            (FnMode::ProofAxiom(_), Some(semi), false) => {
                let unimpl = vec![Stmt::Expr(
                    Expr::Verbatim(quote_spanned!(semi.span => ::core::unimplemented!())),
                    None,
                )];
                (unimpl, vec![mk_verus_attr(semi.span, quote! { external_body })])
            }
            (FnMode::Spec(_) | FnMode::SpecChecked(_), Some(semi), false) => {
                // uninterpreted function
                let unimpl = vec![Stmt::Expr(
                    Expr::Verbatim(quote_spanned!(semi.span => ::core::unimplemented!())),
                    None,
                )];
                #[cfg(verus_keep_ghost)]
                if proc_macro::is_available() && !matches!(&sig.publish, Publish::Uninterp(_)) {
                    proc_macro::Diagnostic::spanned(
                        sig.span().unwrap(),
                        proc_macro::Level::Warning,
                        "uninterpreted functions (`spec` functions defined without a body) need to be marked as `uninterp`\nthis will become a hard error in the future",
                    )
                    .emit();
                }
                (unimpl, vec![mk_verus_attr(semi.span, quote! { external_body })])
            }
            _ => (vec![], vec![]),
        };

        let (inside_ghost, mode_attrs): (u32, Vec<Attribute>) = match &sig.mode {
            FnMode::Default => (0, vec![]),
            FnMode::Spec(token) => (1, vec![mk_verus_attr(token.spec_token.span, quote! { spec })]),
            FnMode::SpecChecked(token) => (
                1,
                vec![mk_verus_attr(
                    token.spec_token.span,
                    quote_spanned! { token.spec_token.span => spec(checked) },
                )],
            ),
            FnMode::Proof(token) => {
                (1, vec![mk_verus_attr(token.proof_token.span, quote! { proof })])
            }
            FnMode::ProofAxiom(token) => {
                (1, vec![mk_verus_attr(token.axiom_token.span, quote! { proof })])
            }
            FnMode::Exec(token) => (0, vec![mk_verus_attr(token.exec_token.span, quote! { exec })]),
        };
        self.inside_ghost = inside_ghost;

        let prover = self.take_ghost(&mut sig.spec.prover);
        let prover_attr = prover.as_ref().map(|verus_syn::Prover { id: prover_ident, .. }| {
            mk_verus_attr(prover_ident.span(), quote! { prover(#prover_ident) })
        });

        self.inside_ghost += 1; // for requires, ensures, etc.

        let sig_span = sig.span().clone();

        if let Some(pat) = &ret_pat {
            if let Some(err_stmt) = check_verus_return_idents(pat, &sig.inputs) {
                stmts.push(err_stmt);
            }
        }

        // Bodiless trait methods can't have patterns
        if self.erase_ghost.keep()
            && !self.rustdoc
            && !(is_trait && !has_body && !sig.ident.to_string().starts_with(VERUS_SPEC))
        {
            name_verus_params(&mut sig.inputs);
        }

        // Call the method through the trait in case a supertrait has a method of the same name
        let trait_self = if specified_method.is_some() { self.inside_trait.clone() } else { None };
        let spec_stmts = self.take_sig_specs(
            &mut sig.spec,
            ret_pat.as_ref(),
            ret_ty.as_ref(),
            sig_span,
            is_impl_fn,
            false,
            specified_method.as_ref().unwrap_or(&sig.ident),
            trait_self.as_ref(),
            verus_generic_to_tokens(&sig.generics),
            verus_inputs_to_tokens(&sig.inputs),
            sig.asyncness.is_some(),
            atomic_perm_clause,
        );
        if specified_method.is_some() {
            sig.output = ReturnType::Default;
            sig.asyncness = None;
        }
        if !self.erase_ghost.erase() {
            // Rustdoc reads contracts from doc attributes (see rustdoc.rs), so skip them where
            // they wouldn't compile: in const fns, and with named returns and complex patterns
            if !(self.rustdoc
                && (sig.constness.is_some()
                    || (ret_pat.is_some() && has_unnamed_verus_param(&sig.inputs))))
            {
                stmts.extend(spec_stmts);
            }
        }

        self.inside_ghost -= 1;

        sig.publish = Publish::Default;
        sig.mode = FnMode::Default;
        attrs.extend(broadcast_attrs);
        attrs.extend(publish_attrs);
        attrs.extend(mode_attrs);
        attrs.extend(prover_attr.into_iter());
        attrs.extend(ext_attrs);
        self.filter_attrs(attrs);

        // unwrap_ghost_tracked must go first so that unwrapped vars are in scope in other headers
        stmts.splice(0..0, unwrap_ghost_tracked);
        stmts.extend(unimpl);
        // note: visit_fn processes the signature and attributes, so it intentionally preserves inside_ghost
        // for the caller to use the appropriate mode during the function's body traversal.
        // The caller must restore inside_ghost afterwards.
        stmts
    }

    pub fn desugar_const_or_static(
        &mut self,
        con_mode: &FnMode,
        con_ensures: &mut Option<Ensures>,
        con_block: &mut Option<Box<Block>>,
        con_expr: &mut Option<Box<Expr>>,
        con_eq_token: &mut Option<Token![=]>,
        con_semi_token: &mut Option<Token![;]>,
        _con_ty: &Type,
        con_span: Span,
    ) {
        if self.erase_ghost.erase() && matches!(con_mode, FnMode::Spec(_) | FnMode::SpecChecked(_))
        {
            if let Some(expr) = con_expr.take() {
                let mut stmts = Vec::new();
                stmts.push(Stmt::Expr(
                    Expr::Verbatim(quote_spanned!(con_span => unsafe { ::core::mem::zeroed() })),
                    None,
                ));
                *con_expr = Some(Box::new(Expr::Block(verus_syn::ExprBlock {
                    attrs: vec![],
                    label: None,
                    block: Block { brace_token: token::Brace(expr.span()), stmts },
                })));
            }
        } else {
            let ensures = self.take_ghost(con_ensures);
            if let Some(Ensures { token, mut exprs, attrs }) = ensures {
                self.inside_ghost += 1;
                let mut stmts: Vec<Stmt> = Vec::new();
                if attrs.len() > 0 {
                    let err = "outer attributes only allowed on function's ensures";
                    let expr = Expr::Verbatim(quote_spanned!(token.span => compile_error!(#err)));
                    stmts.push(Stmt::Expr(expr, Some(Semi { spans: [token.span] })));
                } else if exprs.exprs.len() > 0 {
                    for expr in exprs.exprs.iter_mut() {
                        self.visit_expr_mut(expr);
                    }
                    stmts.push(
                        stmt_with_semi!(builtin, token.span => #builtin::ensures(|| [#exprs]) ),
                    );
                }
                let mut block = std::mem::take(con_block).expect("const-with-ensures block");
                block.stmts.splice(0..0, stmts);
                *con_block = Some(block);
                self.inside_ghost -= 1;
            }
            if let Some(block) = std::mem::take(con_block) {
                let expr_block = verus_syn::ExprBlock { attrs: vec![], label: None, block: *block };
                *con_expr = Some(Box::new(Expr::Block(expr_block)));
                *con_eq_token = Some(verus_syn::token::Eq { spans: [con_span] });
                *con_semi_token = Some(Semi { spans: [con_span] });
            }
            *con_ensures = None;
        }
    }

    fn visit_const_or_static(
        &mut self,
        span: proc_macro2::Span,
        attrs: &mut Vec<Attribute>,
        vis: Option<&Visibility>,
        publish: &mut Publish,
        mode: &mut FnMode,
    ) -> FnMode {
        if self.erase_ghost.keep() {
            attrs.push(mk_verus_attr(span, quote! { verus_macro }));
        }

        let publish_attrs = match (&mode, vis, &publish) {
            (FnMode::Exec(_) | FnMode::Proof(_) | FnMode::ProofAxiom(_), _, _) => vec![],
            (_, _, Publish::Closed(o)) => vec![mk_verus_attr(o.token.span, quote! { closed })],
            (_, _, Publish::Open(o)) => vec![mk_verus_attr(o.token.span, quote! { open })],
            (_, _, Publish::Uninterp(o)) => vec![mk_verus_attr(o.token.span, quote! { uninterp })],
            (_, _, Publish::OpenRestricted(_)) => {
                unimplemented!("TODO: support open(...)")
            }
            (_, Some(Visibility::Inherited), _) => vec![],
            (_, _, Publish::Default) => vec![mk_verus_attr(span, quote! { open })],
        };

        let (inside_ghost, mode_attrs): (u32, Vec<Attribute>) = match &mode {
            FnMode::Default => (0, vec![]),
            FnMode::Spec(token) => (1, vec![mk_verus_attr(token.spec_token.span, quote! { spec })]),
            FnMode::SpecChecked(token) => (
                1,
                vec![mk_verus_attr(
                    token.spec_token.span,
                    quote_spanned! { token.spec_token.span => spec(checked) },
                )],
            ),
            FnMode::Proof(token) => {
                (1, vec![mk_verus_attr(token.proof_token.span, quote! { proof })])
            }
            FnMode::ProofAxiom(_) => {
                unimplemented!("axiom should only be used with functions")
            }
            FnMode::Exec(token) => (0, vec![mk_verus_attr(token.exec_token.span, quote! { exec })]),
        };
        self.inside_ghost = inside_ghost;
        self.inside_const = true;
        *publish = Publish::Default;
        let orig_mode = mode.clone();
        *mode = FnMode::Default;
        attrs.extend(publish_attrs);
        attrs.extend(mode_attrs);
        self.filter_attrs(attrs);
        orig_mode
    }
}

impl VisitMut for ExecGhostPatVisitor<'_> {
    // Recursive traverse pat, finding all Tracked(x), Ghost(x), and, for ghost/tracked, x.
    fn visit_pat_mut(&mut self, pat: &mut Pat) {
        // Replace
        //   pat[Tracked(x), Ghost(y), z]
        // with (for mode != exec and inside_ghost != 0):
        //   pat[tmp_x, tmp_y, z]
        //   x_decls: let tracked x = tmp_x.get(); let ghost y = tmp_y.view();
        //   x_assigns: []
        // with (for mode = exec):
        //   pat[tmp_x, tmp_y, z]
        //   x_decls: let tracked x; let ghost mut y;
        //   x_assigns: x = tmp_x.get(); y = tmp_y.view();
        // with (for mode != exec and inside_ghost == 0):
        //   pat[tmp_x, tmp_y, tmp_z]
        //   x_decls: let tracked x; let ghost mut y; let [mode] mut z;
        //   x_assigns: x = tmp_x.get(); y = tmp_y.view(); z = tmp_z;
        let pat_span = pat.span();
        let mk_ident_tmp = |x: &Ident| ghost_temporary_ident(x, pat_span);
        match pat {
            Pat::TupleStruct(pts)
                if pts.elems.len() == 1
                    && (path_is_ident(&pts.path, "Tracked")
                        || path_is_ident(&pts.path, "Ghost")) =>
            {
                if let Pat::Ident(id) = &mut pts.elems[0] {
                    if id.by_ref.is_some() || id.subpat.is_some() {
                        return;
                    }
                    let tmp_x = mk_ident_tmp(&id.ident);
                    if let Some(source) = &mut self.source_erasure {
                        // Source mode needs the binding edit, not the compiler's
                        // ghost declarations and assignments.
                        let mut lowered = parse_quote_spanned!(id.span() => #tmp_x);
                        source.record_ghost_pattern(
                            pts,
                            &mut lowered,
                            &mut self.source_temporaries,
                        );
                        *pat = lowered;
                        return;
                    }
                    let mut x = id.clone();
                    x.mutability = None;
                    let span = id.span();
                    let mutability = id.mutability;
                    let decl = if path_is_ident(&pts.path, "Tracked") {
                        if self.inside_ghost == 0 {
                            parse_quote_spanned!(span => #[#VERUS_INTERNAL(proof)] let #mutability #x;)
                        } else if id.mutability.is_some() {
                            parse_quote_spanned!(span => #[#VERUS_INTERNAL(proof)] let mut #x = #tmp_x.get();)
                        } else {
                            parse_quote_spanned!(span => #[#VERUS_INTERNAL(proof)] let #x = #tmp_x.get();)
                        }
                    } else {
                        if self.inside_ghost == 0 {
                            parse_quote_spanned!(span => #[#VERUS_INTERNAL(spec)] #[#VERUS_INTERNAL(infer_proph)] let #mutability #x;)
                        } else if id.mutability.is_some() {
                            parse_quote_spanned!(span => #[#VERUS_INTERNAL(spec)] let mut #x = #tmp_x.view();)
                        } else {
                            parse_quote_spanned!(span => #[#VERUS_INTERNAL(spec)] let #x = #tmp_x.view();)
                        }
                    };
                    self.x_decls.push(decl);
                    if self.inside_ghost == 0 {
                        let assign = if path_is_ident(&pts.path, "Tracked") {
                            quote_spanned!(span => #x = #tmp_x.get())
                        } else {
                            quote_spanned!(span => #x = #tmp_x.view())
                        };
                        let assign =
                            Stmt::Expr(Expr::Verbatim(assign), Some(Semi { spans: [span] }));
                        self.x_assigns.push(assign);
                    }
                    *pat = parse_quote_spanned!(span => #tmp_x);
                    return;
                }
            }
            Pat::Struct(pat_struct) => {
                // When syn parses a struct pattern like `Foo { x }`,
                // it results in an AST similar to `Foo { x: x }`,
                // that is, with a separate node for the field and the expression.
                // The only difference is that one of the nodes has a 'colon' token
                // and one doesn't.
                // Since the transformation we're doing here might change
                // `x: x` to `x: verus_tmp_x`, we can't output it using the shorthand.
                // So we need to add the colon token in.
                for field_pat in pat_struct.fields.iter_mut() {
                    if field_pat.colon_token.is_none() {
                        let span = field_pat.member.span();
                        field_pat.colon_token = Some(token::Colon { spans: [span] });
                    }
                }
            }
            Pat::Ident(id)
                if (self.tracked.is_some() || self.ghost.is_some()) && self.inside_ghost == 0 =>
            {
                if id.by_ref.is_some() || id.subpat.is_some() {
                    return;
                }
                let tmp_x = mk_ident_tmp(&id.ident);
                let mut x = id.clone();
                let mutability = x.mutability;
                x.mutability = None;
                let span = id.span();
                let decl = if self.ghost.is_some() {
                    parse_quote_spanned!(span => #[#VERUS_INTERNAL(spec)] #[#VERUS_INTERNAL(infer_proph)] let #mutability #x;)
                } else {
                    parse_quote_spanned!(span => #[#VERUS_INTERNAL(infer_mode)] let #mutability #x;)
                };
                let assign = quote_spanned!(span => #x = #tmp_x);
                id.ident = tmp_x;
                self.x_decls.push(decl);
                self.x_assigns
                    .push(Stmt::Expr(Expr::Verbatim(assign), Some(Semi { spans: [span] })));
                return;
            }
            _ => {}
        }
        verus_syn::visit_mut::visit_pat_mut(self, pat);
    }
}

impl Visitor {
    fn visit_local_extend(&mut self, local: &mut Local) -> (bool, Vec<Stmt>) {
        if self.erase_ghost.erase()
            && (local.tracked.is_some()
                || local.ghost.is_some()
                || (self.source_erasure.is_some() && has_ghost_mode(&local.attrs)))
        {
            self.record_erasure(local);
            return (true, vec![]);
        }
        if let Some(source) = &mut self.source_erasure {
            rewrite_exe_pat_source(&mut local.pat, source);
            return (false, vec![]);
        }
        if local.init.is_none() {
            return (false, vec![]);
        }

        // Replace
        //   let [mode] pat[Tracked(x), Ghost(y), z] = init;
        // with (for mode != exec and inside_ghost != 0):
        //   let pat[tmp_x, tmp_y, z] = init;
        //   let x = tmp_x.get();
        //   let y = tmp_y.view();
        // with (for mode = exec):
        //   let pat[tmp_x, tmp_y, z] = init;
        //   let tracked x;
        //   let ghost mut y;
        //   proof {
        //       x = tmp_x.get();
        //       y = tmp_y.view();
        //   }
        // with (for mode != exec and inside_ghost == 0):
        //   let [mode] mut tmp;
        //   proof { tmp = init; } // save init in tmp to guard against name conflicts with x, y, z
        //   let tracked x;
        //   let ghost mut y;
        //   let [mode] mut z;
        //   proof {
        //       let pat[tmp_x, tmp_y, tmp_z] = tmp;
        //       x = tmp_x.get();
        //       y = tmp_y.view();
        //       z = tmp_z;
        //   }

        let mut stmts: Vec<Stmt> = Vec::new();
        let mut visit_pat = ExecGhostPatVisitor {
            inside_ghost: self.inside_ghost,
            tracked: local.tracked.clone(),
            ghost: local.ghost.clone(),
            ..Default::default()
        };
        visit_pat.visit_pat_mut(&mut local.pat);
        if visit_pat.x_decls.len() == 0 && local.tracked.is_none() && local.ghost.is_none() {
            assert!(visit_pat.x_assigns.len() == 0);
            return (false, vec![]);
        }
        if self.erase_ghost.erase() {
            return (false, vec![]);
        }

        for decl in visit_pat.x_decls.iter_mut() {
            if let Stmt::Local(new_local) = decl {
                new_local.attrs.extend(local.attrs.clone());
            }
        }

        let span = local.span();
        // Make proof block that will be subsequently visited with inside_ghost > 0
        let mk_proof_block = |block: Block| {
            let expr_block = verus_syn::ExprBlock { attrs: vec![], label: None, block };
            let op = UnOp::Proof(token::Proof { span });
            Expr::Unary(ExprUnary { attrs: vec![], expr: Box::new(Expr::Block(expr_block)), op })
        };

        if self.inside_ghost != 0 {
            assert!(visit_pat.x_assigns.len() == 0);
            stmts.extend(visit_pat.x_decls);
            (false, stmts)
        } else if local.tracked.is_none() && local.ghost.is_none() {
            stmts.extend(visit_pat.x_decls);
            let block = Block { brace_token: Brace(span), stmts: visit_pat.x_assigns };
            stmts.push(Stmt::Expr(mk_proof_block(block), Some(Semi { spans: [span] })));
            (false, stmts)
        } else {
            let tmp = Ident::new("verus_tmp", Span::mixed_site().located_at(local.span()));
            let tmp_decl = if local.tracked.is_some() {
                parse_quote_spanned!(span => #[#VERUS_INTERNAL(proof)] #[#VERUS_INTERNAL(unwrapped_binding)] let #tmp;)
            } else {
                parse_quote_spanned!(span => #[#VERUS_INTERNAL(spec)] #[#VERUS_INTERNAL(unwrapped_binding)] #[#VERUS_INTERNAL(infer_proph)] let mut #tmp;)
            };
            stmts.push(tmp_decl);
            let pat = take_pat(&mut local.pat);
            let init = take_expr(&mut local.init.as_mut().expect("init").expr);
            let block1 = parse_quote_spanned!(span => { #tmp = #init });
            stmts.push(Stmt::Expr(mk_proof_block(block1), Some(Semi { spans: [span] })));
            stmts.extend(visit_pat.x_decls);
            let let_pat = if local.tracked.is_some() {
                parse_quote_spanned!(span => #[#VERUS_INTERNAL(proof)]  let #pat = #tmp;)
            } else {
                parse_quote_spanned!(span => #[#VERUS_INTERNAL(spec)] let #pat = #tmp;)
            };
            let mut block_stmts = vec![let_pat];
            block_stmts.extend(visit_pat.x_assigns);
            let block2 = Block { brace_token: Brace(span), stmts: block_stmts };
            stmts.push(Stmt::Expr(mk_proof_block(block2), Some(Semi { spans: [span] })));
            (true, stmts)
        }
    }

    fn rewrite_macro_call(&mut self, mac: &mut verus_syn::Macro) {
        if self.inside_ghost > 0 {
            if let Some(x) = mac.path.segments.first_mut() {
                let mut ident = x.ident.to_string();
                // NOTE: This is currently hardcoded for the macros
                //  * `open_local_invariant`,
                //  * `open_atomic_invariant`,
                //  * `open_atomic_update`,
                //  * `peek_atomic_update`, and
                //  * `try_open_atomic_update`
                // but this could be extended to rewrite other macro
                // names depending on proof vs exec mode.
                if let "open_local_invariant"
                | "open_atomic_invariant"
                | "open_atomic_update"
                | "peek_atomic_update"
                | "try_open_atomic_update" = ident.as_str()
                {
                    ident.push_str("_in_proof");
                    x.ident = Ident::new(&ident, x.span());
                }
            }
        };
    }

    fn visit_stmt_extend(&mut self, stmt: &mut Stmt) -> (bool, Vec<Stmt>) {
        let span = stmt.span();
        match stmt {
            Stmt::Local(local) => self.visit_local_extend(local),
            Stmt::Item(Item::BroadcastUse(broadcast_use)) => {
                let BroadcastUse { attrs, paths, .. } = broadcast_use;
                if self.erase_ghost.erase() {
                    self.record_erasure(broadcast_use);
                    (true, vec![])
                } else {
                    let stmts: Vec<Stmt> = paths.iter().map(|path| Stmt::Expr(Expr::Verbatim(
                        quote_spanned_builtin!(verus_builtin, span => #verus_builtin::reveal_hide_({#[#VERUS_INTERNAL(reveal_fn)] fn __VERUS_REVEAL_INTERNAL__() { #verus_builtin::reveal_hide_internal_path_(#path) } #[#VERUS_INTERNAL(broadcast_use_reveal)] __VERUS_REVEAL_INTERNAL__}, 1); )
                    ), None)).collect();
                    let mut attrs = attrs.clone();
                    if self.inside_ghost == 0 {
                        attrs.push(mk_verus_attr(span, quote! { proof_block }));
                    }
                    let block = Stmt::Expr(
                        Expr::Block(ExprBlock {
                            attrs: attrs,
                            label: None,
                            block: Block { brace_token: token::Brace(span), stmts },
                        }),
                        None,
                    );
                    (true, vec![block])
                }
            }
            Stmt::Macro(macro_stmt) => {
                if self.source_erasure.is_some() {
                    if crate::source_erase::is_proof_macro(&macro_stmt.mac.path) {
                        self.record_erasure(macro_stmt);
                        return (true, vec![]);
                    }
                    if crate::source_erase::is_item_wrapper(&macro_stmt.mac.path) {
                        self.record_erasure(&macro_stmt.semi_token);
                    }
                } else {
                    self.rewrite_macro_call(&mut macro_stmt.mac);
                }
                (false, vec![])
            }
            _ => (false, vec![]),
        }
    }

    fn visit_stream_expr(&mut self, stream: proc_macro::TokenStream) -> proc_macro::TokenStream {
        let mut expr: Expr = parse_macro_input!(stream as Expr);
        let mut new_stream = TokenStream::new();
        self.visit_expr_mut(&mut expr);
        expr.to_tokens(&mut new_stream);
        proc_macro::TokenStream::from(new_stream)
    }

    pub(crate) fn visit_items_prefilter(&mut self, items: &mut Vec<Item>) {
        if self.source_erasure.is_none() {
            crate::contrib::contrib_preprocess_items(items);
            crate::syntax_trait::expand_extension_traits(self.erase_ghost.erase_all(), items);
        }

        if self.erase_ghost.erase_all() {
            // Erase ghost functions and constants
            items.retain(|item| {
                let keep = match item {
                    Item::Fn(fun) => match fun.sig.mode {
                        FnMode::Spec(_)
                        | FnMode::SpecChecked(_)
                        | FnMode::Proof(_)
                        | FnMode::ProofAxiom(_) => false,
                        FnMode::Exec(_) | FnMode::Default => true,
                    },
                    Item::Const(c) => match c.mode {
                        FnMode::Spec(_)
                        | FnMode::SpecChecked(_)
                        | FnMode::Proof(_)
                        | FnMode::ProofAxiom(_) => false,
                        FnMode::Exec(_) | FnMode::Default => true,
                    },
                    _ => true,
                };
                if !keep {
                    match item {
                        Item::Fn(fun) => self.record_fn_erasure(fun, &fun.sig),
                        _ => {
                            self.record_erasure(item);
                        }
                    }
                }
                keep
            });
            // We can't erase ghost datatypes D, because they can be used
            // as Ghost<D> or Tracked<D>.
        }
        if self.source_erasure.is_some() {
            return;
        }
        let erase_ghost = self.erase_ghost.erase();
        let mut assume_spec_extra_impl_items = vec![];
        // We'd like to erase ghost items, but there may be dangling references to the ghost items:
        // - "use" declarations may refer to the items ("use m::f;" makes it hard to erase f)
        // - "impl" may refer to struct and enum items ("impl<A> S<A> { ... }" impedes erasing S)
        // Therefore, we leave arbitrary named stubs in the place of the erased ghost items:
        // - For erased pub spec or proof Fn item x, keep decl, replace body with panic!()
        // - For erased pub Const item x, keep as-is (REVIEW: it's not clear what expressions we can support)
        // - For erased non-pub Fn and Const item x, leave a stub "fn x()" with the same conditional presence
        // - Leave Struct and Enum as-is (REVIEW: we could leave stubs with PhantomData fields)
        for item in items.iter_mut() {
            let span = item.span();
            match item {
                Item::Fn(fun) => match (&fun.vis, &fun.sig.mode) {
                    (
                        Visibility::Public(_),
                        FnMode::Spec(_)
                        | FnMode::SpecChecked(_)
                        | FnMode::Proof(_)
                        | FnMode::ProofAxiom(_),
                    ) if erase_ghost => {
                        // replace body with panic!()
                        let expr: Expr = Expr::Verbatim(quote_spanned! {
                            span => { ::core::panic!() }
                        });
                        let stmt = Stmt::Expr(expr, None);
                        fun.block.stmts = vec![stmt];
                        fun.semi_token = None;
                        continue;
                    }
                    _ => {}
                },
                _ => {}
            }
            let erase_fn = match item {
                Item::Fn(fun) => match fun.sig.mode {
                    FnMode::Spec(_)
                    | FnMode::SpecChecked(_)
                    | FnMode::Proof(_)
                    | FnMode::ProofAxiom(_)
                        if erase_ghost =>
                    {
                        Some((fun.sig.ident.clone(), fun.vis.clone(), fun.attrs.clone()))
                    }
                    _ => None,
                },
                Item::Const(c) => match (&c.vis, &c.mode) {
                    (Visibility::Public(_), _) => None,
                    (
                        _,
                        FnMode::Spec(_)
                        | FnMode::SpecChecked(_)
                        | FnMode::Proof(_)
                        | FnMode::ProofAxiom(_),
                    ) if erase_ghost => Some((c.ident.clone(), c.vis.clone(), c.attrs.clone())),
                    _ => None,
                },
                /*
                Item::Struct(s) => match s.mode {
                    DataMode::Ghost(_) | DataMode::Tracked(_) if erase_ghost => {
                        ...
                    }
                    _ => None,
                },
                Item::Enum(e) => match e.mode {
                    DataMode::Ghost(_) | DataMode::Tracked(_) if erase_ghost => {
                        ...
                    }
                    _ => None,
                },
                */
                _ => None,
            };
            if let Some((name, vis, mut attrs)) = erase_fn {
                let mut item_fn: ItemFn = parse_quote_spanned! {
                    span => #[allow(non_snake_case)] #[allow(unused_imports)] #vis fn #name() { ::core::unimplemented!() }
                };
                filter_ghost_stub_attrs(&mut attrs);
                // Verbatim items bypass the usual attribute visitor.
                for attr in &mut attrs {
                    self.visit_attribute_mut(attr);
                }
                item_fn.attrs.extend(attrs);
                *item = Item::Verbatim(item_fn.to_token_stream());
            }
        }
        for item in items.iter_mut() {
            match &item {
                Item::Global(global) => {
                    let Global { attrs, global_token: _, inner, semi: _ } = global;
                    let pass_through_attrs: Vec<&Attribute> = attrs
                        .iter()
                        .filter(|a| {
                            let prefix = a
                                .path()
                                .segments
                                .first()
                                .map(|s| s.ident.to_string())
                                .unwrap_or_default();
                            prefix != "verus" && prefix != "verifier"
                        })
                        .collect();
                    // trust carries to the generated lemma
                    let trust_attrs: Vec<&Attribute> = attrs
                        .iter()
                        .filter(|a| {
                            let segs: Vec<String> =
                                a.path().segments.iter().map(|s| s.ident.to_string()).collect();
                            segs == ["verus", "trusted"] || segs == ["verus", "untrusted"]
                        })
                        .collect();
                    let (type_, size_lit, align_lit) = match inner {
                        verus_syn::GlobalInner::SizeOf(size_of) => {
                            (&size_of.type_, &size_of.expr_lit, None)
                        }
                        verus_syn::GlobalInner::Layout(layout) => {
                            (&layout.type_, &layout.size.2, layout.align.as_ref().map(|a| &a.3))
                        }
                    };
                    let span = item.span();
                    let static_assert_size = if self.erase_ghost.erase() {
                        quote! {
                            if ::core::mem::size_of::<#type_>() != #size_lit {
                                ::core::panic!("does not have the expected size");
                            }
                        }
                    } else {
                        quote! {}
                    };
                    let static_assert_align = if let Some(align_lit) = align_lit {
                        if self.erase_ghost.erase() {
                            quote! {
                                if ::core::mem::align_of::<#type_>() != #align_lit {
                                    ::core::panic!("does not have the expected alignment");
                                }
                            }
                        } else {
                            quote! {}
                        }
                    } else {
                        quote! {}
                    };
                    if self.erase_ghost.erase() {
                        *item = Item::Verbatim(quote_spanned! { span =>
                            #(#pass_through_attrs)*
                            const _: () = {
                                #static_assert_size
                                #static_assert_align
                            };
                        });
                    } else {
                        let type_name_escaped = format!("{}", type_.into_token_stream())
                            .replace(" ", "")
                            .replace("<", "_LL_")
                            .replace(">", "_RR_");
                        if !type_name_escaped.chars().all(|c| c.is_alphanumeric() || c == '_') {
                            let err = "this type name is not supported (it must only include A-Za-z0-9<>)";
                            *item = Item::Verbatim(
                                quote_spanned!(span => const _: () = { ::core::compile_error!(#err) };),
                            );
                        } else {
                            let lemma_ident =
                                format_ident!("VERUS_layout_of_{}", type_name_escaped);

                            let ensures_align = if let Some(align_lit) = align_lit {
                                quote_vstd! { vstd => #vstd::layout::align_of::<#type_>() == #align_lit, }
                            } else {
                                quote! {}
                            };

                            *item = Item::Verbatim(
                                quote_spanned_builtin_builtin_macros_vstd! { verus_builtin, verus_builtin_macros, vstd, span =>
                                #(#pass_through_attrs)*
                                #[#VERUS_INTERNAL(size_of)] const _: () = {
                                    #verus_builtin::global_size_of::<#type_>(#size_lit);

                                    #static_assert_size
                                    #static_assert_align
                                };

                                #(#pass_through_attrs)*
                                #verus_builtin_macros::verus! {
                                    #(#trust_attrs)*
                                    #[#VERUS_INTERNAL(size_of_broadcast_proof)]
                                    #[verifier::external_body]
                                    #[allow(non_snake_case)]
                                    broadcast proof fn #lemma_ident()
                                        ensures
                                            #[trigger] #vstd::layout::size_of::<#type_>() == #size_lit,
                                            #ensures_align
                                    {
                                    }
                                }
                                },
                            );
                        }
                    }
                }
                Item::BroadcastUse(item_broadcast_use) => {
                    let span = item.span();
                    let paths = &item_broadcast_use.paths;
                    if self.erase_ghost.erase() {
                        if item_broadcast_use.warning {
                            #[cfg(verus_keep_ghost)]
                            if proc_macro::is_available() {
                                proc_macro::Diagnostic::spanned(
                                    span.unwrap(),
                                    proc_macro::Level::Warning,
                                    "Outdated syntax for broadcast use.\n\
                                             Use curly braces for multiple uses.",
                                )
                                .emit();
                            }
                        }
                        *item = Item::Verbatim(quote! { const _: () = (); });
                    } else {
                        let stmts: Vec<Stmt> = paths.iter().map(|path| Stmt::Expr(Expr::Verbatim(
                            quote_spanned_builtin!(verus_builtin, span => #verus_builtin::reveal_hide_({#[#VERUS_INTERNAL(reveal_fn)] fn __VERUS_REVEAL_INTERNAL__() { #verus_builtin::reveal_hide_internal_path_(#path) } #[#VERUS_INTERNAL(broadcast_use_reveal)] __VERUS_REVEAL_INTERNAL__}, 1); )
                        ), None)).collect();
                        let block =
                            Block { brace_token: token::Brace { span: into_spans(span) }, stmts };
                        *item = Item::Verbatim(quote_spanned! { span =>
                            #[#VERUS_INTERNAL(verus_macro)]
                            #[#VERUS_INTERNAL(item_broadcast_use)]
                            const _: () = #block;
                        });
                    }
                }
                Item::BroadcastGroup(item_broadcast_group) => {
                    *item = Item::Verbatim(
                        self.handle_broadcast_group(item_broadcast_group, item.span()),
                    );
                }
                Item::AssumeSpecification(assume_specification) => {
                    *item = if self.erase_ghost.erase() {
                        Item::Verbatim(quote! {})
                    } else {
                        self.handle_assume_specification(
                            assume_specification,
                            item.span(),
                            &mut assume_spec_extra_impl_items,
                        )
                    };
                }
                _ => (),
            }
        }
        if assume_spec_extra_impl_items.len() > 0 {
            items.push(Item::Verbatim(quote_vstd! {vstd =>
                impl #vstd::std_specs::VstdSpecsForRustStdLib {
                    #(#assume_spec_extra_impl_items)*
                }
            }))
        }
    }

    fn handle_assume_specification(
        &mut self,
        assume_specification: &AssumeSpecification,
        span: Span,
        assume_spec_extra_impl_items: &mut Vec<ImplItem>,
    ) -> Item {
        let AssumeSpecification {
            mut attrs,
            vis,
            assume_specification: assume_specification_token,
            generics,
            bracket_token: _,
            qself,
            path,
            inputs,
            output,
            requires,
            ensures,
            default_ensures,
            returns,
            invariants,
            unwind,
            semi,
        } = assume_specification.clone();
        let ex_ident = get_ex_ident_mangle_path(&qself, &path);
        // The proxy function's `unsafe`, `fn`, visibility and braces, and those of the `unsafe`
        // block that calls the specified function, have the item's location and this macro's
        // syntax context: rustc's `unsafe_code` lint does not report code from another crate's
        // macro, so that a crate with `#![forbid(unsafe_code)]` can state an
        // `assume_specification`. The proxy stays an `unsafe fn`: calling it still needs
        // `unsafe` (the specified function may be an `unsafe fn`).
        let macro_span = span.resolved_at(Span::mixed_site());
        let mut vis = vis;
        match &mut vis {
            Visibility::Public(token) => token.span = macro_span,
            Visibility::Restricted(restricted) => restricted.pub_token.span = macro_span,
            _ => {}
        }

        let (is_const, paren_token, inputs) = match inputs {
            None => (true, token::Paren { span: into_spans(span) }, Punctuated::new()),
            Some((paren_token, inputs)) => (false, paren_token, inputs),
        };

        let sig = Signature {
            publish: Publish::Default,
            constness: None,
            asyncness: None,
            unsafety: Some(token::Unsafe { span: macro_span }),
            abi: None,
            broadcast: None,
            mode: FnMode::Default,
            fn_token: token::Fn { span: macro_span },
            ident: ex_ident,
            generics: generics,
            paren_token,
            inputs: inputs,
            variadic: None,
            output: output,
            spec: SignatureSpec {
                prover: None,
                atomic_spec: None,
                requires: requires,
                recommends: None,
                ensures: ensures,
                default_ensures,
                returns: returns,
                decreases: None,
                invariants: invariants,
                unwind: unwind,
                with: None,
            },
        };

        match sig.inputs.first() {
            Some(FnArg { tracked: _, kind: FnArgKind::Receiver(_) }) => {
                return Item::Verbatim(
                    quote_spanned!(span => ::core::compile_error!("use a named param instead of 'self' argument");),
                );
            }
            _ => false,
        };

        attrs.push(mk_verus_attr(
            assume_specification_token.span,
            quote_spanned! { assume_specification_token.span => external_fn_specification },
        ));
        attrs.push(mk_rust_attr(
            assume_specification_token.span,
            "allow",
            quote! { non_snake_case },
        ));

        let block = Box::new(Block {
            brace_token: token::Brace { span: into_spans(macro_span) },
            stmts: vec![],
        });
        let mut item_fn = ItemFn { attrs, vis, sig, block, semi_token: None };

        if self.rustdoc {
            crate::rustdoc::process_item_fn_assume_specification(
                &mut item_fn,
                assume_specification,
            );
        }

        let outer_inside_ghost = self.inside_ghost;
        let mut stmts = self.visit_fn(
            &mut item_fn.attrs,
            Some(&item_fn.vis),
            &mut item_fn.sig,
            Some(semi),
            false,
            false,
        );
        self.inside_ghost = outer_inside_ghost;

        if self.rustdoc && matches!(vstd_kind(), VstdKind::IsVstd) {
            let mut block = (*item_fn.block).clone();
            block.stmts.push(Stmt::Expr(Expr::Verbatim(quote! { ::core::unimplemented!() }), None));
            let impl_item_fn = verus_syn::ImplItem::Fn(verus_syn::ImplItemFn {
                attrs: item_fn.attrs.clone(),
                vis: item_fn.vis.clone(),
                defaultness: None,
                sig: item_fn.sig.clone(),
                block,
                semi_token: None,
            });
            assume_spec_extra_impl_items.push(impl_item_fn);
        }

        let mut args = vec![];
        for input in item_fn.sig.inputs.iter() {
            let ident = match &input.kind {
                FnArgKind::Receiver(recvr) => {
                    return Item::Verbatim(
                        quote_spanned!(recvr.self_token.span() => ::core::compile_error!("bad argument");),
                    );
                }
                FnArgKind::Typed(pat_type) => match &*pat_type.pat {
                    // visit_fn renamed complex patterns to `__verus_param_N @ p`
                    Pat::Ident(PatIdent { ident, subpat: None, .. }) => ident,
                    _ => {
                        return Item::Verbatim(
                            quote_spanned!(pat_type.pat.span() => ::core::compile_error!("'assume_specification' expects ident, not complex pattern");),
                        );
                    }
                },
            };
            args.push(Expr::Verbatim(quote! { #ident }));
        }

        let callee =
            verus_syn::ExprPath { attrs: vec![], qself: qself.clone(), path: path.clone() };
        // We wrap the function call in an 'unsafe' block, since the user might be applying
        // a specification to an unsafe function.
        let e = if is_const {
            Expr::Verbatim(quote_spanned!(macro_span => unsafe { #callee }))
        } else {
            Expr::Verbatim(quote_spanned! { macro_span =>
                unsafe { #callee(#(#args),*) }
            })
        };
        stmts.push(Stmt::Expr(e, None));

        item_fn.block.stmts = stmts;

        Item::Fn(item_fn)
    }

    fn handle_broadcast_group(
        &mut self,
        item_broadcast_group: &ItemBroadcastGroup,
        span: Span,
    ) -> TokenStream {
        let ItemBroadcastGroup {
            attrs,
            vis,
            broadcast_group_tokens: _,
            ident,
            brace_token: _,
            paths,
        } = item_broadcast_group;
        if self.erase_ghost.erase() {
            if !self.erase_ghost.erase_all() || matches!(vis, Visibility::Public(_)) {
                let mut item_fn: ItemFn = parse_quote_spanned! { span =>
                    #vis fn #ident() { ::core::panic!() }
                };
                item_fn.attrs.extend(attrs.into_iter().cloned());
                filter_ghost_stub_attrs(&mut item_fn.attrs);
                item_fn.to_token_stream()
            } else {
                TokenStream::new()
            }
        } else {
            let stmts: Vec<Stmt> = paths
                .iter()
                .map(|path| {
                    let mut path = path.clone();
                    let mut attrs = Vec::new();
                    // move any cfg attrs from path to the stmt
                    let mut i = 0;
                    while i < path.attrs.len() {
                        if path.attrs[i].path().get_ident().map(|i| i.to_string())
                            == Some("cfg".to_string())
                        {
                            let elt = path.attrs.remove(i);
                            attrs.push(elt);
                        } else {
                            i += 1;
                        }
                    }
                    let block = Expr::Verbatim(quote_spanned_builtin!(verus_builtin, span => {
                        #[#VERUS_INTERNAL(reveal_fn)] fn __VERUS_REVEAL_INTERNAL__() {
                            #verus_builtin::reveal_hide_internal_path_(#path)
                        } __VERUS_REVEAL_INTERNAL__
                    }));
                    let one = Expr::Verbatim(quote_spanned!(span => 1));
                    let mut expr: Expr = parse_quote_spanned_builtin!(verus_builtin, span =>
                        #verus_builtin::reveal_hide_(#block, #one)
                    );
                    expr.replace_attrs(attrs);
                    let stmt = Stmt::Expr(expr, Some(Token![;](span)));
                    stmt
                })
                .collect();
            let block = Block { brace_token: token::Brace { span: into_spans(span) }, stmts };
            let mut item_fn: ItemFn = parse_quote_spanned! { span =>
                #[#VERUS_INTERNAL(reveal_group)]
                #[#VERUS_INTERNAL(verus_macro)]
                #[#VERUS_INTERNAL(proof)]
                #vis fn #ident() #block
            };
            item_fn.attrs.extend(attrs.into_iter().cloned());
            if self.rustdoc {
                crate::rustdoc::process_item_fn_broadcast_group(&mut item_fn);
            }
            item_fn.to_token_stream()
        }
    }

    fn visit_items_post(&mut self, items: &mut Vec<Item>) {
        if self.source_erasure.is_some() {
            return;
        }
        let mut i = 0;
        while i < items.len() {
            if let Item::Enum(enum_) = &mut items[i] {
                if let Some(new_item) =
                    crate::enum_synthesize::visit_item_enum_synthesize(&self.erase_ghost, enum_)
                {
                    items.insert(i + 1, new_item);
                    i += 1;
                }
            }
            i += 1;
        }
    }

    fn visit_impl_items_post(&mut self, _items: &mut Vec<ImplItem>) {
        // nothing to do
    }

    pub(crate) fn visit_impl_items_prefilter(
        &mut self,
        items: &mut Vec<ImplItem>,
        for_trait: bool,
    ) {
        if self.source_erasure.is_none() {
            crate::contrib::contrib_preprocess_impl_items(items);
        }

        if self.erase_ghost.erase_all() {
            items.retain(|item| {
                let keep = match item {
                    ImplItem::Fn(fun) => match fun.sig.mode {
                        FnMode::Spec(_)
                        | FnMode::SpecChecked(_)
                        | FnMode::Proof(_)
                        | FnMode::ProofAxiom(_) => false,
                        FnMode::Exec(_) | FnMode::Default => true,
                    },
                    ImplItem::Const(c) => match c.mode {
                        FnMode::Spec(_)
                        | FnMode::SpecChecked(_)
                        | FnMode::Proof(_)
                        | FnMode::ProofAxiom(_) => false,
                        FnMode::Exec(_) | FnMode::Default => true,
                    },
                    _ => true,
                };
                if !keep {
                    match item {
                        ImplItem::Fn(fun) => self.record_fn_erasure(fun, &fun.sig),
                        _ => {
                            self.record_erasure(item);
                        }
                    }
                }
                keep
            });
        }
        if self.source_erasure.is_some() {
            return;
        }
        let erase_ghost = self.erase_ghost.erase();
        // Unfortunately, we just have to assume that if for_trait == true,
        // the methods might be public
        items.retain(|item| match item {
            ImplItem::Fn(fun) => match ((&fun.vis, for_trait), &fun.sig.mode) {
                (
                    (Visibility::Public(_), _) | (_, true),
                    FnMode::Spec(_)
                    | FnMode::SpecChecked(_)
                    | FnMode::Proof(_)
                    | FnMode::ProofAxiom(_),
                ) => true,
                (
                    _,
                    FnMode::Spec(_)
                    | FnMode::SpecChecked(_)
                    | FnMode::Proof(_)
                    | FnMode::ProofAxiom(_),
                ) => !erase_ghost,
                (_, FnMode::Exec(_) | FnMode::Default) => true,
            },
            ImplItem::Const(c) => match (&c.vis, &c.mode) {
                (Visibility::Public(_), _) => true,
                (
                    _,
                    FnMode::Spec(_)
                    | FnMode::SpecChecked(_)
                    | FnMode::Proof(_)
                    | FnMode::ProofAxiom(_),
                ) => !erase_ghost,
                (_, FnMode::Exec(_) | FnMode::Default) => true,
            },
            _ => true,
        });
        for item in items.iter_mut() {
            let span = item.span();
            match item {
                ImplItem::Fn(fun) => match ((&fun.vis, for_trait), &fun.sig.mode) {
                    (
                        (Visibility::Public(_), _) | (_, true),
                        FnMode::Spec(_)
                        | FnMode::SpecChecked(_)
                        | FnMode::Proof(_)
                        | FnMode::ProofAxiom(_),
                    ) if erase_ghost => {
                        // replace body with panic!()
                        let expr: Expr = Expr::Verbatim(quote_spanned! {
                            span => { ::core::panic!() }
                        });
                        let stmt = Stmt::Expr(expr, None);
                        fun.block.stmts = vec![stmt];
                        fun.semi_token = None;
                        continue;
                    }
                    _ => {}
                },
                ImplItem::BroadcastGroup(item_broadcast_group) => {
                    *item =
                        ImplItem::Verbatim(self.handle_broadcast_group(item_broadcast_group, span));
                }
                _ => {}
            }
        }
    }

    pub(crate) fn visit_trait_items_prefilter(&mut self, items: &mut Vec<TraitItem>) {
        if self.rustdoc {
            for trait_item in items.iter_mut() {
                match trait_item {
                    TraitItem::Fn(trait_item_method) => {
                        crate::rustdoc::process_trait_item_method(trait_item_method);
                    }
                    _ => {}
                }
            }
        }

        if self.erase_ghost.erase_all() {
            items.retain(|item| {
                let keep = match item {
                    TraitItem::Fn(fun) => match fun.sig.mode {
                        FnMode::Spec(_)
                        | FnMode::SpecChecked(_)
                        | FnMode::Proof(_)
                        | FnMode::ProofAxiom(_) => false,
                        FnMode::Exec(_) | FnMode::Default => true,
                    },
                    _ => true,
                };
                if !keep {
                    match item {
                        TraitItem::Fn(fun) => self.record_fn_erasure(fun, &fun.sig),
                        _ => {
                            self.record_erasure(item);
                        }
                    }
                }
                keep
            });
        }
        if self.source_erasure.is_some() {
            return;
        }
        let erase_ghost = self.erase_ghost.erase();
        let mut spec_items: Vec<TraitItem> = Vec::new();
        for item in items.iter_mut() {
            match item {
                TraitItem::Fn(ref mut fun) => {
                    crate::syntax_trait::split_trait_method(&mut spec_items, fun, erase_ghost);
                }
                _ => {}
            }
        }
        items.append(&mut spec_items);
    }
}

fn chain_count(expr: &Expr) -> u32 {
    if let Expr::Binary(binary) = expr {
        match binary.op {
            BinOp::Le(_) | BinOp::Lt(_) | BinOp::Ge(_) | BinOp::Gt(_) | BinOp::Eq(_) => {
                1 + chain_count(&binary.left)
            }
            _ => 0,
        }
    } else {
        0
    }
}

const ILLEGAL_CALLEES: &[&str] = &["forall", "exists", "choose"];

impl Visitor {
    fn inside_pat_or_type(&self) -> bool {
        self.inside_pat + self.inside_type > 0
    }

    fn chain_operators(&mut self, expr: &mut Expr) -> bool {
        let count = chain_count(expr);
        if count < 2 {
            return false;
        }
        let mut rights: Vec<(Expr, &'static str, proc_macro2::Span)> = Vec::new();

        let mut cur_expr = take_expr(expr);

        let inside_arith = self.inside_arith;
        self.inside_arith = InsideArith::Widen;

        for _ in 0..count {
            if let Expr::Binary(binary) = cur_expr {
                let span = binary.span();
                let op = match binary.op {
                    BinOp::Le(_) => "spec_chained_le",
                    BinOp::Lt(_) => "spec_chained_lt",
                    BinOp::Ge(_) => "spec_chained_ge",
                    BinOp::Gt(_) => "spec_chained_gt",
                    BinOp::Eq(_) => "spec_chained_eq",
                    _ => panic!("chain_operators"),
                };
                let left = *binary.left;
                let mut right = *binary.right;
                self.visit_expr_mut(&mut right);
                rights.push((right, op, span));

                cur_expr = left;
            } else {
                panic!("chain_operators");
            }
        }
        self.visit_expr_mut(&mut cur_expr);

        self.inside_arith = inside_arith;

        // example:
        //   ((e0 <= e1) <= e2) <= e3
        //   count == 3
        //   cur_expr = e0
        //   rights = [e3, e2, e1]
        // goal:
        //   spec_chained_cmp(spec_chained_le(spec_chained_le(spec_chained_le(spec_chained_value(e0), e1), e2), e3))

        let span = cur_expr.span();
        let mut toks = quote_spanned_builtin!(verus_builtin, span => #verus_builtin::spec_chained_value(#cur_expr));
        for (right, op, span) in rights.iter().rev() {
            let ident = Ident::new(op, *span);
            toks = quote_spanned_builtin!(verus_builtin, *span => #verus_builtin::#ident(#toks, #right));
        }
        let span = rights[0].2;
        toks =
            quote_spanned_builtin!(verus_builtin, span => #verus_builtin::spec_chained_cmp(#toks));

        *expr = Expr::Verbatim(toks);

        true
    }

    /// Turn `forall|x| ...`
    /// into `#verus_builtin::forall(|x| ...)`
    /// and similarly for `exists` and `choose`
    ///
    /// Also handle trigger attributes.
    ///
    /// Returns true if the transform is attempted, false if the transform is inapplicable.
    fn closure_quant_operators(&mut self, expr: &mut Expr) -> bool {
        let unary = match expr {
            Expr::Unary(u @ ExprUnary { op: UnOp::Forall(..), .. }) => u,
            Expr::Unary(u @ ExprUnary { op: UnOp::Exists(..), .. }) => u,
            Expr::Unary(u @ ExprUnary { op: UnOp::Choose(..), .. }) => u,
            Expr::Call(ExprCall { attrs: _, func, paren_token: _, args: _, atomically: _ }) => {
                if let Expr::Path(verus_syn::ExprPath { path, qself: None, attrs: _ }) = &**func {
                    if path.segments.len() == 1
                        && ILLEGAL_CALLEES.contains(&path.segments[0].ident.to_string().as_str())
                    {
                        let err = format!(
                            "forall, choose, and exists do not allow parentheses, use `{}|<vars>| expr` instead",
                            path.segments[0].ident
                        );
                        *expr = Expr::Verbatim(
                            quote_spanned!(expr.span() => ::core::compile_error!(#err)),
                        );
                        return true;
                    }
                }
                return false;
            }
            _ => {
                return false;
            }
        };

        // Recursively visit the closure expression, but *don't* call our
        // custom visitor fn on the closure node itself.
        visit_expr_mut(self, &mut unary.expr);

        let span = unary.span();

        let attrs = std::mem::take(&mut unary.attrs);

        let arg = &mut *unary.expr;
        let (inner_attrs, closure_input_types) = match &mut *arg {
            Expr::Closure(closure) => {
                if closure.requires.is_some() || closure.ensures.is_some() {
                    let err = "quantifiers cannot have requires/ensures";
                    *expr = Expr::Verbatim(quote_spanned!(span => ::core::compile_error!(#err)));
                    return true;
                }
                let closure_input_types = closure
                    .inputs
                    .iter()
                    .map(|arg| match &arg.pat {
                        Pat::Type(pat_ty) => Some(pat_ty.clone()),
                        _ => None,
                    })
                    .collect::<Vec<_>>();
                (std::mem::take(&mut closure.inner_attrs), closure_input_types)
            }
            _ => panic!("expected closure for quantifier"),
        };

        match self.extract_quant_triggers(inner_attrs, span) {
            Ok(ExtractQuantTriggersFound::Auto) => match &mut *arg {
                Expr::Closure(closure) => {
                    let body = take_expr(&mut closure.body);
                    *closure.body = Expr::Verbatim(
                        quote_spanned!(span => #[#VERUS_INTERNAL(auto_trigger)] (#body)),
                    );
                }
                _ => panic!("expected closure for quantifier"),
            },
            Ok(ExtractQuantTriggersFound::AllTriggers) => match &mut *arg {
                Expr::Closure(closure) => {
                    let body = take_expr(&mut closure.body);
                    *closure.body = Expr::Verbatim(
                        quote_spanned!(span => #[#VERUS_INTERNAL(all_triggers)] (#body)),
                    );
                }
                _ => panic!("expected closure for quantifier"),
            },
            Ok(ExtractQuantTriggersFound::Triggers(tuple)) => match &mut *arg {
                Expr::Closure(closure) => {
                    let body = take_expr(&mut closure.body);
                    *closure.body = Expr::Verbatim(
                        quote_spanned_builtin!(verus_builtin, span => #verus_builtin::with_triggers(#tuple, #body)),
                    );
                }
                _ => panic!("expected closure for quantifier"),
            },
            Ok(ExtractQuantTriggersFound::None) => {}
            Err(err_expr) => {
                *expr = *err_expr;
                return true;
            }
        }

        match unary.op {
            UnOp::Forall(..) => {
                *expr = quote_verbatim!(verus_builtin, span, attrs => #verus_builtin::forall(#arg));
            }
            UnOp::Exists(..) => {
                *expr = quote_verbatim!(verus_builtin, span, attrs => #verus_builtin::exists(#arg));
            }
            UnOp::Choose(..) => {
                fn in_ty_to_ty_arg(arg: &Option<verus_syn::PatType>) -> TokenStream {
                    match arg {
                        Some(arg) => arg.ty.to_token_stream(),
                        None => quote! { _ },
                    }
                }
                match &closure_input_types[..] {
                    [in_ty] => {
                        let targ = in_ty_to_ty_arg(in_ty);
                        *expr = quote_verbatim!(verus_builtin, span, attrs => #verus_builtin::choose::<#targ, _>(#arg));
                    }
                    _ => {
                        let targs: Punctuated<TokenStream, verus_syn::token::Comma> =
                            closure_input_types.iter().map(in_ty_to_ty_arg).collect();
                        *expr = quote_verbatim!(verus_builtin, span, attrs => #verus_builtin::choose_tuple::<(#targs,), _>(#arg));
                    }
                }
            }
            _ => panic!("unary"),
        }

        true
    }

    /// Handle &&& and |||
    fn handle_big_and_big_or(&mut self, expr: &mut Expr) -> bool {
        if !matches!(expr, Expr::BigAnd(_) | Expr::BigOr(_)) {
            return false;
        }

        self.visit_expr_with_arith(expr, InsideArith::None);

        if let Expr::BigAnd(exprs) = expr {
            let mut new_expr = take_expr(&mut exprs.exprs[0].expr);
            for i in 1..exprs.exprs.len() {
                let span = exprs.exprs[i].tok.span();
                let spans = [span, span];
                let right = take_expr(&mut exprs.exprs[i].expr);
                let left = Box::new(Expr::Verbatim(quote_spanned!(new_expr.span() => (#new_expr))));
                let right = Box::new(Expr::Verbatim(quote_spanned!(right.span() => (#right))));
                let attrs = Vec::new();
                let op = BinOp::And(verus_syn::token::AndAnd { spans });
                let bin = ExprBinary { attrs, op, left, right };
                new_expr = Expr::Binary(bin);
            }
            *expr = new_expr;
        } else if let Expr::BigOr(exprs) = expr {
            let mut new_expr = take_expr(&mut exprs.exprs[0].expr);
            for i in 1..exprs.exprs.len() {
                let span = exprs.exprs[i].tok.span();
                let spans = [span, span];
                let right = take_expr(&mut exprs.exprs[i].expr);
                let left = Box::new(Expr::Verbatim(quote_spanned!(new_expr.span() => (#new_expr))));
                let right = Box::new(Expr::Verbatim(quote_spanned!(right.span() => (#right))));
                let attrs = Vec::new();
                let op = BinOp::Or(verus_syn::token::OrOr { spans });
                let bin = ExprBinary { attrs, op, left, right };
                new_expr = Expr::Binary(bin);
            }
            *expr = new_expr;
        } else {
            unreachable!();
        }

        true
    }

    fn handle_spec_operators(&mut self, expr: &mut Expr) -> bool {
        if !matches!(
            expr,
            Expr::Index(_)
                | Expr::View(_)
                | Expr::Is(_)
                | Expr::IsNot(_)
                | Expr::Has(_)
                | Expr::HasNot(_)
                | Expr::Matches(_)
                | Expr::GetField(_)
                | Expr::Final(_)
        ) {
            return false;
        }

        let arith = match &expr {
            Expr::Index(idx) => match &*idx.index {
                Expr::Range(_) if self.use_spec_traits && self.inside_ghost > 0 => InsideArith::Int,
                _ => InsideArith::None,
            },
            _ => InsideArith::None,
        };
        self.visit_expr_with_arith(expr, arith);

        match take_expr(expr) {
            Expr::Index(idx) => {
                if self.use_spec_traits && self.inside_ghost > 0 {
                    let span = idx.span();
                    let src = idx.expr;
                    let mut attrs = idx.attrs;
                    let index = idx.index;
                    match *index {
                        Expr::Range(range) => {
                            use verus_syn::RangeLimits;
                            let mut attrs2 = range.attrs;
                            let start = range.start;
                            let end = range.end;
                            attrs.append(&mut attrs2);
                            match (range.limits, start, end) {
                                (_, None, None) => {
                                    *expr = quote_verbatim!(span, attrs => #src.spec_index_range_full());
                                }
                                (_, Some(start), None) => {
                                    *expr = quote_verbatim!(span, attrs => #src.spec_index_range_from(#start));
                                }
                                (RangeLimits::HalfOpen(_), None, Some(end)) => {
                                    *expr = quote_verbatim!(span, attrs => #src.spec_index_range_to(#end));
                                }
                                (RangeLimits::Closed(_), None, Some(end)) => {
                                    *expr = quote_verbatim!(span, attrs => #src.spec_index_range_to_inclusive(#end));
                                }
                                (RangeLimits::HalfOpen(_), Some(start), Some(end)) => {
                                    *expr = quote_verbatim!(span, attrs => #src.spec_index_range(#start, #end));
                                }
                                (RangeLimits::Closed(_), Some(start), Some(end)) => {
                                    *expr = quote_verbatim!(span, attrs => #src.spec_index_range_inclusive(#start, #end));
                                }
                            }
                        }
                        _ => {
                            *expr = quote_verbatim!(span, attrs => #src.spec_index(#index));
                        }
                    }
                } else {
                    *expr = Expr::Index(idx);
                }
            }
            Expr::View(view) if !self.assign_to => {
                let at_token = view.at_token;
                let view_call = quote_spanned!(at_token.span => .view());
                let span = view.span();
                let attrs = view.attrs;
                let base = view.expr;
                *expr = quote_verbatim!(span, attrs => (#base #view_call));
            }
            Expr::View(view) => {
                assert!(self.assign_to);
                let at_token = view.at_token;
                let span1 = at_token.span;
                let span2 = view.span();
                let attrs = view.attrs;
                let base = view.expr;
                let borrowed: Expr = Expr::Verbatim(quote_spanned!(span1 => #base.borrow_mut()));
                *expr = quote_verbatim!(span2, attrs => (*(#borrowed)));
            }
            Expr::Is(is_) => {
                let _is_token = is_.is_token;
                let span = is_.span();
                let base = is_.base;
                let variant_str = is_.variant_ident.to_string();
                *expr = Expr::Verbatim(
                    quote_spanned_builtin!(verus_builtin, span => #verus_builtin::is_variant(#base, #variant_str)),
                );
            }
            Expr::IsNot(isnot_) => {
                let _is_not_token = isnot_.is_not_token;
                let span = isnot_.span();
                let base = isnot_.base;
                let variant_str = isnot_.variant_ident.to_string();
                *expr = Expr::Verbatim(
                    quote_spanned_builtin!(verus_builtin, span => !(#verus_builtin::is_variant(#base, #variant_str))),
                );
            }
            Expr::Has(has) => {
                let has_token = has.has_token;
                let span = has.span();
                let rhs = has.rhs;
                let has_call = quote_spanned!(has_token.span => .spec_has(#rhs));
                let lhs = has.lhs;
                *expr = Expr::Verbatim(quote_spanned!(span => (#lhs #has_call)));
            }
            Expr::HasNot(hasnot) => {
                let has_not_token = hasnot.has_not_token;
                let span = hasnot.span();
                let rhs = hasnot.rhs;
                let has_call = quote_spanned!(has_not_token.span => .spec_has(#rhs));
                let lhs = hasnot.lhs;
                *expr = Expr::Verbatim(quote_spanned!(span => !(#lhs #has_call)));
            }
            Expr::Matches(matches) => {
                let span = matches.span();
                let verus_syn::ExprMatches { attrs: _, lhs, matches_token: _, pat, op_expr } =
                    matches;
                if let Some(op_expr) = op_expr {
                    let MatchesOpExpr { op_token, rhs } = op_expr;
                    match op_token {
                        MatchesOpToken::Implies(_) => {
                            *expr = Expr::Verbatim(quote_spanned!(span => (
                                (if let #pat = (#lhs) { #rhs } else { true })
                            )));
                        }
                        MatchesOpToken::AndAnd(_) => {
                            *expr = Expr::Verbatim(quote_spanned!(span => (
                                (if let #pat = (#lhs) { #rhs } else { false })
                            )));
                        }
                        MatchesOpToken::BigAnd => {
                            *expr = Expr::Verbatim(quote_spanned!(span => (
                                (if let #pat = (#lhs) { #rhs } else { false })
                            )));
                        }
                    }
                } else {
                    *expr = Expr::Verbatim(quote_spanned!(span => (
                        (if let #pat = (#lhs) { true } else { false })
                    )));
                }
            }
            Expr::GetField(gf) => {
                let span = gf.span();
                let base = gf.base;
                let member_ident = quote::format_ident!("arrow_{}", gf.member);
                let get_call = quote_spanned!(gf.arrow_token.span() => .#member_ident());
                *expr = Expr::Verbatim(quote_spanned!(span => (#base #get_call)));
            }
            Expr::Final(expr_final) => {
                let span = expr_final.span();
                let arg = expr_final.arg;
                *expr = Expr::Verbatim(
                    quote_spanned_builtin!(verus_builtin, span => #verus_builtin::final_(#arg)),
                )
            }
            _ => unreachable!(),
        }

        true
    }

    /// Handle UnaryOp expressions Neg and Sub
    fn handle_unary_ops(&mut self, expr: &mut Expr) -> bool {
        let Expr::Unary(unary) = expr else {
            return false;
        };

        let sub_inside_arith = match unary.op {
            UnOp::Neg(..) => InsideArith::Widen,
            UnOp::Not(..) => InsideArith::Fixed,
            _ => InsideArith::None,
        };

        self.visit_expr_with_arith(expr, sub_inside_arith);

        let Expr::Unary(unary) = expr else {
            unreachable!();
        };

        if self.use_spec_traits && self.inside_ghost > 0 {
            let span = unary.span();
            let attrs = &unary.attrs;
            match &unary.op {
                UnOp::Neg(_neg) => {
                    let arg = &unary.expr;
                    if let Expr::Lit(..) = &**arg {
                        // leave native Rust literal with native Rust negation
                    } else {
                        *expr = quote_verbatim!(span, attrs => (#arg).spec_neg());
                    }
                }
                _ => {}
            }
        }

        true
    }

    /// Handle all BinaryOp expressions, transforming them if necessary
    /// (e.g., `a + b` -> `a.spec_add(b)`
    fn handle_binary_ops(&mut self, expr: &mut Expr) -> bool {
        let Expr::Binary(binary) = expr else {
            return false;
        };

        if let Expr::Matches(ExprMatches {
            op_expr: Some(MatchesOpExpr { op_token, .. }), ..
        }) = &*binary.right
        {
            match op_token {
                MatchesOpToken::BigAnd => {}
                MatchesOpToken::Implies(_) => {
                    *expr = Expr::Verbatim(
                        quote_spanned! { expr.span() => ::core::compile_error!("matches with ==> is currently not allowed on the right-hand-side of most binary operators (use parentheses)") },
                    );
                    return true;
                }
                MatchesOpToken::AndAnd(_) => {
                    *expr = Expr::Verbatim(
                        quote_spanned! { expr.span() => ::core::compile_error!("matches with && is currently not allowed on the right-hand-side of most binary operators (use parentheses)") },
                    );
                    return true;
                }
            }
        }

        let sub_inside_arith = match binary.op {
            BinOp::Add(..)
            | BinOp::Sub(..)
            | BinOp::Mul(..)
            | BinOp::Eq(..)
            | BinOp::Ne(..)
            | BinOp::Lt(..)
            | BinOp::Le(..)
            | BinOp::Gt(..)
            | BinOp::Ge(..) => InsideArith::Widen,
            BinOp::Div(..) | BinOp::Rem(..) => InsideArith::None,
            BinOp::BitXor(..)
            | BinOp::BitAnd(..)
            | BinOp::BitOr(..)
            | BinOp::Shl(..)
            | BinOp::Shr(..) => InsideArith::Fixed,
            _ => InsideArith::None,
        };

        self.visit_expr_with_arith(expr, sub_inside_arith);

        let Expr::Binary(binary) = expr else {
            unreachable!();
        };

        let span = binary.span();
        let low_prec_op = match binary.op {
            BinOp::Equiv(verus_syn::token::Equiv { spans }) => {
                let spans = [spans[1], spans[2]];
                Some(BinOp::Eq(verus_syn::token::EqEq { spans }))
            }
            _ => None,
        };
        let ply = match binary.op {
            BinOp::Imply(_) => Some(true),
            BinOp::Exply(_) => Some(false),
            _ => None,
        };
        let verus_eq = match binary.op {
            BinOp::BigEq(_) => true,
            BinOp::BigNe(_) => true,
            BinOp::ExtEq(_) => true,
            BinOp::ExtNe(_) => true,
            BinOp::ExtDeepEq(_) => true,
            BinOp::ExtDeepNe(_) => true,
            _ => false,
        };
        if let Some(op) = low_prec_op {
            let attrs = std::mem::take(&mut binary.attrs);
            let left = take_expr(&mut *binary.left);
            let right = take_expr(&mut *binary.right);
            let left = Box::new(Expr::Verbatim(quote_spanned!(left.span() => (#left))));
            let right = Box::new(Expr::Verbatim(quote_spanned!(right.span() => (#right))));
            let bin = ExprBinary { attrs, op, left, right };
            *expr = Expr::Binary(bin);
        } else if let Some(imply) = ply {
            let attrs = std::mem::take(&mut binary.attrs);
            let func = Box::new(Expr::Verbatim(
                quote_spanned_builtin!(verus_builtin, span => #verus_builtin::imply),
            ));
            let paren_token = Paren { span: into_spans(span) };
            let mut args = Punctuated::new();
            if imply {
                // imply `left ==> right`
                args.push(take_expr(&mut *binary.left));
                args.push(take_expr(&mut *binary.right));
            } else {
                // exply `left <== right` (flip the arguments)
                args.push(take_expr(&mut *binary.right));
                args.push(take_expr(&mut *binary.left));
            }
            let atomically = None;
            *expr = Expr::Call(ExprCall { attrs, func, paren_token, args, atomically });
        } else if verus_eq {
            let attrs = std::mem::take(&mut binary.attrs);
            let func = match binary.op {
                BinOp::BigEq(_) | BinOp::BigNe(_) => Box::new(Expr::Verbatim(
                    quote_spanned_builtin!(verus_builtin, span => #verus_builtin::equal),
                )),
                BinOp::ExtEq(_) | BinOp::ExtNe(_) => Box::new(Expr::Verbatim(
                    quote_spanned_builtin!(verus_builtin, span => #verus_builtin::ext_equal),
                )),
                BinOp::ExtDeepEq(_) | BinOp::ExtDeepNe(_) => Box::new(Expr::Verbatim(
                    quote_spanned_builtin!(verus_builtin, span => #verus_builtin::ext_equal_deep),
                )),
                _ => unreachable!(),
            };
            let eq = match binary.op {
                BinOp::BigEq(_) | BinOp::ExtEq(_) | BinOp::ExtDeepEq(_) => true,
                BinOp::BigNe(_) | BinOp::ExtNe(_) | BinOp::ExtDeepNe(_) => false,
                _ => unreachable!(),
            };
            let paren_token = Paren { span: into_spans(span) };
            let mut args = Punctuated::new();
            args.push(take_expr(&mut *binary.left));
            args.push(take_expr(&mut *binary.right));
            let atomically = None;
            let call = Expr::Call(ExprCall { attrs, func, paren_token, args, atomically });
            if eq {
                *expr = call;
            } else {
                *expr = Expr::Verbatim(quote_spanned!(span => ! #call));
            }
        } else if self.use_spec_traits && self.inside_ghost > 0 {
            let attrs = &binary.attrs;
            let left = &binary.left;
            let right = &binary.right;
            match binary.op {
                BinOp::Eq(..) => {
                    *expr = quote_verbatim!(verus_builtin, span, attrs => #verus_builtin::spec_eq(#left, #right));
                }
                BinOp::Ne(..) => {
                    *expr = quote_verbatim!(verus_builtin, span, attrs => ! #verus_builtin::spec_eq(#left, #right));
                }
                BinOp::Le(..) => {
                    let left = quote_spanned! { left.span() => (#left) };
                    *expr = quote_verbatim!(span, attrs => #left.spec_le(#right));
                }
                BinOp::Lt(..) => {
                    let left = quote_spanned! { left.span() => (#left) };
                    *expr = quote_verbatim!(span, attrs => #left.spec_lt(#right));
                }
                BinOp::Ge(..) => {
                    let left = quote_spanned! { left.span() => (#left) };
                    *expr = quote_verbatim!(span, attrs => #left.spec_ge(#right));
                }
                BinOp::Gt(..) => {
                    let left = quote_spanned! { left.span() => (#left) };
                    *expr = quote_verbatim!(span, attrs => #left.spec_gt(#right));
                }
                BinOp::Add(..) => {
                    let left = quote_spanned! { left.span() => (#left) };
                    *expr = quote_verbatim!(span, attrs => #left.spec_add(#right));
                }
                BinOp::Sub(..) => {
                    let left = quote_spanned! { left.span() => (#left) };
                    *expr = quote_verbatim!(span, attrs => #left.spec_sub(#right));
                }
                BinOp::Mul(..) => {
                    let left = quote_spanned! { left.span() => (#left) };
                    *expr = quote_verbatim!(span, attrs => #left.spec_mul(#right));
                }
                BinOp::Div(..) => {
                    let left = quote_spanned! { left.span() => (#left) };
                    *expr =
                        quote_verbatim!(span, attrs => #left.spec_euclidean_or_real_div(#right));
                }
                BinOp::Rem(..) => {
                    let left = quote_spanned! { left.span() => (#left) };
                    *expr = quote_verbatim!(span, attrs => #left.spec_euclidean_mod(#right));
                }
                BinOp::BitAnd(..) => {
                    let left = quote_spanned! { left.span() => (#left) };
                    *expr = quote_verbatim!(span, attrs => #left.spec_bitand(#right));
                }
                BinOp::BitOr(..) => {
                    let left = quote_spanned! { left.span() => (#left) };
                    *expr = quote_verbatim!(span, attrs => #left.spec_bitor(#right));
                }
                BinOp::BitXor(..) => {
                    let left = quote_spanned! { left.span() => (#left) };
                    *expr = quote_verbatim!(span, attrs => #left.spec_bitxor(#right));
                }
                BinOp::Shl(..) => {
                    let left = quote_spanned! { left.span() => (#left) };
                    *expr = quote_verbatim!(span, attrs => #left.spec_shl(#right));
                }
                BinOp::Shr(..) => {
                    let left = quote_spanned! { left.span() => (#left) };
                    *expr = quote_verbatim!(span, attrs => #left.spec_shr(#right));
                }
                _ => {
                    // nothing to do
                }
            }
        }

        true
    }

    /// Handle `as` casts. These need to turn into `spec_cast_integer` calls in spec contexts.
    fn handle_cast(&mut self, expr: &mut Expr) -> bool {
        let Expr::Cast(_) = expr else {
            return false;
        };

        self.visit_expr_with_arith(expr, InsideArith::Widen);

        let Expr::Cast(cast) = &*expr else {
            unreachable!();
        };
        let do_replace = self.use_spec_traits && self.inside_ghost > 0 && !is_ptr_type(&cast.ty);

        if do_replace {
            let Expr::Cast(cast) = take_expr(expr) else {
                unreachable!();
            };
            let span = cast.span();
            let src = cast.expr;
            let attrs = cast.attrs;
            let ty = cast.ty;
            if is_probably_real_type(&ty) {
                *expr = quote_verbatim!(verus_builtin, span, attrs => #verus_builtin::spec_cast_real(#src));
            } else if is_probably_float_type(&ty) {
                *expr = quote_verbatim!(verus_builtin, span, attrs => #verus_builtin::spec_cast_float::<_, #ty>(#src));
            } else {
                *expr = quote_verbatim!(verus_builtin, span, attrs => #verus_builtin::spec_cast_integer::<_, #ty>(#src));
            }
        } else {
            if is_probably_nat_or_int_type(&cast.ty) {
                *expr = Expr::Verbatim(
                    quote_spanned!(expr.span() => ::core::compile_error!("The Verus types 'nat' and 'int' can only be used in ghost code (e.g., in a 'spec' or 'proof' function, inside a 'proof' block, or when assigning to a 'ghost' or 'tracked' variable)")),
                );
            }
        }

        true
    }

    /// Handle integer literals.
    fn handle_lit_int(&mut self, expr: &mut Expr) -> bool {
        let Expr::Lit(ExprLit { lit: Lit::Int(lit), attrs }) = expr else {
            return false;
        };

        if self.use_spec_traits && self.inside_ghost > 0 && !self.inside_pat_or_type() {
            let span = lit.span();
            let n = lit.base10_digits().to_string();
            if lit.suffix() == "" {
                match self.inside_arith {
                    InsideArith::None => {
                        // We don't know which integer type to use,
                        // so defer the decision to type inference.
                        *expr = quote_verbatim!(verus_builtin, span, attrs => #verus_builtin::spec_literal_integer(#n));
                    }
                    InsideArith::Widen if n.starts_with("-") => {
                        // Use int inside +, -, etc., since these promote to int anyway
                        *expr = quote_verbatim!(verus_builtin, span, attrs => #verus_builtin::spec_literal_int(#n));
                    }
                    InsideArith::Widen => {
                        // Use int inside +, -, etc., since these promote to int anyway
                        *expr = quote_verbatim!(verus_builtin, span, attrs => #verus_builtin::spec_literal_nat(#n));
                    }
                    InsideArith::Int => {
                        *expr = quote_verbatim!(verus_builtin, span, attrs => #verus_builtin::spec_literal_int(#n));
                    }
                    InsideArith::Fixed => {
                        // We generally won't want int/nat literals for bitwise ops,
                        // so use Rust's native integer literals
                    }
                }
            } else if lit.suffix() == "int" {
                *expr = quote_verbatim!(verus_builtin, span, attrs => #verus_builtin::spec_literal_int(#n));
            } else if lit.suffix() == "nat" {
                *expr = quote_verbatim!(verus_builtin, span, attrs => #verus_builtin::spec_literal_nat(#n));
            } else if lit.suffix() == "real" {
                // For convenience, allow literals like 5real in addition to 5.0real
                let n = n + ".0";
                *expr = quote_verbatim!(verus_builtin, span, attrs => #verus_builtin::spec_literal_decimal::<#verus_builtin::real>(#n));
            } else {
                // Has a native Rust integer suffix, so leave it as a native Rust literal
            }
        }

        true
    }

    /// Handle float/real literals.
    fn handle_lit_float(&mut self, expr: &mut Expr) -> bool {
        let Expr::Lit(ExprLit { lit: Lit::Float(lit), attrs }) = expr else {
            return false;
        };
        if self.use_spec_traits && self.inside_ghost > 0 && !self.inside_pat_or_type() {
            let span = lit.span();
            let n = lit.base10_digits().to_string();
            if lit.suffix() == "" {
                *expr = quote_verbatim!(verus_builtin, span, attrs => #verus_builtin::spec_literal_decimal(#n));
            } else if lit.suffix() == "real" {
                *expr = quote_verbatim!(verus_builtin, span, attrs => #verus_builtin::spec_literal_decimal::<#verus_builtin::real>(#n));
            } else {
                // Has a native Rust integer suffix, so leave it as a native Rust literal
            }
        }
        true
    }

    /// Handle `assume` statements. Automatically wrap them in a proof block.
    fn handle_assume(&mut self, expr: &mut Expr) -> bool {
        let Expr::Assume(_) = expr else {
            return false;
        };
        if self.erase_source_expr(expr) {
            return true;
        }

        self.inside_ghost += 1;
        self.visit_expr_with_arith(expr, InsideArith::None);
        self.inside_ghost -= 1;

        let Expr::Assume(assume) = take_expr(expr) else { unreachable!() };

        let span = assume.assume_token.span;
        let (proof_note_attrs, attrs) = split_off_proof_note_attrs(assume.attrs);
        let arg = Box::new(wrap_expr_with_attrs(*assume.expr, proof_note_attrs));
        *expr = quote_verbatim!(verus_builtin, span, attrs => #verus_builtin::assume_(#arg));

        self.auto_proof_block(expr, span);

        true
    }

    /// Handle `assert` statements. Automatically wrap them in a proof block.
    fn handle_assert(&mut self, expr: &mut Expr) -> bool {
        let Expr::Assert(_) = expr else {
            return false;
        };
        if self.erase_source_expr(expr) {
            return true;
        }

        if self.rustdoc && self.inside_const {
            let Expr::Assert(assert) = take_expr(expr) else { unreachable!() };
            let span = assert.assert_token.span;
            let attrs = assert.attrs;
            *expr = quote_verbatim!(span, attrs => ());
            return true;
        }

        self.inside_ghost += 1;
        self.visit_expr_with_arith(expr, InsideArith::None);
        self.inside_ghost -= 1;

        let Expr::Assert(assert) = take_expr(expr) else { unreachable!() };

        let span = assert.assert_token.span;
        let (proof_note_attrs, attrs) = split_off_proof_note_attrs(assert.attrs);
        let arg = Box::new(wrap_expr_with_attrs(*assert.expr, proof_note_attrs));

        if let Some(prover) = &assert.prover {
            let prover_id = prover.1.to_string();
            match prover_id.as_str() {
                "compute" => {
                    if assert.body.is_some() {
                        *expr = quote_verbatim!(span, attrs => ::core::compile_error!("the 'compute' prover does not support a body"));
                    } else if assert.requires.is_some() {
                        *expr = quote_verbatim!(span, attrs => ::core::compile_error!("the 'compute' prover does not support a 'requires' clause"));
                    } else {
                        *expr = Expr::Verbatim(
                            quote_spanned_builtin!(verus_builtin, span => #verus_builtin::assert_by_compute(#arg)),
                        );
                    }
                }
                "compute_only" => {
                    if assert.body.is_some() {
                        *expr = quote_verbatim!(span, attrs => ::core::compile_error!("the 'compute_only' prover does not support a body"));
                    } else if assert.requires.is_some() {
                        *expr = quote_verbatim!(span, attrs => ::core::compile_error!("the 'compute_only' prover does not support a 'requires' clause"));
                    } else {
                        *expr = Expr::Verbatim(
                            quote_spanned_builtin!(verus_builtin, span => #verus_builtin::assert_by_compute_only(#arg)),
                        );
                    }
                }
                "bit_vector" | "nonlinear_arith" => {
                    let mut block = if let Some(block) = assert.body {
                        *block
                    } else {
                        Block {
                            brace_token: token::Brace { span: into_spans(span) },
                            stmts: vec![],
                        }
                    };
                    let mut stmts: Vec<Stmt> = Vec::new();
                    if let Some(Requires { token, exprs }) = &assert.requires {
                        stmts.push(Stmt::Expr(
                            Expr::Verbatim(
                                quote_spanned_builtin!(verus_builtin, token.span => #verus_builtin::requires([#exprs])),
                            ),
                            Some(Semi { spans: [token.span] }),
                        ));
                    }
                    stmts.push(Stmt::Expr(
                        Expr::Verbatim(
                            quote_spanned_builtin!(verus_builtin, span => #verus_builtin::ensures(#arg)),
                        ),
                        Some(Semi { spans: [span] }),
                    ));
                    block.stmts.splice(0..0, stmts);
                    let assert_x_by: Expr = if prover_id == "bit_vector" {
                        quote_verbatim!(verus_builtin, span, attrs => #verus_builtin::assert_bitvector_by(#block))
                    } else {
                        quote_verbatim!(verus_builtin, span, attrs => #verus_builtin::assert_nonlinear_by(#block))
                    };
                    *expr = Expr::Verbatim(quote_spanned!(span => {#assert_x_by}));
                }
                _ => {
                    *expr = quote_verbatim!(span, attrs => ::core::compile_error!("unknown prover name for assert-by (supported provers: 'compute_only', 'compute', 'bit_vector', and 'nonlinear_arith')"));
                }
            }
        } else if let Some(block) = &assert.body {
            // assert-by
            if assert.requires.is_some() {
                *expr = quote_verbatim!(span, attrs => ::core::compile_error!("the 'requires' clause is only used with the 'bit_vector' and 'nonlinear_arith' solvers (use `by(bit_vector)` or `by(nonlinear_arith)"));
            } else {
                *expr = quote_verbatim!(verus_builtin, span, attrs => {#verus_builtin::assert_by(#arg, #block);});
            }
        } else {
            // Normal 'assert'
            *expr = quote_verbatim!(verus_builtin, span, attrs => #verus_builtin::assert_(#arg));
        }

        self.auto_proof_block(expr, span);

        true
    }

    /// Handle `assert forall` statements. Automatically wrap them in a proof block.
    fn handle_assert_forall(&mut self, expr: &mut Expr) -> bool {
        let Expr::AssertForall(_) = expr else {
            return false;
        };
        if self.erase_source_expr(expr) {
            return true;
        }

        self.inside_ghost += 1;
        self.visit_expr_with_arith(expr, InsideArith::None);
        self.inside_ghost -= 1;

        let Expr::AssertForall(assert) = take_expr(expr) else { unreachable!() };
        let span = assert.assert_token.span;
        let mut arg = assert.expr;
        match self.extract_quant_triggers(assert.attrs, span) {
            Ok(ExtractQuantTriggersFound::Auto) => {
                *arg = Expr::Verbatim(
                    quote_spanned!(arg.span() => #[#VERUS_INTERNAL(auto_trigger)] #arg),
                );
            }
            Ok(ExtractQuantTriggersFound::AllTriggers) => {
                *arg = Expr::Verbatim(
                    quote_spanned!(arg.span() => #[#VERUS_INTERNAL(all_triggers)] #arg),
                );
            }
            Ok(ExtractQuantTriggersFound::Triggers(tuple)) => {
                *arg = Expr::Verbatim(
                    quote_spanned_builtin!(verus_builtin, span => #verus_builtin::with_triggers(#tuple, #arg)),
                );
            }
            Ok(ExtractQuantTriggersFound::None) => {}
            Err(err_expr) => {
                *expr = *err_expr;
                return true;
            }
        }
        let inputs = assert.inputs;
        let mut block = assert.body;
        let mut stmts: Vec<Stmt> = Vec::new();
        if let Some((_, rhs)) = assert.implies {
            stmts.push(stmt_with_semi!(verus_builtin, span => #verus_builtin::requires(#arg)));
            stmts.push(stmt_with_semi!(verus_builtin, span => #verus_builtin::ensures(#rhs)));
        } else {
            stmts.push(stmt_with_semi!(verus_builtin, span => #verus_builtin::ensures(#arg)));
        }
        block.stmts.splice(0..0, stmts);
        *expr = Expr::Verbatim(
            quote_spanned_builtin!(verus_builtin, span => {#verus_builtin::assert_forall_by(|#inputs| #block);}),
        );

        self.auto_proof_block(expr, span);

        true
    }

    /// Handle `reveal` and `hide` statements.
    /// Automatically `reveal` statements in a proof block.
    fn handle_reveal_hide(&mut self, expr: &mut Expr) -> bool {
        let Expr::RevealHide(_) = expr else {
            return false;
        };
        if self.erase_source_expr(expr) {
            return true;
        }

        self.inside_ghost += 1;
        self.visit_expr_with_arith(expr, InsideArith::None);
        self.inside_ghost -= 1;

        let Expr::RevealHide(reveal) = take_expr(expr) else { unreachable!() };

        let span = reveal
            .reveal_token
            .map(|x| x.span)
            .or(reveal.reveal_with_fuel_token.map(|x| x.span))
            .or(reveal.hide_token.map(|x| x.span))
            .expect("span for Reveal");
        let reveal_fuel = if let Some((_, fuel)) = reveal.fuel {
            quote_spanned!(span => #fuel)
        } else if reveal.hide_token.is_some() {
            quote_spanned!(span => 0)
        } else {
            quote_spanned!(span => 1)
        };
        let is_hide = reveal.hide_token.is_some();
        let path = reveal.path;
        let expr_replacement = if path.path.segments.first().map(|x| x.ident.to_string())
            == Some("Self".to_owned())
            || path.qself.as_ref().and_then(|qself| match &*qself.ty {
                Type::Path(qself_ty_path) => {
                    qself_ty_path.path.segments.first().map(|x| x.ident.to_string())
                }
                _ => None,
            }) == Some("Self".to_owned())
        {
            Expr::Verbatim(
                quote_spanned!(span => { ::core::compile_error!("Self is not supported in reveal/hide, use the type name instead, or <T as X> for functions in trait impls") }),
            )
        } else {
            Expr::Verbatim(
                quote_spanned_builtin!(verus_builtin, span => #verus_builtin::reveal_hide_({#[#VERUS_INTERNAL(reveal_fn)] fn __VERUS_REVEAL_INTERNAL__() { #verus_builtin::reveal_hide_internal_path_(#path) } __VERUS_REVEAL_INTERNAL__}, #reveal_fuel) ),
            )
        };
        if is_hide {
            *expr = self.maybe_erase_expr(span, expr_replacement);
        } else {
            *expr = expr_replacement;
        }

        if !is_hide {
            self.auto_proof_block(expr, span);
        }

        true
    }

    fn auto_proof_block(&mut self, expr: &mut Expr, span: Span) {
        if self.inside_ghost == 0 {
            let inner = take_expr(expr);
            *expr = self.maybe_erase_expr(
                span,
                Expr::Verbatim(
                    quote_spanned!(span => #[verifier::proof_block] /* vattr */ { {#inner}; } ),
                ),
            );
        }
    }

    /// Handle:
    ///   - proof { ... } blocks
    ///   - Ghost(...)
    ///   - Tracked(...)
    pub(crate) fn handle_mode_blocks(&mut self, expr: &mut Expr) -> bool {
        let mode_block = match expr {
            Expr::Unary(ExprUnary { op: UnOp::Proof(..), .. }) => (false, false),
            Expr::Call(ExprCall { func, args, .. }) => match &**func {
                Expr::Path(path) if path.qself.is_none() && args.len() == 1 => {
                    if path_is_ident(&path.path, "Ghost") {
                        (true, false)
                    } else if path_is_ident(&path.path, "Tracked") {
                        (true, true)
                    } else {
                        return false;
                    }
                }
                _ => {
                    return false;
                }
            },
            _ => {
                return false;
            }
        };

        if self.source_erasure.is_some() {
            if !mode_block.0 {
                self.erase_source_expr(expr);
            } else if let Expr::Call(call) = expr {
                for attr in &mut call.attrs {
                    self.visit_attribute_mut(attr);
                }
                self.visit_expr_mut(&mut call.func);
                self.source_erasure.as_mut().unwrap().spans.push(crate::source_erase::Erasure {
                    span: call.paren_token.span.open().join(call.paren_token.span.close()).unwrap(),
                    kind: crate::source_erase::ErasureKind::ConstructorSuffix(
                        erased_ghost_constructor_suffix(call.span()),
                    ),
                });
            }
            return true;
        }

        // Extract type arguments (e.g., from Ghost::<int>(...) or Tracked::<u64>(...))
        // before the visitor modifies the expression
        let turbofish = if let Expr::Call(ExprCall { func, .. }) = &*expr {
            if let Expr::Path(path) = &**func {
                path.path.segments.first().unwrap().arguments.clone()
            } else {
                PathArguments::None
            }
        } else {
            PathArguments::None
        };

        self.inside_ghost += 1;
        self.visit_expr_with_arith(expr, InsideArith::None);
        self.inside_ghost -= 1;

        let is_inside_ghost = self.inside_ghost > 0;

        if let Expr::Call(call) = expr {
            let (_, is_tracked) = mode_block;
            let span = call.span();
            if is_tracked {
                // Tracked(...)
                let inner = take_expr(&mut call.args[0]);
                *expr = Expr::Verbatim(if self.erase_ghost.erase() {
                    quote_spanned_builtin!(verus_builtin, span => #verus_builtin::Tracked #turbofish ::assume_new_fallback(|| ::core::unreachable!()))
                } else if is_inside_ghost {
                    quote_spanned_builtin!(verus_builtin, span => #verus_builtin::Tracked #turbofish ::new(#inner))
                } else {
                    quote_spanned_builtin!(verus_builtin, span => #[#VERUS_INTERNAL(ghost_wrapper)] #verus_builtin::tracked_exec #turbofish (#[#VERUS_INTERNAL(tracked_block_wrapped)] #inner))
                });
            } else {
                // Ghost(...)
                let inner = take_expr(&mut call.args[0]);
                *expr = Expr::Verbatim(if self.erase_ghost.erase() {
                    quote_spanned_builtin!(verus_builtin, span => #verus_builtin::Ghost #turbofish ::assume_new_fallback(|| ::core::unreachable!()))
                } else if is_inside_ghost {
                    quote_spanned_builtin!(verus_builtin, span => #verus_builtin::Ghost #turbofish ::new(#inner))
                } else {
                    quote_spanned_builtin!(verus_builtin, span => #[#VERUS_INTERNAL(ghost_wrapper)] #verus_builtin::ghost_exec #turbofish (#[#VERUS_INTERNAL(ghost_block_wrapped)] #inner))
                });
            }
        } else if let Expr::Unary(unary) = expr {
            let span = unary.span();
            match (mode_block, &*unary.expr) {
                ((false, _), Expr::Block(..)) => {
                    // proof { ... }
                    let inner = take_expr(&mut *unary.expr);
                    let e = if is_inside_ghost {
                        quote_spanned!(span => #[verifier::proof_in_spec] /* vattr */ #inner)
                    } else {
                        quote_spanned!(span => #[verifier::proof_block] /* vattr */ #inner)
                    };
                    *expr = self.maybe_erase_expr(span, Expr::Verbatim(e));
                }
                _ => {
                    *expr = Expr::Verbatim(
                        quote_spanned!(span => ::core::compile_error!("unexpected proof block")),
                    );
                }
            }
        }

        true
    }

    /// Handle closures
    fn handle_closures(&mut self, expr: &mut Expr) -> bool {
        if !matches!(expr, Expr::Closure(..)) {
            return false;
        };

        self.visit_expr_with_arith(expr, InsideArith::None);

        let Expr::Closure(mut clos) = take_expr(expr) else {
            unreachable!();
        };

        let is_proof_fn = clos.proof_fn.is_some();
        let is_spec_fn = self.inside_ghost > 0 && !is_proof_fn;
        assert!(is_proof_fn || clos.options.is_none());
        if is_spec_fn {
            let span = clos.span();
            if clos.requires.is_some() || clos.ensures.is_some() {
                let err = "ghost closures cannot have requires/ensures";
                *expr = Expr::Verbatim(quote_spanned!(span => ::core::compile_error!(#err)));
            } else {
                *expr = Expr::Verbatim(quote_spanned_builtin!(verus_builtin, span =>
                    #verus_builtin::closure_to_fn_spec(#clos)
                ));
            }
        } else if is_proof_fn && self.inside_ghost == 0 {
            let span = clos.span();
            let err = "proof_fn closures are only allowed in proof mode";
            *expr = Expr::Verbatim(quote_spanned!(span => ::core::compile_error!(#err)));
        } else {
            assert!(is_proof_fn == (self.inside_ghost > 0));
            let (ret_pat, ret_tracked) = match &mut clos.output {
                ReturnType::Default => (None, false),
                ReturnType::Type(_, ref mut tracked, ref mut ret_opt, ty) => {
                    self.visit_type_mut(ty);
                    if !is_proof_fn && tracked.is_some() {
                        *expr = Expr::Verbatim(quote_spanned!(tracked.unwrap().span() =>
                            ::core::compile_error!("'tracked' not supported here")
                        ));
                        return true;
                    }
                    let is_tracked = tracked.is_some();
                    *tracked = None;
                    match std::mem::take(ret_opt) {
                        None => (None, is_tracked),
                        Some(ret) => (Some((ret.1.clone(), ty.clone())), is_tracked),
                    }
                }
            };
            let requires = self.take_ghost(&mut clos.requires);
            let ensures = self.take_ghost(&mut clos.ensures);
            let opens_invariants = self.take_ghost(&mut clos.invariants);
            let mut opts = match ProofFnOptions::parse_opt(&clos.options) {
                Ok(opts) => opts,
                Err(err) => {
                    *expr = Expr::Verbatim(quote_spanned!(clos.span() =>
                        ::core::compile_error!(#err)
                    ));
                    return true;
                }
            };
            if opts.req_ens.is_some() && (requires.is_some() || ensures.is_some()) {
                *expr = Expr::Verbatim(quote_spanned!(clos.span() =>
                    ::core::compile_error!("ReqEns and requires/ensures cannot be used together")
                ));
                return true;
            }
            if opts.opens {
                *expr = Expr::Verbatim(quote_spanned!(clos.span() =>
                    compile_error!("OpensInvariants cannot be used in closure expression; use opens_invariants instead")
                ));
                return true;
            } else if opens_invariants.is_some() {
                opts.opens = true;
            }
            let mut stmts: Vec<Stmt> = Vec::new();
            // TODO: wrap specs inside ghost blocks
            self.inside_ghost += 1;
            let span = clos.span();
            let output = match &clos.output {
                ReturnType::Default => Type::Verbatim(quote_spanned!(span => _)),
                ReturnType::Type(_, _, _, t) => (**t).clone(),
            };
            if let Some(t) = &opts.req_ens {
                let mut elems = Punctuated::new();
                for input in &clos.inputs {
                    let arg = match &input.pat {
                        Pat::Type(p) => &p.pat,
                        p => p,
                    };
                    elems.push(Expr::Verbatim(quote_spanned!(clos.span() => #arg)));
                }
                let paren_token = Paren { span: into_spans(clos.span()) };
                let args = Expr::Tuple(ExprTuple { attrs: vec![], paren_token, elems });
                stmts.push(stmt_with_semi!(verus_builtin, clos.span() =>
                    #verus_builtin::requires([<#t as #verus_builtin::ProofFnReqEnsDef<_, #output>>::req(#args)])
                ));
                stmts.push(stmt_with_semi!(verus_builtin, clos.span() =>
                    #verus_builtin::ensures(|ret| [<#t as #verus_builtin::ProofFnReqEnsDef<_, #output>>::ens(#args, ret)])
                ));
            }
            if let Some(Requires { token, mut exprs }) = requires {
                for expr in exprs.exprs.iter_mut() {
                    self.visit_expr_mut(expr);
                }
                stmts.push(stmt_with_semi!(
                    verus_builtin, token.span => #verus_builtin::requires([#exprs])));
            }
            if let Some(Ensures { token, mut exprs, attrs }) = ensures {
                if attrs.len() > 0 {
                    let err = "outer attributes only allowed on function's ensures";
                    let expr =
                        Expr::Verbatim(quote_spanned!(token.span => ::core::compile_error!(#err)));
                    stmts.push(Stmt::Expr(expr, Some(Semi { spans: [token.span] })));
                } else {
                    for expr in exprs.exprs.iter_mut() {
                        self.visit_expr_mut(expr);
                    }
                    if let Some((p, ty)) = ret_pat {
                        stmts.push(stmt_with_semi!(
                            verus_builtin, token.span => #verus_builtin::ensures(|#p: #ty| [#exprs])));
                    } else {
                        stmts.push(stmt_with_semi!(
                            verus_builtin, token.span => #verus_builtin::ensures([#exprs])));
                    }
                }
            }
            if let Some(invs) = opens_invariants {
                let SignatureInvariants { set, .. } = *invs;
                let full_span = set.span();
                let mask_expr = self.inv_name_set_to_mask_expr(set);
                stmts.push(Stmt::Expr(
                    Expr::Verbatim(quote_spanned_builtin!(verus_builtin, full_span =>
                        #verus_builtin::opens_invariant_mask(#mask_expr)
                    )),
                    Some(Semi { spans: [full_span] }),
                ));
            }
            self.inside_ghost -= 1;
            if stmts.len() > 0 {
                if let Expr::Block(block) = &mut *clos.body {
                    block.block.stmts.splice(0..0, stmts);
                } else {
                    let body = take_expr(&mut *clos.body);
                    stmts.push(Stmt::Expr(body, None));
                    *clos.body = Expr::Block(ExprBlock {
                        attrs: vec![],
                        label: None,
                        block: Block { brace_token: Brace(clos.span()), stmts },
                    })
                }
            }
            let inputs = clos.inputs.clone();
            clos.proof_fn = None;
            clos.options = None;
            for input in clos.inputs.iter_mut() {
                input.tracked_token = None;
            }
            let mut new_expr = Expr::Closure(clos);
            if is_proof_fn {
                let (usage, _req_ens, copy, send, sync, opens) = opts.to_types(span);
                let arg_modes =
                    proof_fn_tracks_to_type(span, inputs.iter().map(|x| x.tracked_token.is_some()));
                let ret_mode = proof_fn_track_to_type(span, ret_tracked);
                new_expr = Expr::Verbatim(quote_spanned_builtin!(verus_builtin, span =>
                    #verus_builtin::closure_to_fn_proof::<#usage, #copy, #send, #sync, #opens, #arg_modes, #ret_mode, _, #output, _>(#new_expr)
                ));
                if let Some(t) = &opts.req_ens {
                    new_expr = Expr::Verbatim(quote_spanned_vstd!(vstd, span =>
                        #vstd::function::proof_fn_as_req_ens::<#t, #usage, _, #copy, #send, #sync, #opens, _, _, _, #output>(#new_expr)
                    ));
                }
            }
            *expr = new_expr
        }

        true
    }

    fn handle_atomic_call(&mut self, expr: &mut Expr) {
        let (Expr::Call(ExprCall { args, atomically, attrs, .. })
        | Expr::MethodCall(ExprMethodCall { args, atomically, attrs, .. })) = expr
        else {
            return;
        };

        let Some(atomically) = atomically.take() else {
            return;
        };

        let span = atomically.span();
        let AtomicallyBlock {
            label,
            update_fn_binder,
            spec_au_binder,
            loop_token,
            mut body,
            mut invariant_except_breaks,
            mut invariants,
            mut ensures,
            ..
        } = atomically;

        if self.erase_ghost != EraseGhost::Keep {
            args.push(Expr::Verbatim(quote_spanned_builtin!(verus_builtin, span =>
                #verus_builtin::Tracked::assume_new_fallback(|| ::core::unreachable!())
            )));

            return;
        };

        attrs.push(parse_quote_spanned!(span =>
            #[#VERUS_INTERNAL(logatom_function_call)]
        ));

        // handle loop invariants
        let loop_header = if loop_token.is_some() {
            self.inside_ghost += 1;
            if let Some(it) = &mut invariant_except_breaks {
                self.visit_invariant_except_break_mut(it);
            }

            if let Some(it) = &mut invariants {
                self.visit_invariant_mut(it);
            }

            if let Some(it) = &mut ensures {
                self.visit_ensures_mut(it);
            }

            self.visit_block_mut(&mut body);
            self.inside_ghost -= 1;

            let mut loop_header = quote_spanned_builtin!(builtin, span =>
                #builtin::atomic_call_loop();
            );

            let mut stmts = Vec::new();
            self.add_loop_specs(
                &mut stmts,
                invariant_except_breaks,
                invariants,
                None,
                ensures,
                None,
            );

            for stmt in stmts {
                stmt.to_tokens(&mut loop_header)
            }

            loop_header
        } else {
            if proc_macro::is_available() {
                let s1 = invariant_except_breaks.map(|x| x.token.span.unwrap());
                let s2 = invariants.map(|x| x.token.span.unwrap());
                let s3 = ensures.map(|x| x.token.span.unwrap());

                let spans = s1.into_iter().chain(s2).chain(s3).collect::<Vec<_>>();
                if !spans.is_empty() {
                    #[cfg(verus_keep_ghost)]
                    proc_macro::Diagnostic::spanned(
                        spans,
                        proc_macro::Level::Error,
                        "invariants are only effective \
                            on `atomically loop` function calls",
                    )
                    .emit();
                }
            }

            self.inside_ghost += 1;
            self.visit_block_mut(&mut body);
            self.inside_ghost -= 1;

            TokenStream::new()
        };

        use verus_syn::ReturnPat as RP;
        let mut au_eq_assume = TokenStream::new();
        let au_binder = match spec_au_binder {
            RP::Pat(_, _, pat, hint) => {
                au_eq_assume = quote_spanned_builtin!(builtin, span =>
                    #builtin::assume_(#builtin::spec_eq(
                        (#pat),
                        #builtin::Ghost::view(_verus_internal_ghost_atomic_update)
                    ));
                );

                let (colon, ty) = hint.as_deref().map(|(a, b)| (a, b)).unzip();
                quote_spanned!(span => (#pat) #colon #ty)
            }
            RP::Type(_, ty) => quote_spanned!(span => _ : #ty),
            _ => quote_spanned!(span => _),
        };

        let inner = match loop_token {
            Some(loop_token) => quote_spanned!(span =>
                #[#VERUS_INTERNAL(proof)]
                #[verifier::assume_termination]
                #label #loop_token {
                    #loop_header
                    #au_eq_assume
                    #body
                }
            ),

            None => quote_spanned!(span =>
                #[#VERUS_INTERNAL(proof)] { #body }
            ),
        };

        let extra_arg = quote_spanned_builtin_builtin_macros_vstd!(builtin, _m, vstd, span =>
            #vstd::atomic::atomically(
                |#update_fn_binder, _verus_internal_ghost_atomic_update| {
                    #[#VERUS_INTERNAL(spec)]
                    let #au_binder = #builtin::Ghost::view(_verus_internal_ghost_atomic_update);
                    #inner
                }
            )
        );

        args.push(Expr::Verbatim(extra_arg));
    }

    fn add_loop_specs(
        &mut self,
        stmts: &mut Vec<Stmt>,
        invariant_except_breaks: Option<InvariantExceptBreak>,
        invariants: Option<Invariant>,
        invariant_ensures: Option<InvariantEnsures>,
        ensures: Option<Ensures>,
        decreases: Option<Decreases>,
    ) {
        // TODO: wrap specs inside ghost blocks
        self.inside_ghost += 1;
        #[allow(clippy::needless_bool)]
        let old_style = if invariant_ensures.is_some() {
            #[cfg(verus_keep_ghost)]
            if proc_macro::is_available() {
                proc_macro::Diagnostic::spanned(
                    invariant_ensures.span().unwrap(),
                    proc_macro::Level::Warning,
                    "invariant_ensures is deprecated - \
                        instead of 'invariant/invariant_ensures/ensures', \
                        use 'invariant_except_break/invariant/ensures'",
                )
                .emit();
            }
            true
        } else {
            false
        };
        if let Some(InvariantExceptBreak { token, exprs }) = invariant_except_breaks {
            if exprs.exprs.len() > 0 {
                stmts.push(stmt_with_semi!(verus_builtin, token.span =>
                    #verus_builtin::invariant_except_break([#exprs])
                ));
            }
        }
        if let Some(Invariant { token, exprs }) = invariants {
            if exprs.exprs.len() > 0 && old_style {
                stmts.push(stmt_with_semi!(verus_builtin, token.span =>
                    #verus_builtin::invariant_except_break([#exprs])
                ));
            } else if exprs.exprs.len() > 0 {
                stmts.push(stmt_with_semi!(verus_builtin, token.span => #verus_builtin::invariant([#exprs])));
            }
        }
        if let Some(InvariantEnsures { token, exprs }) = invariant_ensures {
            if exprs.exprs.len() > 0 {
                stmts.push(stmt_with_semi!(verus_builtin, token.span => #verus_builtin::invariant([#exprs])));
            }
        }
        if let Some(Ensures { token, exprs, attrs }) = ensures {
            if attrs.len() > 0 {
                let err = "outer attributes only allowed on function's ensures";
                let expr =
                    Expr::Verbatim(quote_spanned!(token.span => ::core::compile_error!(#err)));
                stmts.push(Stmt::Expr(expr, Some(Semi { spans: [token.span] })));
            } else if exprs.exprs.len() > 0 {
                stmts.push(
                    stmt_with_semi!(verus_builtin, token.span => #verus_builtin::ensures([#exprs])),
                );
            }
        }
        if let Some(Decreases { token, exprs }) = decreases {
            for expr in exprs.exprs.iter() {
                if matches!(expr, Expr::Tuple(..)) {
                    let err = "decreases cannot be a tuple; use `decreases x, y` rather than `decreases (x, y)`";
                    let expr =
                        Expr::Verbatim(quote_spanned!(token.span => ::core::compile_error!(#err)));
                    stmts.push(Stmt::Expr(expr, Some(Semi { spans: [token.span] })));
                }
            }
            stmts.push(
                stmt_with_semi!(verus_builtin, token.span => #verus_builtin::decreases((#exprs))),
            );
        }
        self.inside_ghost -= 1;
    }

    fn desugar_for_loop(&mut self, for_loop: verus_syn::ExprForLoop) -> Expr {
        // The regular Rust for-loop doesn't give us direct access to the iterator,
        // which we need for writing invariants.
        // Therefore, rather than letting Rust desugar a for-loop into a loop with a break,
        // we desugar the for-loop into a loop with a break here.
        // (See https://doc.rust-lang.org/reference/expressions/loop-expr.html for the
        // official definition of the desugaring that we follow.)
        // As in that desugaring, `into_iter(e)` is the scrutinee of a `match`, so the
        // temporaries of `e` live until the loop ends.
        // Specifically, we desugar:
        //  'label: for x in y: e invariant inv { body }
        // into:
        //  {
        //      #[allow(non_snake_case)]
        //      let VERUS_loop_result = match <_ as ::core::iter::IntoIterator>::into_iter(e) {
        //         #[allow(non_snake_case)]
        //         VERUS_exec_iter => {
        //             #[allow(non_snake_case)]
        //             let mut y = VerusForLoopWrapper::new(VERUS_exec_iter);
        //             // Hold on to the initial value so that after the loop, we know it didn't change
        //             #[allow(non_snake_case)]
        //             #[verus::internal(spec)]
        //             let VERUS_old_snap = y.snapshot.view();
        //             #[verifier::allow_complex_invariants]
        //             'label: loop
        //                  invariant_except_break
        //                     #[verus::internal(auto_decreases)]
        //                     y.iter.decrease().is_Some(),
        //                  invariant
        //                     // We track the continuity of the snapshot
        //                     ::vstd::prelude::spec_eq(y.snapshot, VERUS_old_snap),
        //                     y.wf(),
        //                     ({
        //                         // Grab the next val for (possible) use in the user-provided inv
        //                         let x = y.snapshot.view().peek(y.index.view())
        //                                  .unwrap_or(vstd::pervasive::arbitrary());
        //                         inv
        //                     }),
        //                  ensures
        //                     #[verus::internal(auto_loop_ensures)]
        //                     y.snapshot.view().produces().all(|p: bool| p),
        //                     #[verus::internal(auto_loop_ensures)]
        //                     y.index.view() == y.seq().len(),
        //                  decreases
        //                     y.iter.decrease(),
        //                      .unwrap_or(vstd::pervasive::arbitrary()),
        //              {
        //                 let ghost VERUS_OLD_y = y;
        //                 #[allow(non_snake_case)]
        //                 let mut VERUS_loop_next;
        //                 match y.next() {
        //                     Some(VERUS_loop_val) => VERUS_loop_next = VERUS_loop_val,
        //                     None => { break }
        //                 }
        //                 let x = VERUS_loop_next;
        //                 // Make sure the SMT solver thinks about `peek`, even if it isn't used in the invariants
        //                 assert(trigger_peek_implications(VERUS_OLD_y.snapshot@.peek(VERUS_OLD_y.index@));
        //                 // We only let the user-provided body access an immutable ghost version of the iterator
        //                 // We use the "old" version, so that the index lines up with the loop invariant
        //                 let ghost y = VERUS_OLD_y;
        //                 let () = { body };
        //              }
        //          }
        //      };
        //      VERUS_loop_result
        //  }
        let span = for_loop.span();

        let verus_syn::ExprForLoop {
            mut attrs,
            label,
            for_token,
            pat, // x
            in_token,
            expr_name, // y
            expr,      // e
            invariant_except_break,
            invariant,
            ensures,
            mut decreases,
            body,
        } = for_loop;

        let no_loop_invariant = attrs.iter().position(|attr| {
            attr.path().segments.len() == 2
                && attr.path().segments[0].ident == "verifier"
                && attr.path().segments[1].ident == "no_loop_invariant"
        });
        if let Some(i) = no_loop_invariant {
            attrs.remove(i);
        }
        // Note: in principle, the automatically generated loop invariant
        // should always succeed.  In case something goes unexpectedly wrong, though,
        // give people a reasonable way to disable it:
        let no_auto_loop_invariant = attrs.iter().position(|attr| {
            attr.path().segments.len() == 2
                && attr.path().segments[0].ident == "verifier"
                && attr.path().segments[1].ident == "no_auto_loop_invariant"
        });
        if let Some(i) = no_auto_loop_invariant {
            attrs.remove(i);
        }
        if !self.erase_ghost.keep() || self.inside_external_code > 0 {
            return Expr::ForLoop(verus_syn::ExprForLoop {
                attrs,
                label,
                for_token,
                pat,
                in_token,
                expr_name: None,
                expr,
                invariant_except_break: None,
                invariant: None,
                ensures: None,
                decreases: None,
                body,
            });
        }

        // `cfg` and `cfg_attr` apply to the `for` statement as a whole (`#[cfg(test)] for .. {}`,
        // which rustc removes when the cfg is not set): they go on the desugared block, which
        // takes the statement's place. On the inner `loop`, an arm of a `match`, rustc could not
        // remove the expression.
        let (cfg_attrs, mut attrs): (Vec<Attribute>, Vec<Attribute>) = attrs
            .into_iter()
            .partition(|attr| attr.path().is_ident("cfg") || attr.path().is_ident("cfg_attr"));
        attrs.push(mk_verus_attr(span, quote! { for_loop }));
        let decrease_is_some_msg = "Failed to prove that the iterator always returns a decreases metric.
            If you don't expect the iterator to provide such a metric, try adding #[verifier::exec_allows_no_decreases_clause].
            You might also try using a `loop` instead of a `for`.";
        let exec_wf_inv_msg = "For-loop iterator invariant failed to prove the VerusForLoopWrapper is well-formed. \
            This may indicate a bug in the definition of the VerusForLoopWrapper. \
            You might try using a `loop` instead of a `for`.";
        let exec_snapshot_inv_msg = "For-loop iterator invariant failed to prove the VerusForLoopWrapper snapshot is unchanged. \
            This may indicate a bug in the definition of the VerusForLoopWrapper. \
            You might try using a `loop` instead of a `for`.";

        // Generated locals are hygienic so they can't capture or be captured by user names
        let hygienic = |name: &str| Ident::new(name, Span::mixed_site().located_at(span));
        // Name for the iterator (y)
        let x_iter_name = if let Some(x_ghost_iter_box) = expr_name {
            // user-provided name, visible to user invariants and body
            let (x_ghost_iter, _) = *x_ghost_iter_box;
            x_ghost_iter
        } else {
            hygienic("VERUS_ghost_iter")
        };
        // Name for the exec iterator we create from `e`
        let x_exec_iter = hygienic("VERUS_exec_iter");
        // Name that "remembers" the initial snapshot
        let x_snapshot = hygienic("VERUS_old_snap");
        // Name that "remembers" the initial iterator at the start of the loop body
        let x_iter_body_old = hygienic("VERUS_old_iter");
        // Names for the next value produced by the iterator
        let x_loop_next = hygienic("VERUS_loop_next");
        let x_loop_val = hygienic("VERUS_loop_val");
        // Name for the result of the loop
        let x_loop_result = hygienic("VERUS_loop_result");
        // Wrap call arguments that mention generated locals in a block with the loop's span,
        // so that errors such as "`T` is not an iterator" point at the loop rather than
        // at the whole verus! block. Borrows must stay inside the block (`{ &mut it }`,
        // not `&mut { it }`), otherwise the iterator would be moved into a temporary
        // and never advance.
        let loop_spanned_arg = |e: TokenStream| quote_spanned!(span => { #e });
        let x_exec_iter_arg = loop_spanned_arg(quote_spanned!(span => #x_exec_iter));
        let x_iter_decrease_arg = loop_spanned_arg(quote_spanned!(span => &#x_iter_name.iter));
        let x_iter_next_arg = loop_spanned_arg(quote_spanned!(span => &mut #x_iter_name));
        let x_iter_snapshot_arg =
            loop_spanned_arg(quote_spanned!(span => &#x_iter_name.snapshot.view()));
        let x_iter_body_old_snapshot_arg =
            loop_spanned_arg(quote_spanned!(span => &#x_iter_body_old.snapshot.view()));

        let mut stmts: Vec<Stmt> = Vec::new();
        let init_inv: Expr = Expr::Verbatim(quote_spanned_vstd!(vstd, expr.span() =>
            #[verifier::custom_err(#exec_snapshot_inv_msg)]
            #vstd::prelude::spec_eq(#x_iter_name.snapshot.view(), #x_snapshot)
        ));
        let wf_inv: Expr = Expr::Verbatim(quote_spanned!( expr.span() =>
            #[verifier::custom_err(#exec_wf_inv_msg)]
            #x_iter_name.wf()
        ));
        let some_inv: Expr = Expr::Verbatim(quote_spanned_vstd!(vstd, expr.span() =>
            #[verifier::custom_err(#decrease_is_some_msg)]
            #[#VERUS_INTERNAL(auto_decreases)]
            #vstd::prelude::is_variant(#vstd::std_specs::iter::IteratorSpec::decrease(#x_iter_decrease_arg), "Some")
        ));
        let invariant_for = if let Some(mut invariant) = invariant {
            for inv in &mut invariant.exprs.exprs {
                *inv = Expr::Verbatim(quote_spanned_vstd!(vstd, inv.span() => {
                    let #pat = #vstd::std_specs::iter::IteratorSpec::peek(#x_iter_snapshot_arg, #x_iter_name.index.view())
                        .unwrap_or(#vstd::pervasive::arbitrary());
                    #inv
                }));
            }
            if no_loop_invariant.is_none() {
                invariant.exprs.exprs.insert(0, init_inv);
                invariant.exprs.exprs.insert(1, wf_inv);
            }
            Some(Invariant { token: Token![invariant](span), exprs: invariant.exprs })
        } else if no_loop_invariant.is_none() {
            Some(parse_quote_spanned!(span => invariant #init_inv, #wf_inv,))
        } else {
            None
        };
        let inv_except_break = if let Some(mut invariant_except_break) = invariant_except_break {
            for inv in &mut invariant_except_break.exprs.exprs {
                *inv = Expr::Verbatim(quote_spanned_vstd!(vstd, inv.span() => {
                    let #pat = #vstd::std_specs::iter::IteratorSpec::peek(#x_iter_snapshot_arg, #x_iter_name.index.view())
                        .unwrap_or(#vstd::pervasive::arbitrary());
                    #inv
                }));
            }
            if no_loop_invariant.is_none() {
                invariant_except_break.exprs.exprs.insert(0, some_inv);
            }
            Some(InvariantExceptBreak {
                token: Token![invariant_except_break](span),
                exprs: invariant_except_break.exprs,
            })
        } else if no_loop_invariant.is_none() {
            Some(parse_quote_spanned!(span => invariant_except_break #some_inv,))
        } else {
            None
        };
        if let Some(decreases) = &mut decreases {
            for expr in &mut decreases.exprs.exprs {
                *expr = Expr::Verbatim(quote_spanned_vstd!(vstd, expr.span() => {
                    let #pat = #vstd::std_specs::iter::IteratorSpec::peek(#x_iter_snapshot_arg, #x_iter_name.index.view())
                        .unwrap_or(#vstd::pervasive::arbitrary());
                    #expr
                }));
            }
        } else {
            attrs.push(mk_verus_attr(span, quote! { auto_decreases }));
            decreases = Some(parse_quote_spanned_vstd!(vstd, span =>
                decreases
                    #vstd::std_specs::iter::IteratorSpec::decrease(#x_iter_decrease_arg)
                    //#x_iter_name.iter.decrease()
                    .unwrap_or(#vstd::pervasive::arbitrary()),
            ))
        }
        // REVIEW: we might also want no_auto_loop_invariant to suppress the ensures,
        // but at the moment, user-supplied ensures aren't supported, so this would be hard to use.
        let ensure = if no_loop_invariant.is_none() {
            let mut auto_ensures: Ensures = parse_quote_spanned_vstd!(vstd, span =>
                ensures
                    #[#VERUS_INTERNAL(auto_loop_ensures)]
                    #vstd::std_specs::iter::IteratorSpec::produces(#x_iter_snapshot_arg)
                        .all(#vstd::prelude::closure_to_fn_spec(|p: bool| p)),
                    #[#VERUS_INTERNAL(auto_loop_ensures)]
                    #vstd::prelude::spec_eq(#x_iter_name.index.view(), #x_iter_name.seq().len()),
                    true,
            );
            if let Some(user_ensures) = ensures {
                for attr in user_ensures.attrs {
                    auto_ensures.attrs.push(attr);
                }
                for expr in user_ensures.exprs.exprs {
                    auto_ensures.exprs.exprs.insert(0, expr);
                }
            }
            Some(auto_ensures)
        } else {
            None
        };
        self.add_loop_specs(&mut stmts, inv_except_break, invariant_for, None, ensure, decreases);
        let body_exec = Expr::Verbatim(quote_spanned_vstd!(vstd, span => {
            #[#VERUS_INTERNAL(spec)]
            #[#VERUS_INTERNAL(unwrapped_binding)]
            let #x_iter_body_old;
            #[verifier::proof_block]
            {
                #x_iter_body_old = #x_iter_name;
            }
            #[allow(non_snake_case)]
            let mut #x_loop_next;
            match #vstd::std_specs::iter::VerusForLoopWrapper::next(#x_iter_next_arg) {
                ::core::option::Option::Some(#x_loop_val) => {
                    #x_loop_next = #x_loop_val;
                }
                ::core::option::Option::None => break,
            };
            let #pat = #x_loop_next;
            #[verifier::proof_block]
            {
                // This assertion helps add the results of the peek operation into Z3's context
                #vstd::prelude::assert_(#vstd::std_specs::iter::trigger_peek_implications(
                    #vstd::std_specs::iter::IteratorSpec::peek(#x_iter_body_old_snapshot_arg, #x_iter_body_old.index.view())
                ));
            }
            #[#VERUS_INTERNAL(spec)]
            #[#VERUS_INTERNAL(unwrapped_binding)]
            let #x_iter_name;
            #[verifier::proof_block]
            {
                #x_iter_name = #x_iter_body_old;
            }
            let () = #body;
        }));
        let mut body: Block = parse_quote_spanned!(span => { #body_exec });
        body.stmts.splice(0..0, stmts);

        let mut loop_expr: ExprLoop = parse_quote_spanned!(span => loop #body);
        loop_expr.label = label;
        loop_expr.attrs = attrs;
        // The `_` in `<_ as IntoIterator>` has the loop's span, so when `e` is not an iterator,
        // rustc reports "`T` is not an iterator" once, at the loop, for this call and for
        // `VerusForLoopWrapper::new`, which needs the same bound.
        let f = Expr::Verbatim(quote_spanned_vstd!(vstd, span => {
            #[allow(non_snake_case)]
            let #x_loop_result = match <_ as ::core::iter::IntoIterator>::into_iter(#expr) {
                #[allow(non_snake_case)]
                #x_exec_iter => {
                    #[allow(non_snake_case)]
                    let mut #x_iter_name = #vstd::std_specs::iter::VerusForLoopWrapper::new(
                        #x_exec_iter_arg,
                    );
                    // Hold on to the initial snapshot value so that after the loop, we know it didn't change
                    #[allow(non_snake_case)]
                    #[#VERUS_INTERNAL(spec)]
                    #[#VERUS_INTERNAL(unwrapped_binding)]
                    let #x_snapshot;
                    #[verifier::proof_block]
                    {
                        #x_snapshot = #x_iter_name.snapshot.view();
                    }
                    #[verifier::allow_complex_invariants]
                    #loop_expr
                }
            };
            #x_loop_result
        }));
        let f = Expr::Verbatim(quote_spanned!(span => #(#cfg_attrs)* {
            #[#VERUS_INTERNAL(loop_isolation_boundary)]
            #f
        }));
        //eprintln!("{}", verus_prettyplease::unparse_expr(&f));
        f
    }

    fn extract_quant_triggers(
        &mut self,
        inner_attrs: Vec<Attribute>,
        span: Span,
    ) -> Result<ExtractQuantTriggersFound, Box<Expr>> {
        let mut triggers: Vec<Expr> = Vec::new();
        for attr in inner_attrs {
            use verus_syn::Meta;
            let trigger: verus_syn::Result<Punctuated<Expr, Token![,]>> = match &attr.meta {
                Meta::Path(_) => Ok(Punctuated::new()),
                Meta::List(list) => {
                    let spec: verus_syn::Result<verus_syn::Specification> =
                        verus_syn::parse2(list.tokens.clone());
                    spec.map(|e| e.exprs)
                }
                Meta::NameValue(_) => Err(verus_syn::Error::new(span, "expected trigger")),
            };
            let path_segments_str =
                attr.path().segments.iter().map(|x| x.ident.to_string()).collect::<Vec<_>>();
            let ident_str = match &path_segments_str[..] {
                [attr_name] => Some(attr_name),
                _ => None,
            };
            match (trigger, ident_str) {
                (Ok(trigger), Some(id)) if id == &"auto" && trigger.len() == 0 => {
                    return Ok(ExtractQuantTriggersFound::Auto);
                }
                (Ok(trigger), Some(id)) if id == &"all_triggers" && trigger.len() == 0 => {
                    return Ok(ExtractQuantTriggersFound::AllTriggers);
                }
                (Ok(trigger), Some(id)) if id == &"trigger" => {
                    let mut exprs = trigger;
                    for expr in exprs.iter_mut() {
                        self.visit_expr_mut(expr);
                    }
                    let tuple = ExprTuple { attrs: vec![], paren_token: Paren(span), elems: exprs };
                    triggers.push(Expr::Tuple(tuple));
                }
                (Err(err), _) => {
                    let span = attr.span();
                    let err = err.to_string();

                    return Err(Box::new(Expr::Verbatim(
                        quote_spanned!(span => ::core::compile_error!(#err)),
                    )));
                }
                _ => {
                    let span = attr.span();
                    return Err(Box::new(Expr::Verbatim(
                        quote_spanned!(span => ::core::compile_error!("expected trigger")),
                    )));
                }
            }
        }

        Ok(if triggers.len() > 0 {
            let mut elems = Punctuated::new();
            for elem in triggers {
                elems.push(elem);
                elems.push_punct(Token![,](span));
            }
            ExtractQuantTriggersFound::Triggers(ExprTuple {
                attrs: vec![],
                paren_token: Paren(span),
                elems,
            })
        } else {
            ExtractQuantTriggersFound::None
        })
    }

    fn visit_expr_with_arith(&mut self, expr: &mut Expr, arith_mode: InsideArith) {
        if !(self.inside_ghost > 0 && self.erase_ghost.erase()) || self.inside_const {
            let is_inside_arith = self.inside_arith;
            self.inside_arith = arith_mode;
            visit_expr_mut(self, expr);
            self.inside_arith = is_inside_arith;
        }
    }

    fn normalize_expr_proof_note_attrs(&mut self, expr: &mut Expr) {
        if matches!(expr, Expr::Assert(_) | Expr::Assume(_)) {
            return;
        }

        let (proof_note_attrs, other_attrs) =
            split_off_proof_note_attrs(expr.replace_attrs(Vec::new()));
        expr.replace_attrs(other_attrs);

        if proof_note_attrs.is_empty() {
            return;
        }

        let inner = take_expr(expr);
        *expr = wrap_expr_with_attrs(inner, proof_note_attrs);
    }
}

enum ExtractQuantTriggersFound {
    Auto,
    AllTriggers,
    Triggers(ExprTuple),
    None,
}

// For
// assert(false && E::A matches E::A ==> true);
// to preserve && precedence it would turn into
//     if let E::A = E::A { false && true ==> true } else { false && false ==> true }
//
//     assert(v == 4 && x matches E::A { v } ==> v == 4);
//
//     if let E::A { v } = x { v == 4 && true ==> true } else { v == 4 && false ==> true }
//
// For
//     assert(true || E::A matches E::A ==> true);
// to preserve || precedence it would turn into
//     if let E::A = E::A { true } else { false || false ==> true }

impl VisitMut for Visitor {
    fn visit_stmt_mut(&mut self, stmt: &mut Stmt) {
        if let Some(source) = &mut self.source_erasure {
            source.expression_is_statement = matches!(stmt, Stmt::Expr(_, _));
        }
        verus_syn::visit_mut::visit_stmt_mut(self, stmt);
        if let Some(source) = &mut self.source_erasure {
            source.expression_is_statement = false;
        }
    }

    fn visit_signature_mut(&mut self, sig: &mut Signature) {
        if self.source_erasure.is_some() {
            self.visit_source_signature(sig);
        } else {
            verus_syn::visit_mut::visit_signature_mut(self, sig);
        }
    }

    fn visit_return_type_mut(&mut self, output: &mut verus_syn::ReturnType) {
        if self.source_erasure.is_some() {
            self.visit_source_return_type(output);
        } else {
            verus_syn::visit_mut::visit_return_type_mut(self, output);
        }
    }

    fn visit_macro_mut(&mut self, mac: &mut verus_syn::Macro) {
        if self.source_erasure.is_some() {
            self.visit_source_macro(mac);
        } else {
            verus_syn::visit_mut::visit_macro_mut(self, mac);
        }
    }

    fn visit_item_mut(&mut self, item: &mut Item) {
        if self.source_erasure.is_some() {
            if self.record_cfg_item_erasure(item) {
                return;
            }
            match item {
                Item::AssumeSpecification(_)
                | Item::Global(_)
                | Item::BroadcastUse(_)
                | Item::BroadcastGroup(_) => {
                    self.record_erasure(item);
                    return;
                }
                Item::Macro(mac) => {
                    if crate::source_erase::is_item_wrapper(&mac.mac.path)
                        || crate::source_erase::is_expanded_item_macro(&mac.mac.path)
                    {
                        self.record_erasure(&mac.semi_token);
                    }
                }
                _ => {}
            }
        }
        verus_syn::visit_mut::visit_item_mut(self, item);
    }

    fn visit_impl_item_mut(&mut self, item: &mut ImplItem) {
        if self.source_erasure.is_some() && self.record_cfg_item_erasure(item) {
            return;
        }
        if self.source_erasure.is_some() && matches!(item, ImplItem::BroadcastGroup(_)) {
            self.record_erasure(item);
            return;
        }
        if self.source_erasure.is_some() {
            if let ImplItem::Macro(mac) = item {
                if crate::source_erase::is_item_wrapper(&mac.mac.path) {
                    self.record_erasure(&mac.semi_token);
                }
            }
        }
        verus_syn::visit_mut::visit_impl_item_mut(self, item);
    }

    fn visit_trait_item_mut(&mut self, item: &mut TraitItem) {
        if self.source_erasure.is_some() && self.record_cfg_item_erasure(item) {
            return;
        }
        verus_syn::visit_mut::visit_trait_item_mut(self, item);
    }

    fn visit_foreign_item_mut(&mut self, item: &mut verus_syn::ForeignItem) {
        if self.source_erasure.is_some() && self.record_cfg_item_erasure(item) {
            return;
        }
        verus_syn::visit_mut::visit_foreign_item_mut(self, item);
    }

    fn visit_expr_for_loop_mut(&mut self, expr: &mut ExprForLoop) {
        if self.source_erasure.is_some() {
            self.take_ghost(&mut expr.invariant_except_break);
            self.take_ghost(&mut expr.invariant);
            self.take_ghost(&mut expr.ensures);
            self.take_ghost(&mut expr.decreases);
            if let Some(name) = &expr.expr_name {
                self.record_erasure(&name.0);
                self.record_erasure(&name.1);
            }
            expr.expr_name = None;
        }
        verus_syn::visit_mut::visit_expr_for_loop_mut(self, expr);
    }

    fn visit_expr_closure_mut(&mut self, expr: &mut verus_syn::ExprClosure) {
        if self.source_erasure.is_some() {
            self.take_ghost(&mut expr.requires);
            self.take_ghost(&mut expr.ensures);
        }
        verus_syn::visit_mut::visit_expr_closure_mut(self, expr);
    }

    fn visit_expr_mut(&mut self, expr: &mut Expr) {
        if let Some(source) = &self.source_erasure {
            let in_verus = source.verus_depth > 0;
            if matches!(expr, Expr::Block(block) if has_ghost_mode(&block.attrs)) {
                self.erase_source_expr(expr);
                return;
            }
            if in_verus
                && (self.handle_assume(expr)
                    || self.handle_assert(expr)
                    || self.handle_assert_forall(expr)
                    || self.handle_reveal_hide(expr)
                    || self.handle_mode_blocks(expr))
            {
                return;
            }
            // Ghost/Tracked constructors also occur in attribute syntax.
            if !in_verus && self.handle_mode_blocks(expr) {
                return;
            }
            match expr {
                Expr::Call(call) => {
                    self.record_erasure(&call.atomically);
                    call.atomically = None;
                }
                Expr::MethodCall(call) => {
                    self.record_erasure(&call.atomically);
                    call.atomically = None;
                }
                Expr::Macro(mac) if crate::source_erase::is_proof_macro(&mac.mac.path) => {
                    self.erase_source_expr(expr);
                    return;
                }
                _ => {}
            }
            self.source_erasure.as_mut().unwrap().expression_is_statement = false;
            visit_expr_mut(self, expr);
            return;
        }
        self.handle_atomic_call(expr);
        self.normalize_expr_proof_note_attrs(expr);

        if self.chain_operators(expr)
            || self.closure_quant_operators(expr)
            || self.handle_binary_ops(expr)
            || self.handle_assume(expr)
            || self.handle_assert(expr)
            || self.handle_assert_forall(expr)
            || self.handle_reveal_hide(expr)
            || self.handle_mode_blocks(expr)
            || self.handle_cast(expr)
            || self.handle_lit_int(expr)
            || self.handle_lit_float(expr)
            || self.handle_closures(expr)
            || self.handle_unary_ops(expr)
            || self.handle_big_and_big_or(expr)
            || self.handle_spec_operators(expr)
        {
            return;
        }

        let sub_inside_arith = match expr {
            Expr::Paren(..) | Expr::Block(..) | Expr::Group(..) => self.inside_arith,
            Expr::Range(..) => self.inside_arith,
            _ => InsideArith::None,
        };
        let sub_assign_to = match expr {
            Expr::Field(..) => self.assign_to,
            _ => false,
        };

        // Recursively call visit_expr_mut
        let is_inside_ghost = self.inside_ghost > 0;
        let is_inside_arith = self.inside_arith;
        let is_assign_to = self.assign_to;
        self.inside_arith = sub_inside_arith;
        self.assign_to = sub_assign_to;
        let assign_left = if let Expr::Assign(assign) = expr {
            let mut left = take_expr(&mut assign.left);
            self.assign_to = true;
            self.visit_expr_mut(&mut left);
            self.assign_to = false;
            Some(left)
        } else {
            None
        };
        if !(is_inside_ghost && self.erase_ghost.erase()) || self.inside_const {
            visit_expr_mut(self, expr);
        }
        if let Expr::Assign(assign) = expr {
            *assign.left = assign_left.expect("assign_left");
        }
        self.inside_arith = is_inside_arith;
        self.assign_to = is_assign_to;

        if let Expr::Macro(macro_expr) = expr {
            self.rewrite_macro_call(&mut macro_expr.mac);
        }

        let do_replace = match &expr {
            Expr::ForLoop(..) => true,
            _ => false,
        };
        if do_replace && !self.inside_pat_or_type() {
            match take_expr(expr) {
                Expr::ForLoop(for_loop) => {
                    *expr = self.desugar_for_loop(for_loop);
                }
                _ => panic!("expected to replace expression"),
            }
        }
    }

    fn visit_pat_mut(&mut self, pat: &mut Pat) {
        self.inside_pat += 1;
        verus_syn::visit_mut::visit_pat_mut(self, pat);
        self.inside_pat -= 1;
    }

    fn visit_attribute_mut(&mut self, attr: &mut Attribute) {
        if self.source_erasure.is_some() {
            self.visit_source_attribute(attr);
            return;
        }
        fn path_verifier(
            span: Span,
        ) -> Punctuated<verus_syn::PathSegment, verus_syn::token::PathSep> {
            let mut path_segments = Punctuated::new();
            path_segments.push(verus_syn::PathSegment {
                ident: Ident::new("verifier", span),
                arguments: verus_syn::PathArguments::None,
            });
            path_segments
        }
        fn invalid_attribute(span: Span, trigger: bool) -> Attribute {
            let mut path_segments = path_verifier(span);
            path_segments.push(verus_syn::PathSegment {
                ident: if trigger {
                    Ident::new("invalid_trigger_attribute", span)
                } else {
                    Ident::new("invalid_attribute", span)
                },
                arguments: verus_syn::PathArguments::None,
            });
            let path = Path { leading_colon: None, segments: path_segments };
            Attribute {
                pound_token: token::Pound { spans: [span] },
                style: verus_syn::AttrStyle::Outer,
                bracket_token: token::Bracket { span: into_spans(span) },
                meta: verus_syn::Meta::Path(path),
            }
        }
        if let verus_syn::AttrStyle::Outer = attr.style {
            match &attr.path().segments.iter().map(|x| &x.ident).collect::<Vec<_>>()[..] {
                [attr_name] if *attr_name == "trigger" => {
                    let mut valid = true;
                    if let verus_syn::Meta::List(list) = &attr.meta {
                        if !list.tokens.is_empty() {
                            *attr = invalid_attribute(attr.span(), true);
                            valid = false;
                        }
                    }
                    if valid {
                        *attr = mk_verus_attr(attr.span(), quote! { trigger });
                    }
                }
                [attr_name] if *attr_name == "via_fn" => {
                    *attr = mk_verus_attr(attr.span(), quote! { via });
                }
                [attr_name] if *attr_name == "verifier" => {
                    let span = attr.span();
                    let Ok(parsed) = attr.parse_args_with(
                        Punctuated::<verus_syn::Meta, Token![,]>::parse_terminated,
                    ) else {
                        *attr = invalid_attribute(span, false);
                        return;
                    };
                    match parsed {
                        meta_list if meta_list.len() == 1 => {
                            let (second_segment, nested) = match &meta_list[0] {
                                verus_syn::Meta::List(meta_list) => {
                                    let rest = &meta_list.tokens;
                                    (&meta_list.path.segments[0], Some(quote! { #rest }))
                                }
                                verus_syn::Meta::Path(meta_path) => (&meta_path.segments[0], None),
                                _ => {
                                    *attr = invalid_attribute(span, false);
                                    return;
                                }
                            };
                            let mut path_segments = path_verifier(span);
                            path_segments.push(second_segment.clone());
                            let path = Path { leading_colon: None, segments: path_segments };
                            let meta = if let Some(nested) = nested {
                                verus_syn::Meta::List(verus_syn::MetaList {
                                    path,
                                    delimiter: verus_syn::MacroDelimiter::Paren(token::Paren {
                                        span: into_spans(span),
                                    }),
                                    tokens: quote! { #nested },
                                })
                            } else {
                                verus_syn::Meta::Path(path)
                            };
                            *attr = Attribute {
                                pound_token: token::Pound { spans: [span] },
                                style: verus_syn::AttrStyle::Outer,
                                bracket_token: token::Bracket { span: into_spans(span) },
                                meta,
                            };
                        }
                        _ => {
                            *attr = invalid_attribute(span, false);
                            return;
                        }
                    }
                }
                _ => (),
            }
        }

        if let verus_syn::AttrStyle::Inner(_) = attr.style {
            match &attr.path().segments.iter().map(|x| &x.ident).collect::<Vec<_>>()[..] {
                [attr_name] if *attr_name == "trigger" => {
                    // process something like: #![trigger f(a, b), g(c, d)]
                    use verus_syn::Meta;
                    match &mut attr.meta {
                        Meta::Path(_) => {}
                        Meta::List(list) => {
                            // list.tokens is f(a, b), g(c, d)
                            // turn this into a tuple (f(a, b), g(c, d)),
                            // parse it into an Expr, visit the Expr, turn the Expr back into tokens,
                            // remove the ( and ).
                            let old_stream = proc_macro::TokenStream::from(list.tokens.clone());
                            let mut tuple_stream = proc_macro::TokenStream::new();
                            let group = proc_macro::Group::new(
                                proc_macro::Delimiter::Parenthesis,
                                old_stream,
                            );
                            tuple_stream.extend(vec![proc_macro::TokenTree::Group(group)]);
                            let mut new_tuples = self.visit_stream_expr(tuple_stream).into_iter();
                            let new_tuple = new_tuples.next().expect("visited tuple");
                            assert!(new_tuples.next().is_none());
                            if let proc_macro::TokenTree::Group(group) = new_tuple {
                                assert!(group.delimiter() == proc_macro::Delimiter::Parenthesis);
                                list.tokens = proc_macro2::TokenStream::from(group.stream());
                            } else {
                                panic!("expected tuple");
                            }
                        }
                        Meta::NameValue(_) => {}
                    }
                }
                _ => (),
            }
        }
    }

    fn visit_expr_while_mut(&mut self, expr_while: &mut ExprWhile) {
        visit_expr_while_mut(self, expr_while);
        let invariant_except_breaks = self.take_ghost(&mut expr_while.invariant_except_break);
        let invariants = self.take_ghost(&mut expr_while.invariant);
        let invariant_ensures = self.take_ghost(&mut expr_while.invariant_ensures);
        let ensures = self.take_ghost(&mut expr_while.ensures);
        let decreases = self.take_ghost(&mut expr_while.decreases);
        let mut stmts: Vec<Stmt> = Vec::new();
        self.add_loop_specs(
            &mut stmts,
            invariant_except_breaks,
            invariants,
            invariant_ensures,
            ensures,
            decreases,
        );
        expr_while.body.stmts.splice(0..0, stmts);
    }

    fn visit_expr_loop_mut(&mut self, expr_loop: &mut ExprLoop) {
        visit_expr_loop_mut(self, expr_loop);
        let invariant_except_breaks = self.take_ghost(&mut expr_loop.invariant_except_break);
        let invariants = self.take_ghost(&mut expr_loop.invariant);
        let invariant_ensures = self.take_ghost(&mut expr_loop.invariant_ensures);
        let ensures = self.take_ghost(&mut expr_loop.ensures);
        let decreases = self.take_ghost(&mut expr_loop.decreases);
        let mut stmts: Vec<Stmt> = Vec::new();
        self.add_loop_specs(
            &mut stmts,
            invariant_except_breaks,
            invariants,
            invariant_ensures,
            ensures,
            decreases,
        );
        expr_loop.body.stmts.splice(0..0, stmts);
    }

    fn visit_specification_mut(&mut self, spec: &mut verus_syn::Specification) {
        self.inside_ghost += 1;
        visit_specification_mut(self, spec);
        self.inside_ghost -= 1;
    }

    fn visit_local_mut(&mut self, local: &mut Local) {
        // Note: exec-mode "let ghost" and "let tracked" have already been transformed
        // into proof blocks by point, so we don't need to change inside_ghost here.
        if let Some(tracked) = std::mem::take(&mut local.tracked) {
            local.attrs.push(mk_verus_attr(tracked.span, quote! { proof }));
        } else if let Some(ghost) = std::mem::take(&mut local.ghost) {
            local.attrs.push(mk_verus_attr(ghost.span, quote! { spec }));
        }
        visit_local_mut(self, local);
    }

    fn visit_block_mut(&mut self, block: &mut Block) {
        if self.source_erasure.is_some() {
            // Preserve the original statement positions: removing a trailing
            // proof statement must not turn the preceding macro into a value.
            let previous = self.source_erasure.as_ref().unwrap().statement_macro_needs_semi;
            let count = block.stmts.len();
            for (index, stmt) in block.stmts.iter_mut().enumerate() {
                self.source_erasure.as_mut().unwrap().statement_macro_needs_semi = index + 1
                    < count
                    && matches!(stmt, Stmt::Macro(mac) if mac.semi_token.is_none());
                if let Stmt::Item(item) = stmt {
                    let mut items = vec![item.clone()];
                    self.visit_items_prefilter(&mut items);
                    for item in &mut items {
                        self.visit_item_mut(item);
                    }
                } else if !self.visit_stmt_extend(stmt).0 {
                    self.visit_stmt_mut(stmt);
                    self.record_source_stmt(stmt);
                }
            }
            self.source_erasure.as_mut().unwrap().statement_macro_needs_semi = previous;
            return;
        }
        fn visit_items_in_block(stmts: &mut Vec<Stmt>, mut f: impl FnMut(&mut Vec<Item>)) {
            let block_stmts = std::mem::replace(stmts, vec![]);
            for stmt in block_stmts {
                match stmt {
                    stmt @ Stmt::Item(Item::BroadcastUse(_)) => {
                        stmts.push(stmt);
                    }
                    Stmt::Item(item) => {
                        let mut items = vec![item];
                        f(&mut items);
                        stmts.extend(items.into_iter().map(Stmt::Item));
                    }
                    stmt => {
                        stmts.push(stmt);
                    }
                }
            }
        }

        let mut stmts: Vec<Stmt> = Vec::new();
        let has_pre_post_items = block.stmts.iter().any(|s| match s {
            Stmt::Item(Item::BroadcastUse(_)) => false,
            Stmt::Item(_) => true,
            _ => false,
        });
        if has_pre_post_items {
            visit_items_in_block(&mut block.stmts, |items| {
                for item in items.iter_mut() {
                    if let Item::Static(sta) = item {
                        if matches!(sta.mode, FnMode::Default)
                            && !is_external(&sta.attrs)
                            && self.inside_external_code == 0
                        {
                            // There's no way to write `exec static` inside a function body: verus_syn's
                            // statement parser only knows `spec`/`exec const` and `spec`/`proof fn`, so a
                            // local static can't be given a mode. Default it to exec here. This has to
                            // happen before visit_items_prefilter, which copies the mode into the proxy fn.
                            // (Module-level statics still have to say `exec` explicitly.)
                            sta.mode = FnMode::Exec(verus_syn::ModeExec {
                                exec_token: Token![exec](sta.static_token.span),
                            });
                        }
                    }
                }
                self.visit_items_prefilter(items);
            });
        }
        let block_stmts = std::mem::replace(&mut block.stmts, vec![]);
        for mut stmt in block_stmts {
            let (skip, extra_stmts) = self.visit_stmt_extend(&mut stmt);
            if !skip {
                stmts.push(stmt);
            }
            stmts.extend(extra_stmts);
        }
        block.stmts = stmts;
        visit_block_mut(self, block);
        if has_pre_post_items {
            visit_items_in_block(&mut block.stmts, |items| self.visit_items_post(items));
        }
    }

    fn visit_type_param_mut(&mut self, p: &mut verus_syn::TypeParam) {
        self.filter_attrs(&mut p.attrs);
        verus_syn::visit_mut::visit_type_param_mut(self, p);
    }

    fn visit_item_fn_mut(&mut self, fun: &mut ItemFn) {
        if self.source_erasure.is_some() {
            if has_ghost_mode(&fun.attrs) {
                self.record_fn_erasure(fun, &fun.sig);
            } else {
                visit_item_fn_mut(self, fun);
            }
            return;
        }
        // Process rustdoc before processing the ItemFn itself.
        // That way, the generated rustdoc gets the prettier syntax instead of the
        // de-sugared syntax.
        if self.rustdoc {
            crate::rustdoc::process_item_fn(fun);
        }
        let outer_inside_ghost = self.inside_ghost;
        let stmts = self.visit_fn(
            &mut fun.attrs,
            Some(&fun.vis),
            &mut fun.sig,
            fun.semi_token,
            false,
            false,
        );
        fun.block.stmts.splice(0..0, stmts);
        fun.semi_token = None;
        let is_external_code = has_external_code(&fun.attrs);
        if is_external_code {
            self.inside_external_code += 1;
        }
        visit_item_fn_mut(self, fun);
        if is_external_code {
            self.inside_external_code -= 1;
        }
        self.inside_ghost = outer_inside_ghost;
    }

    fn visit_foreign_item_fn_mut(&mut self, fun: &mut verus_syn::ForeignItemFn) {
        fun.attrs.push(mk_verus_attr(fun.span(), quote! { verus_macro }));
    }

    fn visit_impl_item_fn_mut(&mut self, method: &mut ImplItemFn) {
        if self.source_erasure.is_some() {
            if has_ghost_mode(&method.attrs) {
                self.record_fn_erasure(method, &method.sig);
            } else {
                visit_impl_item_fn_mut(self, method);
            }
            return;
        }
        if self.rustdoc {
            crate::rustdoc::process_impl_item_method(method);
        }

        let outer_inside_ghost = self.inside_ghost;
        let stmts = self.visit_fn(
            &mut method.attrs,
            Some(&method.vis),
            &mut method.sig,
            method.semi_token,
            false,
            true,
        );
        method.block.stmts.splice(0..0, stmts);
        method.semi_token = None;
        let is_external_code = has_external_code(&method.attrs);
        if is_external_code {
            self.inside_external_code += 1;
        }
        visit_impl_item_fn_mut(self, method);
        if is_external_code {
            self.inside_external_code -= 1;
        }
        self.inside_ghost = outer_inside_ghost;
    }

    fn visit_trait_item_fn_mut(&mut self, method: &mut TraitItemFn) {
        if self.source_erasure.is_some() {
            if has_ghost_mode(&method.attrs) {
                self.record_fn_erasure(method, &method.sig);
            } else {
                visit_trait_item_fn_mut(self, method);
            }
            return;
        }
        let is_spec_method = method.sig.ident.to_string().starts_with(VERUS_SPEC);
        let outer_inside_ghost = self.inside_ghost;
        let mut stmts =
            self.visit_fn(&mut method.attrs, None, &mut method.sig, method.semi_token, true, true);
        if let Some(block) = &mut method.default {
            block.stmts.splice(0..0, stmts);
        } else if self.erase_ghost.keep() && is_spec_method {
            let span = method.sig.fn_token.span;
            stmts.push(Stmt::Expr(
                Expr::Verbatim(
                    quote_spanned_builtin!(verus_builtin, span => #verus_builtin::no_method_body()),
                ),
                None,
            ));
            let block = Block { brace_token: Brace(span), stmts };
            method.default = Some(block);
        }
        if self.erase_ghost.keep() && is_spec_method {
            method.semi_token = None;
        }
        let is_external_code = has_external_code(&method.attrs);
        if is_external_code {
            self.inside_external_code += 1;
        }
        visit_trait_item_fn_mut(self, method);
        if is_external_code {
            self.inside_external_code -= 1;
        }
        self.inside_ghost = outer_inside_ghost;
    }

    fn visit_item_const_mut(&mut self, con: &mut ItemConst) {
        if self.source_erasure.is_some() {
            if has_ghost_mode(&con.attrs) {
                self.record_erasure(con);
                return;
            }
            self.record_erasure(&con.publish);
            self.record_erasure(&con.mode);
            self.take_ghost(&mut con.ensures);
            self.record_const_block(&con.block);
            visit_item_const_mut(self, con);
            return;
        }
        let outer_inside_ghost = self.inside_ghost;
        let outer_inside_const = self.inside_const;
        let mode = self.visit_const_or_static(
            con.const_token.span,
            &mut con.attrs,
            Some(&con.vis),
            &mut con.publish,
            &mut con.mode,
        );
        self.desugar_const_or_static(
            &mode,
            &mut con.ensures,
            &mut con.block,
            &mut con.expr,
            &mut con.eq_token,
            &mut con.semi_token,
            &con.ty,
            con.const_token.span,
        );
        visit_item_const_mut(self, con);
        self.inside_ghost = outer_inside_ghost;
        self.inside_const = outer_inside_const;
    }

    fn visit_item_static_mut(&mut self, sta: &mut ItemStatic) {
        if self.source_erasure.is_some() {
            if has_ghost_mode(&sta.attrs)
                || matches!(
                    sta.mode,
                    FnMode::Spec(_)
                        | FnMode::SpecChecked(_)
                        | FnMode::Proof(_)
                        | FnMode::ProofAxiom(_)
                )
            {
                self.record_erasure(sta);
                return;
            }
            self.record_erasure(&sta.publish);
            self.record_erasure(&sta.mode);
            self.take_ghost(&mut sta.ensures);
            self.record_const_block(&sta.block);
            visit_item_static_mut(self, sta);
            return;
        }
        let outer_inside_ghost = self.inside_ghost;
        let outer_inside_const = self.inside_const;
        let mode = self.visit_const_or_static(
            sta.static_token.span,
            &mut sta.attrs,
            Some(&sta.vis),
            &mut sta.publish,
            &mut sta.mode,
        );
        self.desugar_const_or_static(
            &mode,
            &mut sta.ensures,
            &mut sta.block,
            &mut sta.expr,
            &mut sta.eq_token,
            &mut sta.semi_token,
            &sta.ty,
            sta.static_token.span,
        );
        visit_item_static_mut(self, sta);
        self.inside_ghost = outer_inside_ghost;
        self.inside_const = outer_inside_const;
    }

    fn visit_impl_item_const_mut(&mut self, con: &mut verus_syn::ImplItemConst) {
        if self.source_erasure.is_some() {
            if has_ghost_mode(&con.attrs) {
                self.record_erasure(con);
                return;
            }
            self.record_erasure(&con.publish);
            self.record_erasure(&con.mode);
            self.take_ghost(&mut con.ensures);
            self.record_const_block(&con.block);
            visit_impl_item_const_mut(self, con);
            return;
        }
        let outer_inside_ghost = self.inside_ghost;
        let outer_inside_const = self.inside_const;
        let mode = self.visit_const_or_static(
            con.const_token.span,
            &mut con.attrs,
            Some(&con.vis),
            &mut con.publish,
            &mut con.mode,
        );
        self.desugar_const_or_static(
            &mode,
            &mut con.ensures,
            &mut con.block,
            &mut con.expr,
            &mut con.eq_token,
            &mut con.semi_token,
            &con.ty,
            con.const_token.span,
        );
        visit_impl_item_const_mut(self, con);
        self.inside_ghost = outer_inside_ghost;
        self.inside_const = outer_inside_const;
    }

    fn visit_trait_item_const_mut(&mut self, con: &mut verus_syn::TraitItemConst) {
        if self.source_erasure.is_some() {
            if has_ghost_mode(&con.attrs) {
                self.record_erasure(con);
                return;
            }
            self.record_erasure(&con.publish);
            self.record_erasure(&con.mode);
        }
        verus_syn::visit_mut::visit_trait_item_const_mut(self, con);
    }

    fn visit_field_mut(&mut self, field: &mut Field) {
        if self.source_erasure.is_some() {
            self.record_erasure(&field.mode);
            visit_field_mut(self, field);
            return;
        }
        visit_field_mut(self, field);
        field.attrs.extend(data_mode_attrs(&field.mode));
        field.mode = DataMode::Default;
        self.filter_attrs(&mut field.attrs);
    }

    fn visit_item_enum_mut(&mut self, item: &mut ItemEnum) {
        if self.source_erasure.is_some() {
            self.record_erasure(&item.mode);
            visit_item_enum_mut(self, item);
            return;
        }
        if self.source_erasure.is_none() {
            item.attrs.push(mk_verus_attr(item.span(), quote! { verus_macro }));
        }
        visit_item_enum_mut(self, item);
        item.attrs.extend(data_mode_attrs(&item.mode));
        item.mode = DataMode::Default;
        self.filter_attrs(&mut item.attrs);
    }

    fn visit_item_union_mut(&mut self, item: &mut ItemUnion) {
        if self.source_erasure.is_none() {
            item.attrs.push(mk_verus_attr(item.span(), quote! { verus_macro }));
        }
        visit_item_union_mut(self, item);
        self.filter_attrs(&mut item.attrs);
    }

    fn visit_item_struct_mut(&mut self, item: &mut ItemStruct) {
        if self.source_erasure.is_some() {
            self.record_erasure(&item.mode);
            visit_item_struct_mut(self, item);
            return;
        }
        if self.source_erasure.is_none() {
            item.attrs.push(mk_verus_attr(item.span(), quote! { verus_macro }));
        }
        visit_item_struct_mut(self, item);
        item.attrs.extend(data_mode_attrs(&item.mode));
        item.mode = DataMode::Default;
        self.filter_attrs(&mut item.attrs);
    }

    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
    fn visit_type_mut(&mut self, ty: &mut Type) {
        if self.source_erasure.is_some() {
            verus_syn::visit_mut::visit_type_mut(self, ty);
            return;
        }
        self.inside_type += 1;
        verus_syn::visit_mut::visit_type_mut(self, ty);
        self.inside_type -= 1;

        let span = ty.span();
        let tmp_ty = take_type(ty);

        match tmp_ty {
            Type::FnSpec(TypeFnSpec {
                spec_fn_token: _,
                fn_spec_token,
                paren_token: _,
                inputs,
                output,
            }) => {
                #[cfg(verus_keep_ghost)]
                if proc_macro::is_available() && fn_spec_token.is_some() {
                    proc_macro::Diagnostic::spanned(
                        span.unwrap(),
                        proc_macro::Level::Warning,
                        "FnSpec is deprecated - use spec_fn instead",
                    )
                    .emit();
                }

                // Turn `FnSpec(Args...) -> Output`
                // into `FnSpec<Args, Output>`
                // Note that we have to turn `Args` into a tuple type, e.g.
                //
                // `FnSpec() -> Output`      -->  `FnSpec<(), Output>`
                // `FnSpec(X) -> Output`     -->  `FnSpec<(X, ), Output>`
                // `FnSpec(X, Y) -> Output`  -->  `FnSpec<(X, Y, ), Output>`

                let mut param_types: Vec<&Type> = Vec::new();
                for bare_fn_arg in inputs.iter() {
                    let BareFnArg { attrs, name: _, ty: param_ty } = bare_fn_arg;
                    if attrs.len() > 0 {
                        *ty = Type::Verbatim(quote_spanned!(attrs[0].span() =>
                            ::core::compile_error!("'tracked' not supported here")
                        ));
                        return;
                    }
                    param_types.push(param_ty);
                }

                let out_type: Type = match output {
                    ReturnType::Default => Type::Verbatim(quote_spanned! { span => () }),
                    ReturnType::Type(_, opt_tracked, opt_name, out_type) => {
                        if let Some(tracked) = opt_tracked {
                            *ty = Type::Verbatim(quote_spanned!(tracked.span() =>
                                ::core::compile_error!("'tracked' not supported here")
                            ));
                            return;
                        }
                        if let Some(name) = opt_name {
                            *ty = Type::Verbatim(quote_spanned!(name.1.span() =>
                                ::core::compile_error!("return-value name not expected here")
                            ));
                            return;
                        }
                        *out_type
                    }
                };

                *ty = Type::Verbatim(quote_spanned_builtin! { verus_builtin, span =>
                    #verus_builtin::FnSpec<(#(#param_types ,)*), #out_type>
                });
            }
            Type::FnProof(TypeFnProof {
                proof_fn_token: _,
                generics,
                options,
                paren_token: _,
                inputs,
                output,
            }) => {
                let mut param_types: Vec<&Type> = Vec::new();
                for input in inputs.iter() {
                    param_types.push(&input.arg.ty);
                }
                let (out_type, out_tracked) = match output {
                    ReturnType::Default => (Type::Verbatim(quote_spanned! { span => () }), false),
                    ReturnType::Type(_, tracked, opt_name, out_type) => {
                        if let Some(name) = opt_name {
                            *ty = Type::Verbatim(quote_spanned!(name.1.span() =>
                                ::core::compile_error!("return-value name not expected here")
                            ));
                            return;
                        }
                        (*out_type, tracked.is_some())
                    }
                };
                let (life, options_arg) = if let Some(generics) = &generics {
                    use verus_syn::GenericArgument;
                    let args: Vec<&GenericArgument> = generics.args.iter().collect();
                    match &args[..] {
                        [] => (None, None),
                        [l @ GenericArgument::Lifetime(_)] => (Some((*l).clone()), None),
                        [GenericArgument::Type(t)] if options.is_none() => {
                            (None, Some((*t).clone()))
                        }
                        [l @ GenericArgument::Lifetime(_), GenericArgument::Type(t)]
                            if options.is_none() =>
                        {
                            (Some((*l).clone()), Some((*t).clone()))
                        }
                        _ => {
                            *ty = Type::Verbatim(quote_spanned!(generics.span() =>
                                ::core::compile_error!("unexpected generic arguments to proof_fn")
                            ));
                            return;
                        }
                    }
                } else {
                    (None, None)
                };
                let options_arg = if let Some(options_arg) = options_arg {
                    options_arg
                } else {
                    let opts = match ProofFnOptions::parse_opt(&options) {
                        Ok(opts) => opts,
                        Err(err) => {
                            *ty = Type::Verbatim(quote_spanned!(options.span() =>
                                ::core::compile_error!(#err)
                            ));
                            return;
                        }
                    };
                    let (usage, req_ens, copy, send, sync, opens) = opts.to_types(options.span());
                    Type::Verbatim(quote_spanned_builtin!(verus_builtin, span =>
                        #verus_builtin::FOpts<#usage, #req_ens, #copy, #send, #sync, #opens>
                    ))
                };

                let arg_modes =
                    proof_fn_tracks_to_type(span, inputs.iter().map(|x| x.tracked_token.is_some()));
                let out_mode = proof_fn_track_to_type(span, out_tracked);
                if let Some(life) = life {
                    *ty = Type::Verbatim(quote_spanned_builtin!(verus_builtin, span =>
                        #verus_builtin::FnProof<#life, #options_arg, #arg_modes, #out_mode, (#(#param_types ,)*), #out_type>
                    ));
                } else {
                    *ty = Type::Verbatim(quote_spanned_builtin!(verus_builtin, span =>
                        #verus_builtin::FnProof<#options_arg, #arg_modes, #out_mode, (#(#param_types ,)*), #out_type>
                    ));
                }
            }
            _ => {
                *ty = tmp_ty;
            }
        }
    }

    fn visit_path_mut(&mut self, path: &mut Path) {
        // generic type arguments can appear inside paths
        self.inside_type += 1;
        verus_syn::visit_mut::visit_path_mut(self, path);
        self.inside_type -= 1;
    }

    fn visit_generic_argument_mut(&mut self, arg: &mut GenericArgument) {
        self.inside_type += 1;
        verus_syn::visit_mut::visit_generic_argument_mut(self, arg);
        self.inside_type -= 1;
    }

    fn visit_item_mod_mut(&mut self, item: &mut ItemMod) {
        if self.source_erasure.is_some() {
            if let Some((_, items)) = &mut item.content {
                self.visit_items_prefilter(items);
            }
            verus_syn::visit_mut::visit_item_mod_mut(self, item);
            return;
        }
        if self.source_erasure.is_none() {
            item.attrs.push(mk_verus_attr(item.span(), quote! { verus_macro }));
        }
        if let Some((_, items)) = &mut item.content {
            self.visit_items_prefilter(items);
        }
        self.filter_attrs(&mut item.attrs);
        verus_syn::visit_mut::visit_item_mod_mut(self, item);
        if let Some((_, items)) = &mut item.content {
            self.visit_items_post(items);
        }
    }

    fn visit_item_impl_mut(&mut self, imp: &mut ItemImpl) {
        if self.source_erasure.is_some() {
            self.visit_impl_items_prefilter(&mut imp.items, imp.trait_.is_some());
            verus_syn::visit_mut::visit_item_impl_mut(self, imp);
            return;
        }
        let impl_info = (imp.generics.clone(), imp.self_ty.clone());
        let outer_impl = self.inside_impl.replace(Box::new(impl_info));
        if self.source_erasure.is_none() {
            imp.attrs.push(mk_verus_attr(imp.span(), quote! { verus_macro }));
        }
        self.visit_impl_items_prefilter(&mut imp.items, imp.trait_.is_some());
        self.filter_attrs(&mut imp.attrs);
        verus_syn::visit_mut::visit_item_impl_mut(self, imp);
        self.inside_impl = outer_impl;
    }

    fn visit_item_trait_mut(&mut self, tr: &mut ItemTrait) {
        if self.source_erasure.is_some() {
            self.visit_trait_items_prefilter(&mut tr.items);
            verus_syn::visit_mut::visit_item_trait_mut(self, tr);
            return;
        }
        let ident = &tr.ident;
        let (_, ty_generics, _) = tr.generics.split_for_impl();
        let trait_self = quote_spanned!(ident.span() => <Self as #ident #ty_generics>);
        let outer_trait = self.inside_trait.replace(trait_self);
        tr.attrs.push(mk_verus_attr(tr.span(), quote! { verus_macro }));
        self.visit_trait_items_prefilter(&mut tr.items);
        self.filter_attrs(&mut tr.attrs);
        verus_syn::visit_mut::visit_item_trait_mut(self, tr);
        self.inside_trait = outer_trait;
    }

    fn visit_reveal_hide_mut(&mut self, _i: &mut verus_syn::RevealHide) {
        // we have already transformed this, do not recurse into it
    }

    fn visit_item_broadcast_group_mut(&mut self, _i: &mut ItemBroadcastGroup) {
        // we have already transformed this, do not recurse into it
    }
}

pub(crate) struct Items {
    pub(crate) items: Vec<Item>,
}

impl Parse for Items {
    fn parse(input: ParseStream) -> verus_syn::parse::Result<Items> {
        let mut items = Vec::new();
        while !input.is_empty() {
            items.push(input.parse()?);
        }
        Ok(Items { items })
    }
}

pub(crate) struct ImplItems {
    pub(crate) items: Vec<ImplItem>,
}

impl Parse for ImplItems {
    fn parse(input: ParseStream) -> verus_syn::parse::Result<ImplItems> {
        let mut items = Vec::new();
        while !input.is_empty() {
            items.push(input.parse()?);
        }
        Ok(ImplItems { items })
    }
}

#[derive(Debug)]
enum MacroElement {
    Comma(Token![,]),
    Semi(Token![;]),
    FatArrow(Token![=>]),
    Colon(Token![:]),
    Mut(Token![mut]),
    At(Token![@]),
    Expr(Box<Expr>),
}

#[derive(Debug)]
enum MacroElementExplicitExpr {
    Comma(Token![,]),
    Semi(Token![;]),
    FatArrow(Token![=>]),
    Colon(Token![:]),
    ExplicitExpr(Token![@], Token![@], Box<Expr>),
    TT(TokenTree),
}

#[derive(Debug)]
struct MacroElements {
    elements: Vec<MacroElement>,
}

#[derive(Debug)]
struct MacroElementsExplicitExpr {
    elements: Vec<MacroElementExplicitExpr>,
}

#[derive(Debug)]
enum Delimiter {
    Paren(Paren),
    Bracket(Bracket),
    Brace(Brace),
}

#[derive(Debug)]
struct MacroInvoke {
    path: Path,
    bang: Token![!],
    delimiter: Delimiter,
    elements: MacroElements,
}

#[derive(Debug)]
struct MacroInvokeExplicitExpr {
    path: Path,
    bang: Token![!],
    delimiter: Delimiter,
    elements: MacroElementsExplicitExpr,
}

impl Parse for MacroElement {
    fn parse(input: ParseStream) -> verus_syn::parse::Result<MacroElement> {
        if input.peek(Token![,]) {
            Ok(MacroElement::Comma(input.parse()?))
        } else if input.peek(Token![;]) {
            Ok(MacroElement::Semi(input.parse()?))
        } else if input.peek(Token![=>]) {
            Ok(MacroElement::FatArrow(input.parse()?))
        } else if input.peek(Token![:]) {
            Ok(MacroElement::Colon(input.parse()?))
        } else if input.peek(Token![mut]) {
            Ok(MacroElement::Mut(input.parse()?))
        } else if input.peek(Token![@]) {
            Ok(MacroElement::At(input.parse()?))
        } else {
            Ok(MacroElement::Expr(input.parse()?))
        }
    }
}

impl Parse for MacroElementExplicitExpr {
    fn parse(input: ParseStream) -> verus_syn::parse::Result<MacroElementExplicitExpr> {
        if input.peek(Token![,]) {
            Ok(MacroElementExplicitExpr::Comma(input.parse()?))
        } else if input.peek(Token![;]) {
            Ok(MacroElementExplicitExpr::Semi(input.parse()?))
        } else if input.peek(Token![=>]) {
            Ok(MacroElementExplicitExpr::FatArrow(input.parse()?))
        } else if input.peek(Token![:]) {
            Ok(MacroElementExplicitExpr::Colon(input.parse()?))
        } else if input.peek(Token![@]) && input.peek2(Token![@]) {
            let at1 = input.parse()?;
            let at2 = input.parse()?;
            let e = input.parse()?;
            Ok(MacroElementExplicitExpr::ExplicitExpr(at1, at2, e))
        } else {
            Ok(MacroElementExplicitExpr::TT(input.parse()?))
        }
    }
}

impl Parse for MacroElements {
    fn parse(input: ParseStream) -> verus_syn::parse::Result<MacroElements> {
        let mut elements = Vec::new();
        while !input.is_empty() {
            elements.push(input.parse()?);
        }
        Ok(MacroElements { elements })
    }
}

impl Parse for MacroElementsExplicitExpr {
    fn parse(input: ParseStream) -> verus_syn::parse::Result<MacroElementsExplicitExpr> {
        let mut elements = Vec::new();
        while !input.is_empty() {
            elements.push(input.parse()?);
        }
        Ok(MacroElementsExplicitExpr { elements })
    }
}

impl Parse for MacroInvoke {
    fn parse(input: ParseStream) -> verus_syn::parse::Result<MacroInvoke> {
        let path = input.parse()?;
        let bang = input.parse()?;
        let content;
        if input.peek(verus_syn::token::Paren) {
            let paren = parenthesized!(content in input);
            let elements = content.parse()?;
            Ok(MacroInvoke { path, bang, delimiter: Delimiter::Paren(paren), elements })
        } else if input.peek(verus_syn::token::Bracket) {
            let bracket = bracketed!(content in input);
            let elements = content.parse()?;
            Ok(MacroInvoke { path, bang, delimiter: Delimiter::Bracket(bracket), elements })
        } else {
            let brace = braced!(content in input);
            let elements = content.parse()?;
            Ok(MacroInvoke { path, bang, delimiter: Delimiter::Brace(brace), elements })
        }
    }
}

impl Parse for MacroInvokeExplicitExpr {
    fn parse(input: ParseStream) -> verus_syn::parse::Result<MacroInvokeExplicitExpr> {
        let path = input.parse()?;
        let bang = input.parse()?;
        let content;
        if input.peek(verus_syn::token::Paren) {
            let paren = parenthesized!(content in input);
            let elements = content.parse()?;
            Ok(MacroInvokeExplicitExpr { path, bang, delimiter: Delimiter::Paren(paren), elements })
        } else if input.peek(verus_syn::token::Bracket) {
            let bracket = bracketed!(content in input);
            let elements = content.parse()?;
            Ok(MacroInvokeExplicitExpr {
                path,
                bang,
                delimiter: Delimiter::Bracket(bracket),
                elements,
            })
        } else {
            let brace = braced!(content in input);
            let elements = content.parse()?;
            Ok(MacroInvokeExplicitExpr { path, bang, delimiter: Delimiter::Brace(brace), elements })
        }
    }
}

impl ToTokens for MacroElement {
    fn to_tokens(&self, tokens: &mut TokenStream) {
        match self {
            MacroElement::Comma(e) => e.to_tokens(tokens),
            MacroElement::Semi(e) => e.to_tokens(tokens),
            MacroElement::FatArrow(e) => e.to_tokens(tokens),
            MacroElement::Colon(e) => e.to_tokens(tokens),
            MacroElement::Expr(e) => e.to_tokens(tokens),
            MacroElement::Mut(e) => e.to_tokens(tokens),
            MacroElement::At(e) => e.to_tokens(tokens),
        }
    }
}

impl ToTokens for MacroElementExplicitExpr {
    fn to_tokens(&self, tokens: &mut TokenStream) {
        match self {
            MacroElementExplicitExpr::Comma(e) => e.to_tokens(tokens),
            MacroElementExplicitExpr::Semi(e) => e.to_tokens(tokens),
            MacroElementExplicitExpr::FatArrow(e) => e.to_tokens(tokens),
            MacroElementExplicitExpr::Colon(e) => e.to_tokens(tokens),
            MacroElementExplicitExpr::ExplicitExpr(_at1, _at2, e) => e.to_tokens(tokens),
            MacroElementExplicitExpr::TT(e) => e.to_tokens(tokens),
        }
    }
}

impl quote::ToTokens for MacroElements {
    fn to_tokens(&self, tokens: &mut TokenStream) {
        for element in &self.elements {
            element.to_tokens(tokens);
        }
    }
}

impl quote::ToTokens for MacroElementsExplicitExpr {
    fn to_tokens(&self, tokens: &mut TokenStream) {
        for element in &self.elements {
            element.to_tokens(tokens);
        }
    }
}

impl quote::ToTokens for MacroInvoke {
    fn to_tokens(&self, tokens: &mut TokenStream) {
        self.path.to_tokens(tokens);
        self.bang.to_tokens(tokens);
        match self.delimiter {
            Delimiter::Paren(d) => {
                d.surround(tokens, |tokens| {
                    self.elements.to_tokens(tokens);
                });
            }
            Delimiter::Bracket(d) => {
                d.surround(tokens, |tokens| {
                    self.elements.to_tokens(tokens);
                });
            }
            Delimiter::Brace(d) => {
                d.surround(tokens, |tokens| {
                    self.elements.to_tokens(tokens);
                });
            }
        }
    }
}

impl quote::ToTokens for MacroInvokeExplicitExpr {
    fn to_tokens(&self, tokens: &mut TokenStream) {
        self.path.to_tokens(tokens);
        self.bang.to_tokens(tokens);
        match self.delimiter {
            Delimiter::Paren(d) => {
                d.surround(tokens, |tokens| {
                    self.elements.to_tokens(tokens);
                });
            }
            Delimiter::Bracket(d) => {
                d.surround(tokens, |tokens| {
                    self.elements.to_tokens(tokens);
                });
            }
            Delimiter::Brace(d) => {
                d.surround(tokens, |tokens| {
                    self.elements.to_tokens(tokens);
                });
            }
        }
    }
}

pub(crate) fn rewrite_items(
    stream: proc_macro::TokenStream,
    erase_ghost: EraseGhost,
    use_spec_traits: bool,
) -> proc_macro::TokenStream {
    let stream = rejoin_tokens(stream);
    let mut items: Items = parse_macro_input!(stream as Items);
    rewrite_items_inner(&mut items.items, erase_ghost, use_spec_traits)
}

fn source_visitor(tokens: TokenStream) -> Visitor {
    let mut source = crate::source_erase::SourceErasure::default();
    source.collect_identifiers(tokens);
    Visitor {
        erase_ghost: EraseGhost::EraseAll,
        use_spec_traits: false,
        inside_ghost: 0,
        inside_pat: 0,
        inside_type: 0,
        inside_external_code: 0,
        inside_const: false,
        inside_arith: InsideArith::None,
        assign_to: false,
        rustdoc: false,
        inside_impl: None,
        inside_trait: None,
        additional_items: Vec::new(),
        source_erasure: Some(source),
    }
}

fn source_result(visitor: Visitor) -> verus_syn::Result<Vec<crate::source_erase::Erasure>> {
    let source = visitor.source_erasure.unwrap();
    match source.error {
        Some(error) => Err(error),
        None => Ok(source.spans),
    }
}

// Used by the ordinary library entry points, not by proc-macro expansion.
#[allow(dead_code)]
pub(crate) fn source_erasure(
    file: &mut verus_syn::File,
) -> verus_syn::Result<Vec<crate::source_erase::Erasure>> {
    let mut visitor = source_visitor(file.to_token_stream());
    visitor.visit_items_prefilter(&mut file.items);
    visitor.visit_file_mut(file);
    source_result(visitor)
}

#[allow(dead_code)]
pub(crate) fn source_erasure_rust(
    file: &syn::File,
) -> verus_syn::Result<Vec<crate::source_erase::Erasure>> {
    let mut visitor = source_visitor(file.to_token_stream());
    let mut rust = crate::source_erase::RustVisitor { visitor: &mut visitor };
    syn::visit::Visit::visit_file(&mut rust, file);
    source_result(visitor)
}

#[allow(dead_code)]
pub(crate) fn source_erasure_expr(
    expr: &mut verus_syn::Expr,
) -> verus_syn::Result<Vec<crate::source_erase::Erasure>> {
    let mut visitor = source_visitor(expr.to_token_stream());
    visitor.visit_expr_mut(expr);
    source_result(visitor)
}

#[allow(dead_code)]
pub(crate) fn source_erasure_rust_expr(
    expr: &syn::Expr,
) -> verus_syn::Result<Vec<crate::source_erase::Erasure>> {
    let mut visitor = source_visitor(expr.to_token_stream());
    let mut rust = crate::source_erase::RustVisitor { visitor: &mut visitor };
    syn::visit::Visit::visit_expr(&mut rust, expr);
    source_result(visitor)
}

pub(crate) fn rewrite_items_inner(
    items: &mut Vec<Item>,
    erase_ghost: EraseGhost,
    use_spec_traits: bool,
) -> proc_macro::TokenStream {
    rewrite_items_tokens(items, erase_ghost, use_spec_traits).into()
}

pub(crate) fn rewrite_items_tokens(
    items: &mut Vec<Item>,
    erase_ghost: EraseGhost,
    use_spec_traits: bool,
) -> TokenStream {
    let mut visitor = Visitor {
        erase_ghost,
        use_spec_traits,
        inside_ghost: 0,
        inside_pat: 0,
        inside_type: 0,
        inside_external_code: 0,
        inside_const: false,
        inside_arith: InsideArith::None,
        assign_to: false,
        rustdoc: env_rustdoc(),
        inside_impl: None,
        inside_trait: None,
        additional_items: Vec::new(),
        source_erasure: None,
    };
    visitor.visit_items_prefilter(items);
    let mut index = 0;
    while index < items.len() {
        let item = &mut items[index];
        visitor.visit_item_mut(item);
        visitor.inside_ghost = 0;
        visitor.inside_const = false;
        visitor.inside_arith = InsideArith::None;
        items.append(&mut visitor.additional_items);
        index += 1;
    }
    visitor.visit_items_post(items);
    let mut new_stream = TokenStream::new();
    for item in items.iter() {
        if visitor.erase_ghost.keep() {
            if let Item::Macro(item_macro) = item {
                if item_macro.ident.is_none() {
                    let (begin, end) = item_macro_call_markers(item_macro);
                    new_stream.extend(begin);
                    item.to_tokens(&mut new_stream);
                    new_stream.extend(end);
                    continue;
                }
            }
        }
        item.to_tokens(&mut new_stream);
    }
    new_stream
}

/// The verus! macro cannot see the expansion of a macro call in item position,
/// so the items produced by the call do not get the verus_macro attribute.
/// Surround the call with begin and end markers so that rust_verify can recognize
/// (and reject) the items between them, rather than silently treating them as external.
/// The begin marker's first token is spanned at the start of the call and its last
/// token at the end of the call, so that the begin marker's span covers the call
/// (rust_verify uses this span to point at the call in error messages).
fn item_macro_call_markers(item_macro: &verus_syn::ItemMacro) -> (TokenStream, TokenStream) {
    let start = match &item_macro.mac.path.leading_colon {
        Some(colon) => colon.spans[0],
        None => match item_macro.mac.path.segments.first() {
            Some(segment) => segment.ident.span(),
            None => item_macro.mac.path.span(),
        },
    };
    let end = match &item_macro.semi_token {
        Some(semi) => semi.span,
        None => match &item_macro.mac.delimiter {
            verus_syn::MacroDelimiter::Paren(p) => p.span.close(),
            verus_syn::MacroDelimiter::Brace(b) => b.span.close(),
            verus_syn::MacroDelimiter::Bracket(b) => b.span.close(),
        },
    };
    let mut begin = quote_spanned! { start =>
        #[#VERUS_INTERNAL(item_macro_call_begin)]
        #[verifier::external]
        const _: () = ()
    };
    begin.extend(quote_spanned! { end => ; });
    let end = quote_spanned! { end =>
        #[#VERUS_INTERNAL(item_macro_call_end)]
        #[verifier::external]
        const _: () = ();
    };
    (begin, end)
}

pub(crate) fn rewrite_impl_items(
    stream: proc_macro::TokenStream,
    erase_ghost: EraseGhost,
    use_spec_traits: bool,
    for_trait: bool,
) -> proc_macro::TokenStream {
    let stream = rejoin_tokens(stream);
    let mut items: ImplItems = parse_macro_input!(stream as ImplItems);
    let mut new_stream = TokenStream::new();
    let mut visitor = Visitor {
        erase_ghost,
        use_spec_traits,
        inside_ghost: 0,
        inside_pat: 0,
        inside_type: 0,
        inside_external_code: 0,
        inside_const: false,
        inside_arith: InsideArith::None,
        assign_to: false,
        rustdoc: env_rustdoc(),
        inside_impl: None,
        inside_trait: None,
        additional_items: Vec::new(),
        source_erasure: None,
    };
    visitor.visit_impl_items_prefilter(&mut items.items, for_trait);
    for mut item in &mut items.items {
        visitor.visit_impl_item_mut(&mut item);
        visitor.inside_ghost = 0;
        visitor.inside_const = false;
        visitor.inside_arith = InsideArith::None;
    }
    visitor.visit_impl_items_post(&mut items.items);
    for item in items.items {
        item.to_tokens(&mut new_stream);
    }
    proc_macro::TokenStream::from(new_stream)
}

pub(crate) fn rewrite_expr(
    erase_ghost: EraseGhost,
    inside_ghost: bool,
    stream: proc_macro::TokenStream,
) -> proc_macro::TokenStream {
    let stream = rejoin_tokens(stream);
    let mut expr: Expr = parse_macro_input!(stream as Expr);
    let mut new_stream = TokenStream::new();
    let mut visitor = Visitor {
        erase_ghost,
        use_spec_traits: true,
        inside_ghost: if inside_ghost { 1 } else { 0 },
        inside_pat: 0,
        inside_type: 0,
        inside_external_code: 0,
        inside_const: false,
        inside_arith: InsideArith::None,
        assign_to: false,
        rustdoc: env_rustdoc(),
        inside_impl: None,
        inside_trait: None,
        additional_items: Vec::new(),
        source_erasure: None,
    };
    visitor.visit_expr_mut(&mut expr);
    expr.to_tokens(&mut new_stream);
    proc_macro::TokenStream::from(new_stream)
}

struct Stmts(Vec<Stmt>);

impl Parse for Stmts {
    fn parse(input: ParseStream) -> verus_syn::Result<Self> {
        Block::parse_within(input).map(|stmts| Stmts(stmts))
    }
}

pub(crate) fn rewrite_proof_decl(
    erase_ghost: EraseGhost,
    stream: proc_macro::TokenStream,
) -> proc_macro::TokenStream {
    let stream = rejoin_tokens(stream);
    let Stmts(stmts) = parse_macro_input!(stream as Stmts);
    let mut new_stream = TokenStream::new();
    let mut visitor = Visitor {
        erase_ghost,
        use_spec_traits: true,
        inside_ghost: 0,
        inside_pat: 0,
        inside_type: 0,
        inside_external_code: 0,
        inside_const: false,
        inside_arith: InsideArith::None,
        assign_to: false,
        rustdoc: env_rustdoc(),
        inside_impl: None,
        inside_trait: None,
        additional_items: Vec::new(),
        source_erasure: None,
    };
    for mut ss in stmts {
        match ss {
            Stmt::Local(Local { tracked: None, ghost: None, .. }) => {
                return quote_spanned!(ss.span() => ::core::compile_error!("Exec local is not allowed in proof_decl")).into();
            }
            Stmt::Local(_) => {
                let (skip, mut new_stmts) = visitor.visit_stmt_extend(&mut ss);
                if !skip {
                    new_stmts.insert(0, ss)
                }
                for mut ss in new_stmts {
                    visitor.visit_stmt_mut(&mut ss);
                    ss.to_tokens(&mut new_stream);
                }
            }
            Stmt::Macro(mac) => {
                // The expansion could introduce exec code or bindings into this scope,
                // but proof_decl erases all of its output during compilation.
                return quote_spanned!(mac.mac.span() => ::core::compile_error!(
                    "Macro statements are not supported in proof_decl!; invoke declaration macros in the surrounding scope or use proof! for proof statements"
                )).into();
            }
            Stmt::Item(_) | Stmt::Expr(_, _) => {
                let span = ss.span();
                let mut proof_expr = Expr::Unary(ExprUnary {
                    attrs: vec![],
                    expr: Box::new(Expr::Block(ExprBlock {
                        attrs: vec![],
                        label: None,
                        block: Block { brace_token: Brace(span), stmts: vec![ss] },
                    })),
                    op: UnOp::Proof(Token![proof](span)),
                });
                visitor.visit_expr_mut(&mut proof_expr);
                proof_expr.to_tokens(&mut new_stream);
            }
        };
    }
    proc_macro::TokenStream::from(new_stream)
}

pub(crate) fn rewrite_expr_node(erase_ghost: EraseGhost, inside_ghost: bool, expr: &mut Expr) {
    let mut visitor = Visitor {
        erase_ghost,
        use_spec_traits: true,
        inside_ghost: if inside_ghost { 1 } else { 0 },
        inside_pat: 0,
        inside_type: 0,
        inside_external_code: 0,
        inside_const: false,
        inside_arith: InsideArith::None,
        assign_to: false,
        rustdoc: env_rustdoc(),
        inside_impl: None,
        inside_trait: None,
        additional_items: Vec::new(),
        source_erasure: None,
    };
    visitor.visit_expr_mut(expr);
}

fn take_sig_with_spec(
    erase_ghost: EraseGhost,
    with: verus_syn::WithSpecOnFn,
    sig: &mut syn::Signature,
    ret_pat: &mut Option<Pat>,
) -> Vec<Stmt> {
    let verus_syn::WithSpecOnFn { mut inputs, outputs, .. } = with;
    let mut spec_stmts = vec![];
    if inputs.len() > 0 {
        for arg in inputs.iter_mut() {
            spec_stmts.extend(rewrite_args_unwrap_ghost_tracked(&erase_ghost, arg, None));
            sig.inputs.push(syn::parse_quote_spanned! { arg.span() => #arg })
        }
    }
    // ret.0 is executable returns.
    // ret.1 is the tuple of tracked/ghost returns.
    if let Some((token, extra_ret)) = outputs {
        if extra_ret.len() > 0 {
            let span = extra_ret.span();
            let extra_ret_typs: Vec<_> = extra_ret.iter().map(|pt| pt.ty.clone()).collect();
            let mut elems = Punctuated::new();
            if let Some(pat) = ret_pat {
                elems.push(pat.clone());
            } else {
                elems.push(Pat::Wild(verus_syn::PatWild {
                    attrs: vec![],
                    underscore_token: Token![_](span),
                }));
            }
            let mut extra_elems: Punctuated<Pat, Token![,]> = Punctuated::new();
            for pt in extra_ret {
                extra_elems.push(pt.pat.as_ref().clone());
            }
            // A single extra output stays unwrapped, since `(T)` is `T` and a
            // one-element pattern tuple would be printed as `(p,)` instead.
            if extra_elems.len() == 1 {
                elems.push(extra_elems.pop().unwrap().into_value());
            } else {
                elems.push(Pat::Tuple(verus_syn::PatTuple {
                    attrs: vec![],
                    paren_token: Paren::default(),
                    elems: extra_elems,
                }));
            }
            *ret_pat = Some(Pat::Tuple(verus_syn::PatTuple {
                attrs: vec![],
                paren_token: Paren::default(),
                elems,
            }));
            match &mut sig.output {
                syn::ReturnType::Default => {
                    let ty = syn::Type::Verbatim(quote_spanned!(
                        sig.output.span() => ((), (#(#extra_ret_typs),*))
                    ));
                    sig.output = syn::ReturnType::Type(syn::Token![->](token.span()), Box::new(ty));
                }
                syn::ReturnType::Type(_, ty) => {
                    **ty = syn::Type::Verbatim(quote_spanned!(
                        ty.span() => (#ty, (#(#extra_ret_typs),*))
                    ));
                }
            }
        }
    };
    spec_stmts
}

#[cfg(verus_keep_ghost)]
fn def_site() -> Span {
    Span::from(proc_macro::Span::def_site())
}

// `def_site` is unstable, so it's only enabled with verus_keep_ghost.
// Without it nothing is verified, and hiding the name from user locals is enough.
#[cfg(not(verus_keep_ghost))]
fn def_site() -> Span {
    Span::mixed_site()
}

// Named-return contracts call the function to infer the return type, so each
// parameter needs a name. The def-site span hides the name from user code.
fn param_ident(index: usize, span: Span) -> Ident {
    Ident::new(&format!("{VERUS_PARAM}{index}"), def_site().located_at(span))
}

fn has_unnamed_verus_param(inputs: &Punctuated<FnArg, Token![,]>) -> bool {
    inputs.iter().any(|arg| {
        matches!(&arg.kind, FnArgKind::Typed(typed)
            if !matches!(&*typed.pat, Pat::Ident(PatIdent { by_ref: None, .. })))
    })
}

fn has_unnamed_param(inputs: &syn::punctuated::Punctuated<syn::FnArg, Comma>) -> bool {
    inputs.iter().any(|arg| {
        matches!(arg, syn::FnArg::Typed(typed)
            if !matches!(&*typed.pat, syn::Pat::Ident(syn::PatIdent { by_ref: None, .. })))
    })
}

// Names each complex parameter pattern `p` (anything but `x` or `x @ q`) `__verus_param_N @ p`
fn name_verus_params(inputs: &mut Punctuated<FnArg, Token![,]>) {
    for (index, arg) in inputs.iter_mut().enumerate() {
        if let FnArgKind::Typed(typed) = &mut arg.kind {
            if !matches!(&*typed.pat, Pat::Ident(PatIdent { by_ref: None, .. })) {
                let pat = &typed.pat;
                let ident = param_ident(index, pat.span());
                *typed.pat = parse_quote_spanned!(pat.span() => #ident @ #pat);
            }
        }
    }
}

fn name_params(inputs: &mut syn::punctuated::Punctuated<syn::FnArg, Comma>) {
    for (index, arg) in inputs.iter_mut().enumerate() {
        if let syn::FnArg::Typed(typed) = arg {
            if !matches!(&*typed.pat, syn::Pat::Ident(syn::PatIdent { by_ref: None, .. })) {
                let pat = &typed.pat;
                let ident = param_ident(index, pat.span());
                *typed.pat = syn::parse_quote_spanned!(pat.span() => #ident @ #pat);
            }
        }
    }
}

pub(crate) fn verus_inputs_to_tokens(
    inputs: &Punctuated<FnArg, Token![,]>,
) -> (Option<TokenStream>, TokenStream) {
    let mut arg_tokens = TokenStream::new();
    let mut args: Punctuated<verus_syn::Expr, Comma> = Punctuated::new();
    let mut self_token = None;
    for input in inputs.iter() {
        match (&input.tracked, &input.kind) {
            (_, FnArgKind::Receiver(receiver)) => {
                self_token = Some(receiver.self_token.clone().to_token_stream());
            }
            (_, FnArgKind::Typed(pat_type)) => match &*pat_type.pat {
                Pat::Ident(pat_ident) => {
                    args.push(Expr::Verbatim(pat_ident.ident.to_token_stream()));
                }
                _ => {
                    args.push(Expr::Verbatim(quote_spanned!(input.span() =>
                            ::core::compile_error!("verus! macro error: input of the function is not an Ident"))));
                }
            },
        }
    }
    args.to_tokens(&mut arg_tokens);
    (self_token, arg_tokens)
}

pub(crate) fn inputs_to_tokens(
    inputs: &syn::punctuated::Punctuated<syn::FnArg, syn::Token![,]>,
) -> (Option<TokenStream>, TokenStream) {
    let mut ret = TokenStream::new();
    let mut args: Punctuated<verus_syn::Expr, Comma> = Punctuated::new();
    let mut self_token = None;
    for input in inputs.iter() {
        match input {
            syn::FnArg::Receiver(receiver) => {
                self_token = Some(receiver.self_token.clone().to_token_stream());
            }
            syn::FnArg::Typed(pat_type) => match &*pat_type.pat {
                syn::Pat::Ident(pat_ident) => {
                    args.push(Expr::Verbatim(pat_ident.ident.to_token_stream()));
                }
                _ => {
                    args.push(Expr::Verbatim(quote_spanned!(input.span() =>
                            ::core::compile_error!("verus! macro error: input of the function is not an Ident"))));
                }
            },
        }
    }
    args.to_tokens(&mut ret);
    (self_token, ret)
}

pub(crate) fn verus_generic_to_tokens(generic: &Generics) -> Option<TokenStream> {
    if generic.lt_token.is_none() {
        return None;
    }
    let mut ret = TokenStream::new();
    generic.lt_token.to_tokens(&mut ret);
    let mut params: Punctuated<GenericArgument, Comma> = Punctuated::new();
    for gen_arg in generic.params.iter() {
        match gen_arg {
            verus_syn::GenericParam::Lifetime(_) => {}
            verus_syn::GenericParam::Type(type_param) => {
                params.push(GenericArgument::Type(Type::Verbatim(
                    type_param.ident.to_token_stream(),
                )));
            }
            verus_syn::GenericParam::Const(const_param) => {
                params.push(GenericArgument::Const(Expr::Verbatim(
                    const_param.ident.to_token_stream(),
                )));
            }
        }
    }
    params.to_tokens(&mut ret);
    generic.gt_token.to_tokens(&mut ret);
    Some(ret)
}

pub(crate) fn generic_to_tokens(generic: &syn::Generics) -> Option<TokenStream> {
    if generic.lt_token.is_none() {
        return None;
    }
    let mut ret = TokenStream::new();
    generic.lt_token.to_tokens(&mut ret);
    let mut params: Punctuated<Ident, Comma> = Punctuated::new();
    for gen_args in generic.params.iter() {
        match gen_args {
            syn::GenericParam::Lifetime(_) => {}
            syn::GenericParam::Type(type_param) => {
                params.push(type_param.ident.clone());
            }
            syn::GenericParam::Const(const_param) => {
                params.push(const_param.ident.clone());
            }
        }
    }
    params.to_tokens(&mut ret);
    generic.gt_token.to_tokens(&mut ret);
    Some(ret)
}

pub(crate) fn sig_specs_attr(
    erase_ghost: EraseGhost,
    spec_attr: SignatureSpecAttr,
    sig: &mut syn::Signature,
    is_impl_fn: bool,
    is_closure: bool,
) -> Vec<Stmt> {
    let SignatureSpecAttr { ret_pat, mut spec } = spec_attr;
    let mut spec_stmts = vec![];
    let mut ret_pat = ret_pat.map(|v| v.0);
    if let Some(with) = spec.with {
        spec_stmts.extend(take_sig_with_spec(erase_ghost, with, sig, &mut ret_pat));
    }
    spec.with = None;
    let (ret_pat, ret_ty) = match (ret_pat, &sig.output) {
        (Some(pat), syn::ReturnType::Type(_, ty)) => (Some(pat), Some(ty)),
        _ => (None, None),
    };
    let mut visitor = Visitor {
        erase_ghost,
        use_spec_traits: true,
        inside_ghost: 1,
        inside_pat: 0,
        inside_type: 0,
        inside_external_code: 0,
        inside_const: false,
        inside_arith: InsideArith::None,
        assign_to: false,
        rustdoc: env_rustdoc(),
        inside_impl: None,
        inside_trait: None,
        additional_items: Vec::new(),
        source_erasure: None,
    };

    if let Some(pat) = &ret_pat {
        if let Some(err_stmt) = check_return_idents(pat, &sig.inputs) {
            spec_stmts.push(err_stmt);
        }
    }

    if erase_ghost.keep() && !is_closure {
        if !env_rustdoc() {
            name_params(&mut sig.inputs);
        } else if ret_pat.is_some() && has_unnamed_param(&sig.inputs) {
            // Without names, the named-return contract can't call the function
            return spec_stmts;
        }
    }

    let sig_span = sig.span().clone();
    spec_stmts.extend(visitor.take_sig_specs(
        &mut spec,
        ret_pat.as_ref(),
        ret_ty.as_ref(),
        sig_span,
        is_impl_fn,
        is_closure,
        &sig.ident,
        None,
        generic_to_tokens(&sig.generics),
        inputs_to_tokens(&sig.inputs),
        sig.asyncness.is_some(),
        None,
    ));
    spec_stmts
}

pub(crate) fn while_loop_spec_attr(
    erase_ghost: EraseGhost,
    spec_attr: verus_syn::LoopSpec,
) -> Vec<Stmt> {
    let mut visitor = Visitor {
        erase_ghost,
        use_spec_traits: true,
        inside_ghost: 1,
        inside_pat: 0,
        inside_type: 0,
        inside_external_code: 0,
        inside_const: false,
        inside_arith: InsideArith::None,
        assign_to: false,
        rustdoc: env_rustdoc(),
        inside_impl: None,
        inside_trait: None,
        additional_items: Vec::new(),
        source_erasure: None,
    };
    let mut spec_attr = spec_attr;
    visitor.visit_loop_spec(&mut spec_attr);
    let verus_syn::LoopSpec { invariants, invariant_except_breaks, ensures, decreases, .. } =
        spec_attr;
    let mut stmt = vec![];
    visitor.add_loop_specs(
        &mut stmt,
        invariant_except_breaks,
        invariants,
        None,
        ensures,
        decreases,
    );
    stmt
}

pub(crate) fn for_loop_spec_attr(
    erase_ghost: EraseGhost,
    spec_attr: verus_syn::LoopSpec,
    forloop: syn::ExprForLoop,
) -> verus_syn::Expr {
    let mut visitor = Visitor {
        erase_ghost,
        use_spec_traits: true,
        inside_ghost: 1,
        inside_pat: 0,
        inside_type: 0,
        inside_external_code: 0,
        inside_const: false,
        inside_arith: InsideArith::None,
        assign_to: false,
        rustdoc: env_rustdoc(),
        inside_impl: None,
        inside_trait: None,
        additional_items: Vec::new(),
        source_erasure: None,
    };
    let mut spec_attr = spec_attr;
    visitor.visit_loop_spec(&mut spec_attr);
    let verus_syn::LoopSpec {
        iter_name,
        invariants: invariant,
        invariant_except_breaks: invariant_except_break,
        ensures,
        decreases,
        ..
    } = spec_attr;
    let syn::ExprForLoop { attrs, label, for_token, pat, in_token, expr, body, .. } = forloop;
    let verus_forloop = ExprForLoop {
        attrs: attrs.into_iter().map(|a| parse_quote_spanned! {a.span() => #a}).collect(),
        label: label.map(|l| verus_syn::Label {
            name: verus_syn::Lifetime::new(l.name.ident.to_string().as_str(), l.name.span()),
            colon_token: Token![:](l.colon_token.span),
        }),
        for_token: Token![for](for_token.span),
        pat: Box::new(Pat::Verbatim(quote_spanned! {pat.span() => #pat})),
        in_token: Token![in](in_token.span),
        expr_name: iter_name.map(|(name, token)| Box::new((name, Token![:](token.span())))),
        expr: Box::new(Expr::Verbatim(quote_spanned! {expr.span() => #expr})),
        invariant_except_break,
        invariant,
        ensures,
        decreases,
        body: Block {
            brace_token: Brace(body.brace_token.span),
            stmts: vec![Stmt::Expr(Expr::Verbatim(quote_spanned! {body.span() => #body}), None)],
        },
    };
    visitor.desugar_for_loop(verus_forloop)
}

// Unfortunately, the macro_rules tt tokenizer breaks tokens like &&& and ==> into smaller tokens.
// Try to put the original tokens back together here.
pub(crate) fn rejoin_tokens(stream: proc_macro::TokenStream) -> proc_macro::TokenStream {
    verus_syn::rejoin_tokens(stream.into()).into()
}

pub(crate) fn proof_block(
    erase_ghost: EraseGhost,
    stream: proc_macro::TokenStream,
) -> proc_macro::TokenStream {
    let stream = rejoin_tokens(stream);
    let mut invoke: Block = parse_macro_input!(stream as Block);
    let mut new_stream = TokenStream::new();
    let mut visitor = Visitor {
        erase_ghost,
        use_spec_traits: true,
        inside_ghost: 1,
        inside_pat: 0,
        inside_type: 0,
        inside_external_code: 0,
        inside_const: false,
        inside_arith: InsideArith::None,
        assign_to: false,
        rustdoc: env_rustdoc(),
        inside_impl: None,
        inside_trait: None,
        additional_items: Vec::new(),
        source_erasure: None,
    };
    visitor.visit_block_mut(&mut invoke);
    invoke.to_tokens(&mut new_stream);
    proc_macro::TokenStream::from(new_stream)
}

pub(crate) fn proof_macro_exprs(
    erase_ghost: EraseGhost,
    inside_ghost: bool,
    stream: proc_macro::TokenStream,
) -> proc_macro::TokenStream {
    let stream = rejoin_tokens(stream);
    let mut invoke: MacroInvoke = parse_macro_input!(stream as MacroInvoke);
    let mut new_stream = TokenStream::new();
    let mut visitor = Visitor {
        erase_ghost,
        use_spec_traits: true,
        inside_ghost: if inside_ghost { 1 } else { 0 },
        inside_pat: 0,
        inside_type: 0,
        inside_external_code: 0,
        inside_const: false,
        inside_arith: InsideArith::None,
        assign_to: false,
        rustdoc: env_rustdoc(),
        inside_impl: None,
        inside_trait: None,
        additional_items: Vec::new(),
        source_erasure: None,
    };
    for element in &mut invoke.elements.elements {
        match element {
            MacroElement::Expr(expr) => visitor.visit_expr_mut(expr),
            _ => {}
        }
    }
    invoke.to_tokens(&mut new_stream);
    proc_macro::TokenStream::from(new_stream)
}

pub(crate) fn inv_au_macro_exprs(
    erase_ghost: EraseGhost,
    treat_elements_as_ghost: bool,
    ghost_override_index: usize,
    stream: proc_macro::TokenStream,
) -> proc_macro::TokenStream {
    let stream = rejoin_tokens(stream);
    let mut invoke: MacroInvoke = parse_macro_input!(stream as MacroInvoke);
    let mut new_stream = TokenStream::new();
    let mut visitor = Visitor {
        erase_ghost,
        use_spec_traits: true,
        inside_ghost: 0,
        inside_pat: 0,
        inside_type: 0,
        inside_external_code: 0,
        inside_const: false,
        inside_arith: InsideArith::None,
        assign_to: false,
        rustdoc: env_rustdoc(),
        inside_impl: None,
        inside_trait: None,
        additional_items: Vec::new(),
        source_erasure: None,
    };

    invoke
        .elements
        .elements
        .iter_mut()
        .filter_map(|elem| match elem {
            MacroElement::Expr(expr) => Some(expr),
            _ => None,
        })
        .enumerate()
        .for_each(|(idx, expr)| {
            // Always treat the element at `ghost_override_index` as ghost
            // even if `treat_elements_as_ghost` is false.
            let ghost = treat_elements_as_ghost || idx == ghost_override_index;
            visitor.inside_ghost = u32::from(ghost);
            visitor.visit_expr_mut(expr);
        });

    invoke.to_tokens(&mut new_stream);
    proc_macro::TokenStream::from(new_stream)
}

pub(crate) fn proof_macro_explicit_exprs(
    erase_ghost: EraseGhost,
    inside_ghost: bool,
    stream: proc_macro::TokenStream,
) -> proc_macro::TokenStream {
    let stream = rejoin_tokens(stream);
    let mut invoke: MacroInvokeExplicitExpr = parse_macro_input!(stream as MacroInvokeExplicitExpr);
    let mut new_stream = TokenStream::new();
    let mut visitor = Visitor {
        erase_ghost,
        use_spec_traits: true,
        inside_ghost: if inside_ghost { 1 } else { 0 },
        inside_pat: 0,
        inside_type: 0,
        inside_external_code: 0,
        inside_const: false,
        inside_arith: InsideArith::None,
        assign_to: false,
        rustdoc: env_rustdoc(),
        inside_impl: None,
        inside_trait: None,
        additional_items: Vec::new(),
        source_erasure: None,
    };
    for element in &mut invoke.elements.elements {
        match element {
            MacroElementExplicitExpr::ExplicitExpr(_at1, _at2, expr) => {
                visitor.visit_expr_mut(expr)
            }
            _ => {}
        }
    }
    invoke.to_tokens(&mut new_stream);
    proc_macro::TokenStream::from(new_stream)
}

macro_rules! declare_has_external_code {
    ($name:ident, $s:ident) => {
        pub(crate) fn $name(attrs: &Vec<$s::Attribute>) -> bool {
            attrs.iter().any(|attr| {
                // verifier::external
                attr.path().segments.len() == 2
                    && attr.path().segments[0].ident == "verifier"
                    && (attr.path().segments[1].ident == "external"
                        || attr.path().segments[1].ident == "external_body")
                // verifier(external) or verus_verify(external)
                || attr.path().segments.len() == 1
                    && matches!(attr.path().segments[0].ident.to_string().as_str(), "verifier" | "verus_verify")
                    && match &attr.meta {
                        $s::Meta::List(list) => {
                            matches!(list.tokens.to_string().as_str(), "external" | "external_body")
                        }
                        _ => false,
                    }
            })
        }
    };
}
declare_has_external_code!(has_external_code, verus_syn);
declare_has_external_code!(has_external_code_syn, syn);

macro_rules! declare_has_ghost_mode {
    ($name:ident, $s:ident) => {
        pub(crate) fn $name(attrs: &[$s::Attribute]) -> bool {
            attrs.iter().any(|attr| {
                let segments = &attr.path().segments;
                let ghost_mode = |name: &str| {
                    matches!(
                        name,
                        "spec" | "spec_checked" | "proof" | "proof_axiom" | "proof_block"
                    )
                };
                if segments.len() == 2 && segments[0].ident == "verifier" {
                    ghost_mode(&segments[1].ident.to_string())
                } else if (segments.len() == 1 && segments[0].ident == "verifier")
                    || (segments.len() == 2
                        && segments[0].ident == "verus"
                        && segments[1].ident == "internal")
                {
                    match &attr.meta {
                        $s::Meta::List(list) => $s::parse2::<$s::Meta>(list.tokens.clone())
                            .ok()
                            .and_then(|meta| meta.path().get_ident().cloned())
                            .is_some_and(|name| ghost_mode(&name.to_string())),
                        _ => false,
                    }
                } else {
                    false
                }
            })
        }
    };
}
declare_has_ghost_mode!(has_ghost_mode, verus_syn);
declare_has_ghost_mode!(has_ghost_mode_syn, syn);

pub(crate) fn is_encoded_const(attrs: &Vec<Attribute>) -> bool {
    attrs.iter().any(|attr| match &attr.meta {
        Meta::List(MetaList { path, delimiter: _, tokens }) => {
            path.segments.len() == 2
                && path.segments[0].ident == "verus"
                && path.segments[1].ident == "internal"
                && tokens.to_string() == "encoded_const"
        }
        _ => false,
    })
}

pub(crate) fn is_external(attrs: &Vec<Attribute>) -> bool {
    attrs.iter().any(|attr| {
        // verifier::external
        attr.path().segments.len() == 2
            && attr.path().segments[0].ident == "verifier"
            && attr.path().segments[1].ident == "external"
        // verifier(external)
        || attr.path().segments.len() == 1
            && attr.path().segments[0].ident == "verifier"
            && match &attr.meta {
                verus_syn::Meta::List(list) => {
                    matches!(list.tokens.to_string().as_str(), "external")
                }
                _ => false,
           }
    })
}

/// Constructs #[name(tokens)]
macro_rules! declare_mk_rust_attr {
    ($name:ident, $s:ident) => {
        pub(crate) fn $name(span: Span, name: &str, tokens: TokenStream) -> $s::Attribute {
            let mut path_segments = $s::punctuated::Punctuated::new();
            path_segments.push($s::PathSegment {
                ident: $s::Ident::new(name, span),
                arguments: $s::PathArguments::None,
            });
            let path = $s::Path { leading_colon: None, segments: path_segments };
            let meta = if tokens.is_empty() {
                $s::Meta::Path(path)
            } else {
                $s::Meta::List($s::MetaList {
                    path,
                    delimiter: $s::MacroDelimiter::Paren($s::token::Paren {
                        span: into_spans(span),
                    }),
                    tokens: quote! { #tokens },
                })
            };
            $s::Attribute {
                pound_token: $s::token::Pound { spans: [span] },
                style: $s::AttrStyle::Outer,
                bracket_token: $s::token::Bracket { span: into_spans(span) },
                meta,
            }
        }
    };
}
declare_mk_rust_attr!(mk_rust_attr, verus_syn);
declare_mk_rust_attr!(mk_rust_attr_syn, syn);

/// Constructs #[verus::internal(tokens)] and #[verifier::tokens]
macro_rules! declare_mk_verus_attr {
    ($name:ident, $name2:ident, $s:ident) => {
        /// Constructs `#[verus::internal(tokens)]`, with the path marked as generated by this
        /// macro (see `internal_attrs`).
        ///
        /// rust_verify accepts this attribute because the macro generated its path, so it
        /// trusts `tokens` as well. Never forward user tokens (e.g. a `Meta` or raw
        /// `TokenStream`) into `tokens`: parse them into a fixed shape (an `Ident`, a path
        /// checked against a list of allowed names, ...) and emit only what was parsed, so
        /// the macro, not the user, determines the structure of the attribute.
        pub(crate) fn $name(span: Span, tokens: TokenStream) -> $s::Attribute {
            let path_span = crate::internal_attrs::expansion_span(span);
            let mut path_segments = $s::punctuated::Punctuated::new();
            path_segments.push($s::PathSegment {
                ident: $s::Ident::new("verus", path_span),
                arguments: $s::PathArguments::None,
            });
            path_segments.push($s::PathSegment {
                ident: $s::Ident::new("internal", path_span),
                arguments: $s::PathArguments::None,
            });
            let path = $s::Path { leading_colon: None, segments: path_segments };
            let meta = if tokens.is_empty() {
                $s::Meta::Path(path)
            } else {
                $s::Meta::List($s::MetaList {
                    path,
                    delimiter: $s::MacroDelimiter::Paren($s::token::Paren {
                        span: into_spans(span),
                    }),
                    tokens: quote! { #tokens },
                })
            };
            $s::Attribute {
                pound_token: $s::token::Pound { spans: [span] },
                style: $s::AttrStyle::Outer,
                bracket_token: $s::token::Bracket { span: into_spans(span) },
                meta,
            }
        }

        #[allow(dead_code)]
        pub(crate) fn $name2(span: Span, tokens: TokenStream) -> $s::Attribute {
            let mut path_segments = $s::punctuated::Punctuated::new();
            path_segments.push($s::PathSegment {
                ident: $s::Ident::new("verifier", span),
                arguments: $s::PathArguments::None,
            });
            path_segments.push($s::parse_quote_spanned!(span => #tokens));
            let path = $s::Path { leading_colon: None, segments: path_segments };
            let meta = $s::Meta::Path(path);
            $s::Attribute {
                pound_token: $s::token::Pound { spans: [span] },
                style: $s::AttrStyle::Outer,
                bracket_token: $s::token::Bracket { span: into_spans(span) },
                meta,
            }
        }
    };
}
declare_mk_verus_attr!(mk_verus_attr, mk_verifier_attr, verus_syn);
declare_mk_verus_attr!(mk_verus_attr_syn, mk_verifier_attr_syn, syn);

fn is_ptr_type(typ: &Type) -> bool {
    match typ {
        Type::Ptr(_) => true,
        Type::Paren(t) => is_ptr_type(&t.elem),
        _ => false,
    }
}

fn is_probably_nat_or_int_type(typ: &Type) -> bool {
    match typ {
        Type::Path(TypePath { qself: None, path }) => match path.get_ident() {
            None => false,
            Some(ident) => {
                let t = ident.to_string();
                t == "int" || t == "nat"
            }
        },
        _ => false,
    }
}

fn is_probably_real_type(typ: &Type) -> bool {
    match typ {
        Type::Path(TypePath { qself: None, path }) => match path.get_ident() {
            None => false,
            Some(ident) => ident == "real",
        },
        _ => false,
    }
}

fn is_probably_float_type(typ: &Type) -> bool {
    match typ {
        Type::Path(TypePath { qself: None, path }) => match path.get_ident() {
            None => false,
            Some(ident) => matches!(ident.to_string().as_str(), "f16" | "f32" | "f64" | "f128"),
        },
        _ => false,
    }
}

pub(crate) struct Builtin(pub Span);

impl ToTokens for Builtin {
    fn to_tokens(&self, tokens: &mut TokenStream) {
        let toks = match vstd_kind() {
            VstdKind::IsVstd => quote_spanned! { self.0 => crate::prelude },
            VstdKind::NoVstd => quote_spanned! { self.0 => ::verus_builtin },
            VstdKind::Imported => quote_spanned! { self.0 => ::vstd::prelude },
            VstdKind::IsCore => quote_spanned! { self.0 => crate::verus_builtin },
            VstdKind::ImportedViaCore => quote_spanned! { self.0 => ::core::verus_builtin },
        };
        tokens.extend(toks);
    }
}

pub(crate) struct BuiltinMacros(pub Span);

impl ToTokens for BuiltinMacros {
    fn to_tokens(&self, tokens: &mut TokenStream) {
        let toks = match vstd_kind() {
            VstdKind::IsVstd => quote_spanned! { self.0 => crate::prelude },
            VstdKind::NoVstd => quote_spanned! { self.0 => ::verus_builtin_macros },
            VstdKind::Imported => quote_spanned! { self.0 => ::vstd::prelude },
            VstdKind::IsCore => quote_spanned! { self.0 => ::verus_builtin_macros },
            VstdKind::ImportedViaCore => quote_spanned! { self.0 => ::core::verus_builtin_macros },
        };
        tokens.extend(toks);
    }
}

pub(crate) struct Vstd(pub Span);

impl ToTokens for Vstd {
    fn to_tokens(&self, tokens: &mut TokenStream) {
        // If this is called for NoVstd, it is of course an error, but we just emit the
        // vstd identifier and let Rust complain about it later.
        let toks = match vstd_kind() {
            VstdKind::IsVstd => quote_spanned! { self.0 => crate },
            VstdKind::NoVstd => quote_spanned! { self.0 => ::vstd },
            VstdKind::Imported => quote_spanned! { self.0 => ::vstd },
            VstdKind::IsCore => quote_spanned! { self.0 => crate::vstd },
            VstdKind::ImportedViaCore => quote_spanned! { self.0 => ::core::vstd },
        };
        tokens.extend(toks);
    }
}

fn get_ex_ident_mangle_path(qself: &Option<verus_syn::QSelf>, path: &Path) -> Ident {
    static UID: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    let uid = UID.fetch_add(1, std::sync::atomic::Ordering::Relaxed);

    let mut s = format!("_verus_external_fn_specification_{:}_", uid);

    let expr_path = verus_syn::ExprPath { attrs: vec![], qself: qself.clone(), path: path.clone() };
    let mut tokens = TokenStream::new();
    expr_path.to_tokens(&mut tokens);
    let toks = tokens.to_string();

    for c in toks.chars() {
        if c.is_ascii_alphanumeric() {
            s += &c.to_string();
        } else if c == '_' {
            s += "__";
        } else {
            s += &format!("_{:}_", c as u32);
        }
    }

    return Ident::new(&s, path.span());
}

fn verus_collect_idents_in_pat(pat: &Pat, idents: &mut Vec<Ident>) {
    let mut collector = VerusPatIdentCollector { idents };
    VerusVisit::visit_pat(&mut collector, pat);
}

struct VerusPatIdentCollector<'a> {
    idents: &'a mut Vec<Ident>,
}

impl<'ast, 'a> verus_syn::visit::Visit<'ast> for VerusPatIdentCollector<'a> {
    fn visit_pat_ident(&mut self, pat_ident: &'ast PatIdent) {
        self.idents.push(pat_ident.ident.clone());
        verus_syn::visit::visit_pat_ident(self, pat_ident);
    }
}

fn syn_collect_idents_in_pat(pat: &syn::Pat, idents: &mut Vec<Ident>) {
    let mut collector = SynPatIdentCollector { idents };
    SynVisit::visit_pat(&mut collector, pat);
}

struct SynPatIdentCollector<'a> {
    idents: &'a mut Vec<Ident>,
}

impl<'ast, 'a> syn::visit::Visit<'ast> for SynPatIdentCollector<'a> {
    fn visit_pat_ident(&mut self, pat_ident: &'ast syn::PatIdent) {
        self.idents.push(pat_ident.ident.clone());
        syn::visit::visit_pat_ident(self, pat_ident);
    }
}

/// In VIR there's the same check, but Rustc will complain first, and throw out
/// some errors about "constrain_type", which ar confusing and the users should not see.
/// Instead we give an early error with nice error msg here.
fn check_return_idents(
    ret_pat: &Pat,
    input_args: &syn::punctuated::Punctuated<syn::FnArg, Comma>,
) -> Option<Stmt> {
    let mut param_idents = Vec::new();
    for arg in input_args {
        if let syn::FnArg::Typed(pt) = &arg {
            syn_collect_idents_in_pat(&pt.pat, &mut param_idents);
        }
    }

    let mut ret_idents = Vec::new();
    verus_collect_idents_in_pat(ret_pat, &mut ret_idents);

    for param_ident in &param_idents {
        for ret_ident in &ret_idents {
            if param_ident == ret_ident {
                return Some(stmt_with_semi!(
                    ret_ident.span() =>
                    ::core::compile_error!("return value name collides with a parameter name")
                ));
            }
        }
    }

    None
}

/// In VIR there's the same check, but Rustc will complain first, and throw out
/// some errors about "constrain_type", which are confusing and the users should not see.
/// Instead we give an early error with nice error msg here.
fn check_verus_return_idents(
    ret_pat: &Pat,
    input_args: &Punctuated<FnArg, verus_syn::token::Comma>,
) -> Option<Stmt> {
    let mut param_idents = Vec::new();
    for input in input_args {
        if let FnArgKind::Typed(pt) = &input.kind {
            verus_collect_idents_in_pat(&pt.pat, &mut param_idents);
        }
    }

    let mut ret_idents = Vec::new();
    verus_collect_idents_in_pat(ret_pat, &mut ret_idents);

    for param_ident in &param_idents {
        for ret_ident in &ret_idents {
            if param_ident == ret_ident {
                return Some(stmt_with_semi!(
                    ret_ident.span() =>
                    ::core::compile_error!("return value name collides with a parameter name")
                ));
            }
        }
    }

    None
}
