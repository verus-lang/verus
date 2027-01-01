/// Macros defined in this module enables developers to annotate Rust code in
/// standard Rust code, eliminating the need to wrap exec code inside `verus!
/// {}`.
///
/// Usage:
/// - Items (struct, const) used for verification need to be annotated
///   with `#[verus_verify].
/// - Functions used for verification need to be annotated with `#[verus_spec ...]`
///   or `#[verus_spec pattern => ...]`
///   where ... is a block of requires, ensures, decreases, etc. in the verus! syntax
/// - To apply `ensures`, `invariant`, `decreases` in `exec`,
///   developers should call the corresponding macros at the beginning of the loop
/// - To use proof block, add proof!{...} inside function body.
/// - To Add tracked/ghost in signature, use #[verus_spec(with ...)] in function definition.
///   To pass and get tracked/ghost from function call, use #[verus_spec(with ...)] in
///   call expr or local statement. Unverified code does not need to change arguments or outputs.
///
/// Rationale:
/// - This approach avoids introducing new syntax into existing Rust executable
///   code, allowing verification and non-verification developers to collaborate
///   without affecting each other.
///   Thus, this module uses syn instead of verus_syn in most cases.
///   For developers who do not understand verification, they can easily ignore
///   verus code via feature/cfg selection and use standard rust tools like
///   `rustfmt` and `rust-analyzer`.
/// - Unverified code does not need additional annotation to interact with verified.
///
/// Limitations:
/// - #[verus_verify] does not support all `verus` syntax, particularly
///   those constructs not accepted by `rustc`.
/// - For defining complex `verus` specifications or proof functions, developers
///   should still use `verus! {}`.
/// - Use of tracked variable is possible but in a different style.
///
/// Example:
/// - Refer to `examples/syntax_attr.rs`.
use crate::internal_attrs::VERUS_INTERNAL;
use proc_macro2::TokenStream;
use quote::{ToTokens, quote, quote_spanned};
use syn::parse::Parser;
use syn::visit_mut::VisitMut;
use syn::{Expr, Item, ItemConst, parse2, spanned::Spanned};

use crate::{
    EraseGhost,
    attr_block_trait::{AnyAttrBlock, AnyFnOrLoop},
    syntax::{self, has_external_code_syn, mk_verifier_attr_syn, mk_verus_attr_syn},
    syntax_trait,
};

// rust_verify relies on this name (see VERUS_VERIFIED_PREFIX in rust_verify/src/rust_to_vir_expr.rs)
pub const VERIFIED: &str = "_VERUS_VERIFIED";

pub const DUAL_SPEC_PREFIX: &str = "__VERUS_SPEC";

const VERUS_SPEC: &str = "verus_spec";

enum VerusIOTarget {
    Local(syn::Local),
    Expr(syn::Expr),
}

impl quote::ToTokens for VerusIOTarget {
    fn to_tokens(&self, tokens: &mut proc_macro2::TokenStream) {
        match self {
            VerusIOTarget::Local(local) => local.to_tokens(tokens),
            VerusIOTarget::Expr(expr) => expr.to_tokens(tokens),
        }
    }
}

enum VerusSpecTarget {
    IOTarget(VerusIOTarget),
    FnOrLoop(AnyFnOrLoop),
    ItemConst(ItemConst),
    ItemStatic(syn::ItemStatic),
}

impl syn::parse::Parse for VerusSpecTarget {
    fn parse(input: syn::parse::ParseStream) -> syn::parse::Result<VerusSpecTarget> {
        use syn::parse::discouraged::Speculative;
        let fork = input.fork();
        if let Ok(fn_or_loop) = fork.parse() {
            input.advance_to(&fork);
            return Ok(VerusSpecTarget::FnOrLoop(fn_or_loop));
        }
        let fork = input.fork();
        if let Ok(stmt) = fork.parse() {
            if let syn::Stmt::Local(local) = stmt {
                input.advance_to(&fork);
                return Ok(VerusSpecTarget::IOTarget(VerusIOTarget::Local(local)));
            }
        }
        let fork = input.fork();
        if let Ok(item_const) = fork.parse::<ItemConst>() {
            input.advance_to(&fork);
            return Ok(VerusSpecTarget::ItemConst(item_const));
        }
        let fork = input.fork();
        if let Ok(item_static) = fork.parse::<syn::ItemStatic>() {
            input.advance_to(&fork);
            return Ok(VerusSpecTarget::ItemStatic(item_static));
        }

        let expr: Expr = input.parse()?;
        return Ok(VerusSpecTarget::IOTarget(VerusIOTarget::Expr(expr)));
    }
}

pub(crate) fn rewrite_verus_attribute(
    erase: &EraseGhost,
    attr_args: proc_macro::TokenStream,
    input: proc_macro::TokenStream,
) -> proc_macro::TokenStream {
    if !erase.keep() {
        return input;
    }

    let mut item = syn::parse_macro_input!(input as Item);
    let args = syn::parse_macro_input!(attr_args with syn::punctuated::Punctuated::<syn::Meta, syn::Token![,]>::parse_terminated);

    let mut attributes = Vec::new();
    let mut contains_non_external = false;
    let mut contains_external = false;
    let mut spec_fun = None;
    let mut spec_fn_attrs: Vec<syn::Attribute> = Vec::new();
    const VERIFY_ATTRS: [&str; 4] = ["rlimit", "spinoff_prover", "external_derive", "ext_equal"];
    const DUAL_ATTR: &str = "dual_spec";
    // Publish modes applied to the spec function generated by `dual_spec`.
    const DUAL_PUBLISH_ATTRS: [&str; 2] = ["open", "closed"];
    const DUAL_OPAQUE_ATTR: &str = "opaque";
    const IGNORE_VERIFY_ATTRS: [&str; 3] =
        ["external", "external_body", "external_type_specification"];
    // Modifier attrs are compatible with both external and non-external attrs.
    // They neither set contains_external nor contains_non_external.
    const MODIFIER_ATTRS: [&str; 3] = [
        "reject_recursive_types",
        "reject_recursive_types_in_ground_variants",
        "accept_recursive_types",
    ];

    for arg in &args {
        let path = arg.path().get_ident().expect("Invalid verus verifier attribute");
        if IGNORE_VERIFY_ATTRS.contains(&path.to_string().as_str()) {
            contains_external = true;
            attributes.push(quote_spanned!(arg.span() => #[verifier::#arg]));
        } else if VERIFY_ATTRS.contains(&path.to_string().as_str()) {
            contains_non_external = true;
            attributes.push(quote_spanned!(arg.span() => #[verifier::#arg]));
        } else if MODIFIER_ATTRS.contains(&path.to_string().as_str()) {
            attributes.push(quote_spanned!(arg.span() => #[verifier::#arg]));
        } else if DUAL_ATTR == path.to_string().as_str() {
            // This is a macro-level hack to support dual mode.
            // Thus, only a limited number of pure compute functions are
            // supported.
            // The real dual mode is not ready yet (e.g., verifier::dual_spec).
            // The spec function is generated with the name _VERUS_SPEC_<name>
            // if no name is given.
            if let syn::Item::Fn(f) = &mut item {
                let mut spec_f = f.clone();
                let ident = if let syn::Meta::List(list) = arg {
                    syn::parse2(list.tokens.clone())
                        .expect("unsupported tokens in verus_verify(dual_spec(...))")
                } else {
                    syn::Ident::new(
                        &format!("{DUAL_SPEC_PREFIX}_{}", f.sig.ident),
                        f.sig.ident.span(),
                    )
                };
                spec_f.sig.ident = ident.clone();
                spec_f.attrs = vec![mk_verus_attr_syn(f.span(), quote! { spec })];
                // remove proof-related macros
                replace_block(EraseGhost::Erase, spec_f.block_mut().unwrap(), false);
                spec_fun = Some(spec_f);

                attributes
                    .push(quote_spanned!(arg.span() => #[verifier::when_used_as_spec(#ident)]));
            }
        } else if DUAL_PUBLISH_ATTRS.contains(&path.to_string().as_str()) {
            spec_fn_attrs.push(mk_verus_attr_syn(path.span(), quote! { #arg }));
        } else if DUAL_OPAQUE_ATTR == path.to_string().as_str() {
            spec_fn_attrs.push(mk_verifier_attr_syn(path.span(), quote! { #arg }));
        } else {
            let span = arg.span();
            return proc_macro::TokenStream::from(quote_spanned!(span =>
                ::core::compile_error!("unsupported parameters {:?} in #[verus_verify(...)]", arg);
            ));
        }
    }
    if let Some(spec_f) = &mut spec_fun {
        spec_f.attrs.append(&mut spec_fn_attrs);
    } else if let Some(attr) = spec_fn_attrs.first() {
        let span = attr.span();
        return proc_macro::TokenStream::from(quote_spanned!(span =>
            ::core::compile_error!("publish modifiers in #[verus_verify(...)] require `dual_spec`");
        ));
    }
    if contains_external && contains_non_external {
        return proc_macro::TokenStream::from(quote_spanned!(args.span() =>
            ::core::compile_error!("conflict parameters in #[verus_verify(...)]");
        ));
    }
    if !contains_external {
        attributes.push(quote_spanned!(item.span() => #[#VERUS_INTERNAL(verify)]));
    }

    // Inject #[verus_spec] where missing and stamp impl methods with the sentinel marker.
    prepare_items_for_verus_spec(args.span(), &mut item);
    let mut new_stream = quote_spanned! {item.span()=>
        #(#attributes)*
        #item
    };
    spec_fun.map(|f| f.to_tokens(&mut new_stream));
    new_stream.into()
}

struct ExecReplacer {
    erase: EraseGhost,
    inside_external_code: bool,
    /// Remove the `|= ..` of `proof_with!`, since an unverified copy returns no ghost outputs
    drop_follows: bool,
}

impl VisitMut for ExecReplacer {
    // Enable the hack only when needed
    #[cfg(feature = "vpanic")]
    fn visit_macro_mut(&mut self, mac: &mut syn::Macro) {
        syn::visit_mut::visit_macro_mut(self, mac);
        // Only replace in verification mode
        if !self.erase.keep() || self.inside_external_code {
            return;
        }
        if let Some(x) = mac.path.segments.first_mut() {
            let ident = x.ident.to_string();
            if ident == "panic" {
                // The builtin panic macro could not be supported due to
                // the use of panic_fmt takes Argument and Argument is created via Arguments::new_v1
                // with a private struct rt::Argument.
                // Directly replacing panic macro is the simpliest solution.
                // Build the full path: vstd::vpanic
                let vstd = crate::syntax::Vstd(x.span());
                mac.path = syn::parse_quote_spanned!(x.span() => #vstd::vpanic);
            }
        }
    }

    fn visit_attribute_mut(&mut self, node: &mut syn::Attribute) {
        // Ignore verus_spec in non-verification mode.
        // Thus, non-verification mode does not need to use unstable features.
        if self.erase.keep() {
            if let (true, syn::Meta::List(list)) = (self.drop_follows, &mut node.meta) {
                if list.path.segments.last().is_some_and(|name| name.ident == VERUS_SPEC) {
                    list.tokens = without_follows(&list.tokens);
                }
            }
            return;
        }
        if let Some(last) = node.path().segments.last() {
            if last.ident == VERUS_SPEC {
                *node = syn::parse_quote! {
                    #[doc = r"verus_spec is applied only in verification mode"]
                }
            }
        }
    }

    /// convert proof_with macro to functin with ghost/tracked argumemts.
    /// In order to apply `with` to expr/stmt without using unstable feature.
    /// proof_with!(Tracked(x), Ghost(y);
    /// f(a);
    /// Also supports struct constructors with ghost/tracked fields:
    /// proof_with!{ p: Tracked(p) }
    /// STest { u }
    fn visit_block_mut(&mut self, block: &mut syn::Block) {
        // Don't call visit_block_mut to recurse on the whole block --
        // skip statements that will be processed by their own #[verus_spec] attribute.
        // syn::visit_mut::visit_block_mut(self, block);
        for stmt in &mut block.stmts {
            // Defer prepared items to their own #[verus_spec] expansion.
            let span = stmt.span();
            match stmt {
                syn::Stmt::Item(Item::Impl(item))
                    if self.inside_external_code || has_external_code_syn(&item.attrs) =>
                {
                    let saved = self.inside_external_code;
                    self.inside_external_code = true;
                    self.visit_stmt_mut(stmt);
                    self.inside_external_code = saved;
                }
                syn::Stmt::Item(
                    item @ (Item::Fn(_) | Item::Const(_) | Item::Static(_) | Item::Impl(_)),
                ) if !self.inside_external_code => {
                    prepare_items_for_verus_spec(span, item);
                }
                _ => self.visit_stmt_mut(stmt),
            }
        }

        // If we are in non-verification mode, we erase all proof-related statements.
        if !self.erase.keep() {
            block.stmts.retain(|stmt| !is_verus_proof_stmt(stmt));
            return;
        }

        let mut with_args: TokenStream = TokenStream::new();
        for stmt in &mut block.stmts {
            match stmt {
                syn::Stmt::Macro(syn::StmtMacro { mac, .. }) if mac.path.is_ident("proof_with") => {
                    if self.drop_follows {
                        mac.tokens = without_follows(&mac.tokens);
                    }
                    verus_syn::Token![with](mac.span()).to_tokens(&mut with_args);
                    mac.tokens.to_tokens(&mut with_args);
                }
                syn::Stmt::Local(syn::Local { attrs, init: Some(_), .. })
                    if !with_args.is_empty() =>
                {
                    attrs.push(crate::syntax::mk_rust_attr_syn(
                        with_args.span(),
                        VERUS_SPEC,
                        with_args,
                    ));
                    with_args = TokenStream::new();
                }
                syn::Stmt::Expr(expr, _) if !with_args.is_empty() => {
                    let call_with_spec = verus_syn::parse2(with_args.clone()).unwrap_or_else(|e| {
                        panic!("Failed to parse proof_with {:?}: {:?}", with_args, e)
                    });
                    rewrite_with_expr(self.erase.clone(), expr, call_with_spec);
                    with_args = TokenStream::new();
                }
                _ if with_args.is_empty() => {
                    // do nothing
                }
                _ => {
                    panic!(
                        "Expected a function call or struct constructor after proof_with! macro"
                    );
                }
            };
        }
    }

    fn visit_expr_for_loop_mut(&mut self, for_loop: &mut syn::ExprForLoop) {
        syn::visit_mut::visit_expr_for_loop_mut(self, for_loop);

        if !self.erase.keep() || self.inside_external_code {
            return;
        }

        // In verification mode, even without verus spec on the loop, we still
        // need to desugar the for loop.
        // So, if there's no `verus_spec` attribute, we need to add an empty one.
        let span = for_loop.span();
        add_verus_spec_if_needed(&mut for_loop.attrs, span);
    }
}

/// Check for misuse of `#[verus_spec]` and `#[verus_verify]`.
/// Returns `true` if a verus_macro has already been applied.
///
/// 1. Reject duplicate `#[verus_spec]` attributes.
///    Duplicate `#[verus_spec]` attributes introduce unnecessary complexity
///    and extra rewriting overhead.
///
/// 2. Reject `#[verus_verify]` applied after `#[verus_spec]`.
///    `#[verus_verify]` invokes `prepare_verus_spec`, which inserts
///    `#[verus_spec]` when needed. Applying it after an existing
///    `#[verus_spec]` may accidentally introduce duplicate attributes.
///
/// 3. Warn when `#[verus_spec]` is used inside a `verus!` block.
///    Using `#[verus_spec]` inside a `verus!` block may lead to problems since they are
///    not designed to work together. If allow_verus_macro is false, we reject such usage.
fn check_misuse_verus_spec(
    attrs: &[syn::Attribute],
    allow_verus_macro: bool,
) -> Result<bool, proc_macro::TokenStream> {
    let attr_span = proc_macro::Span::call_site();
    let mut verus_macro_applied = false;
    for attr in attrs {
        if let Some(ident) = attr.path().get_ident() {
            if ident == VERUS_SPEC {
                return Err(quote_spanned! { attr_span.into() => ::core::compile_error!(
                    "Multiple #[verus_spec] attributes are not allowed.
                    This may be caused by incorrect usage or a bug in builtin_macros");
                }
                .into());
            } else if ident == "verus_verify" {
                return Err(quote_spanned! { attr_span.into() => ::core::compile_error!(
                    "#[verus_verify] attributes should be applied before #[verus_spec].");
                }
                .into());
            }
        }
        if is_verus_macro_applied(&attr) {
            verus_macro_applied = true;
            if !allow_verus_macro {
                return Err(quote_spanned! { attr_span.into() => ::core::compile_error!(
                    "verus! macro is already applied.");
                }
                .into());
            }
        }
    }
    if verus_macro_applied {
        // Leave a warning when user mistakenly mixed them.
        #[cfg(verus_keep_ghost)]
        proc_macro::Diagnostic::spanned(
            attr_span,
            proc_macro::Level::Warning,
            "#[verus_spec] is likely used inside a verus! block.
            Consider move it out of verus! or remove #[verus_spec].",
        )
        .emit();
    }
    Ok(verus_macro_applied)
}

/// Check whether a Verus macro might have already been applied.
///
/// Both `#[verus_spec]` and `verus!` may be the source of the `#[verus::internal(...)]`.
/// The source of #[verus_spec] is ruled out if it is applied in `verus_spec`
/// rewriting and after `check_misuse_verus_spec` has been executed.
fn is_verus_macro_applied(attrs: &syn::Attribute) -> bool {
    let expected_internal = |args: &syn::Meta| match args {
        syn::Meta::List(meta_list) if meta_list.tokens.to_string() == "verify" => true,
        _ => false,
    };
    attrs.path().segments.len() == 2
        && attrs.path().segments[0].ident == "verus"
        && attrs.path().segments[1].ident == "internal"
        && !expected_internal(&attrs.meta)
}

/// Adds a `#[verus_spec]` attribute to the given attributes if it's not already present.
/// #[verus_spec] may be applied earlier or later than the current attribute.
/// If it's applied earlier, we can infer it via verus::internal(xxx).
/// If it's applied later, we can find it directly.
fn add_verus_spec_if_needed(attrs: &mut Vec<syn::Attribute>, span: proc_macro2::Span) {
    if attrs.iter().any(|attr| attr.path().get_ident().map_or(false, |ident| ident == VERUS_SPEC)) {
        return;
    }
    // `#[cfg_attr(pred, verus_spec(..))]` is expanded after this attribute (code that is also
    // built without Verus gates its specifications this way). An unconditional
    // `#[verus_spec]` would make two when `pred` holds, so the empty one is added only where
    // none of the predicates hold: `#[cfg_attr(not(any(pred, ..)), verus_spec)]`.
    let preds: Vec<TokenStream> = attrs.iter().filter_map(cfg_attr_verus_spec_pred).collect();
    if !preds.is_empty() {
        attrs.push(crate::syntax::mk_rust_attr_syn(
            span,
            "cfg_attr",
            quote_spanned! { span => not(any(#(#preds),*)), verus_spec },
        ));
        return;
    }
    attrs.push(crate::syntax::mk_rust_attr_syn(span, VERUS_SPEC, TokenStream::new()));
}

/// The predicate of `#[cfg_attr(pred, .., verus_spec(..), ..)]`
fn cfg_attr_verus_spec_pred(attr: &syn::Attribute) -> Option<TokenStream> {
    if !attr.path().is_ident("cfg_attr") {
        return None;
    }
    let syn::Meta::List(list) = &attr.meta else { return None };
    // the predicate is everything before the first top-level `,`; the attributes follow, and a
    // top-level identifier `verus_spec` there is the attribute (nested groups such as
    // `verus_spec(..)` or `all(..)` are single token trees)
    let mut pred = TokenStream::new();
    let mut after_pred = false;
    for tt in list.tokens.clone() {
        match tt {
            proc_macro2::TokenTree::Punct(p) if p.as_char() == ',' => after_pred = true,
            proc_macro2::TokenTree::Ident(i) if after_pred && i == VERUS_SPEC => return Some(pred),
            tt if !after_pred => pred.extend(std::iter::once(tt)),
            _ => {}
        }
    }
    None
}

/// Prepares items under `#[verus_verify]` or in verified blocks for subsequent
/// `#[verus_spec]` expansion.
///
/// This function performs two tasks:
///
/// 1. **Inject `#[verus_spec]` where missing.** Items and impl items in verified
///    code without `#[verus_spec]` would otherwise be marked as
///    verifier-aware without receiving the necessary rewrites (loop desugaring,
///    const/static proxy generation, etc.), resulting in confusing error messages.
///    An empty `#[verus_spec]` is added so the rewriter has something to act on.
///
/// 2. **Mark impl methods with a sentinel attribute.** Each impl method that has
///    (or just received) a `#[verus_spec]` attribute is tagged with an internal
///    `#[allow(unused, verus_impl_method_marker)]` attribute. This signals to the
///    `#[verus_spec]` expansion that the method lives inside an impl block,
///    enabling it to apply impl-specific rewrites.
///
/// Recursion into nested items is intentionally skipped here; `#[verus_spec]`
/// handles that during its own expansion pass.
fn prepare_items_for_verus_spec(span: proc_macro2::Span, i: &mut syn::Item) {
    match i {
        syn::Item::Const(syn::ItemConst { attrs, .. })
        | syn::Item::Static(syn::ItemStatic { attrs, .. })
        | syn::Item::Fn(syn::ItemFn { attrs, .. }) => {
            add_verus_spec_if_needed(attrs, span);
        }
        syn::Item::Impl(i) => {
            let is_trait_impl = i.trait_.is_some();
            for item in &mut i.items {
                match item {
                    syn::ImplItem::Const(syn::ImplItemConst { attrs, .. }) if !is_trait_impl => {
                        // A trait impl cannot contain the extra proxy function generated by
                        // #[verus_spec] on an associated const.
                        add_verus_spec_if_needed(attrs, span);
                    }
                    syn::ImplItem::Fn(syn::ImplItemFn { attrs, .. }) => {
                        add_verus_spec_if_needed(attrs, span);
                        attrs.push(crate::syntax::mk_rust_attr_syn(
                            span,
                            "allow",
                            quote_spanned! { span => (unused, verus_impl_method_marker)},
                        ));
                    }
                    _ => {}
                }
            }
        }
        _ => {}
    }
}

fn is_verus_proof_stmt(stmt: &syn::Stmt) -> bool {
    pub const VERUS_MACROS: [&str; 3] = ["proof", "proof_decl", "proof_with"];
    if let syn::Stmt::Macro(mac_stmt) = stmt {
        let syn::Macro { path, .. } = &mac_stmt.mac;
        if let Some(ident) = path.get_ident() {
            return VERUS_MACROS.contains(&ident.to_string().as_str());
        }
    }
    false
}

// We need to replace some macros/attributes.
// For example, panic, println, fmt macro is hard to support in verus.
// We can replace them to enable the support.
// TODO: when tracked/ghost is supported, we need to clear verus-related
// attributes for expression so that unverfied `cargo build` does not need to
// enable unstable feature for macro.
pub(crate) fn replace_block(
    erase: EraseGhost,
    fblock: &mut syn::Block,
    inside_external_code: bool,
) {
    let mut replacer = ExecReplacer { erase, inside_external_code, drop_follows: false };
    replacer.visit_block_mut(fblock);
}

pub(crate) fn replace_expr(erase: EraseGhost, expr: &mut syn::Expr) {
    let mut replacer = ExecReplacer { erase, inside_external_code: false, drop_follows: false };
    replacer.visit_expr_mut(expr);
}

pub(crate) fn rewrite_verus_spec(
    erase: EraseGhost,
    outer_attr_tokens: proc_macro::TokenStream,
    input: proc_macro::TokenStream,
) -> proc_macro::TokenStream {
    if erase.erase_all() {
        return input;
    }
    // Remove the last `,` if `input` has one.
    let mut tokens: Vec<_> = proc_macro2::TokenStream::from(input).into_iter().collect();
    if matches!(tokens.last(), Some(proc_macro2::TokenTree::Punct(p)) if p.as_char() == ',') {
        tokens.pop();
    }
    let input: proc_macro::TokenStream =
        tokens.into_iter().collect::<proc_macro2::TokenStream>().into();

    let f = match syn::parse::<VerusSpecTarget>(input) {
        Ok(f) => f,
        Err(err) => {
            // Make sure at least one error is reported, just in case Rust parses the function
            // successfully but syn fails to parse it.
            // (In the normal case, this results in a redundant extra error message after
            // the normal Rust syntax error, but it's a reasonable looking error message.)
            return proc_macro::TokenStream::from(
                quote_spanned!(err.span() => ::core::compile_error!("Misuse of #[verus_spec]");),
            );
        }
    };

    match f {
        VerusSpecTarget::FnOrLoop(f) => {
            rewrite_verus_spec_on_fun_or_loop(erase, outer_attr_tokens, f)
        }
        VerusSpecTarget::ItemConst(i) => {
            if let Err(error_tokens) = check_misuse_verus_spec(&i.attrs, true) {
                return error_tokens;
            }
            rewrite_verus_spec_on_item_const(erase, outer_attr_tokens, i)
        }
        VerusSpecTarget::ItemStatic(i) => {
            if let Err(error_tokens) = check_misuse_verus_spec(&i.attrs, true) {
                return error_tokens;
            }
            rewrite_verus_spec_on_item_static(erase, outer_attr_tokens, i)
        }
        VerusSpecTarget::IOTarget(i) => {
            rewrite_verus_spec_on_expr_local(erase, outer_attr_tokens, i)
        }
    }
}

fn closure_to_fn_sig(closure: &syn::ExprClosure) -> syn::Signature {
    let infer_type = |span| {
        Box::new(syn::Type::Infer(syn::TypeInfer { underscore_token: syn::Token![_](span) }))
    };
    syn::Signature {
        constness: closure.constness,
        asyncness: closure.asyncness,
        unsafety: None,
        abi: None,
        fn_token: syn::Token![fn](closure.span()),
        ident: syn::Ident::new("closure", closure.span()),
        generics: syn::Generics::default(),
        inputs: closure
            .inputs
            .iter()
            .map(|arg| {
                let (pat, ty) = match arg {
                    syn::Pat::Type(pat_ty) => (pat_ty.pat.clone(), pat_ty.ty.clone()),
                    syn::Pat::Ident(pat_ident) => {
                        let ty = infer_type(pat_ident.span());
                        (Box::new(syn::Pat::Ident(pat_ident.clone())), ty)
                    }
                    _ => {
                        panic!("unexpected pattern in closure argument: {:?}", arg);
                    }
                };
                syn::FnArg::Typed(syn::PatType {
                    attrs: vec![],
                    pat: pat,
                    colon_token: syn::Token![:](arg.span()),
                    ty: ty,
                })
            })
            .collect(),
        variadic: None,
        output: closure.output.clone(),
        paren_token: syn::token::Paren::default(),
    }
}

fn syn_to_verus_syn<V: verus_syn::parse::Parse>(input: impl ToTokens) -> V {
    let tokens = input.to_token_stream();
    verus_syn::parse2(tokens).unwrap()
}

pub(crate) fn rewrite_verus_spec_on_item_const(
    erase_ghost: EraseGhost,
    outer_attr_tokens: proc_macro::TokenStream,
    item_const: ItemConst,
) -> proc_macro::TokenStream {
    if erase_ghost.erase() {
        return item_const.to_token_stream().into();
    }
    let spec_attr =
        verus_syn::parse_macro_input!(outer_attr_tokens as verus_syn::SignatureSpecAttr);
    let mut verus_item_const = syn_to_verus_syn::<verus_syn::ItemConst>(item_const);
    let span = verus_item_const.span();
    if spec_attr.spec.ensures.is_some() {
        verus_item_const.ensures = spec_attr.spec.ensures;
        verus_item_const.mode = verus_syn::FnMode::Exec(verus_syn::ModeExec {
            exec_token: verus_syn::Token![exec](span),
        });
        verus_item_const.block = Some(Box::new(verus_syn::Block {
            brace_token: verus_syn::token::Brace::default(),
            stmts: vec![verus_syn::Stmt::Expr(
                verus_syn::Expr::Verbatim(verus_item_const.expr.to_token_stream()),
                None,
            )],
        }));
        verus_item_const.eq_token = None;
        verus_item_const.expr = None;
        verus_item_const.semi_token = None;
    }
    let mut items = vec![verus_syn::Item::Const(verus_item_const)];
    crate::syntax::rewrite_items_inner(&mut items, erase_ghost, true)
}

pub(crate) fn rewrite_verus_spec_on_item_static(
    erase_ghost: EraseGhost,
    outer_attr_tokens: proc_macro::TokenStream,
    item_static: syn::ItemStatic,
) -> proc_macro::TokenStream {
    if erase_ghost.erase() {
        return item_static.to_token_stream().into();
    }
    let spec_attr =
        verus_syn::parse_macro_input!(outer_attr_tokens as verus_syn::SignatureSpecAttr);
    let mut verus_item_static = syn_to_verus_syn::<verus_syn::ItemStatic>(item_static);
    let span = verus_item_static.span();
    // Must add exec mode to static explicitly
    verus_item_static.mode =
        verus_syn::FnMode::Exec(verus_syn::ModeExec { exec_token: verus_syn::Token![exec](span) });
    if spec_attr.spec.ensures.is_some() {
        verus_item_static.ensures = spec_attr.spec.ensures;
        verus_item_static.block = Some(Box::new(verus_syn::Block {
            brace_token: verus_syn::token::Brace::default(),
            stmts: vec![verus_syn::Stmt::Expr(
                verus_syn::Expr::Verbatim(verus_item_static.expr.to_token_stream()),
                None,
            )],
        }));
        verus_item_static.eq_token = None;
        verus_item_static.expr = None;
        verus_item_static.semi_token = None;
    }
    let mut items = vec![verus_syn::Item::Static(verus_item_static)];
    crate::syntax::rewrite_items_inner(&mut items, erase_ghost, true)
}

pub(crate) fn rewrite_verus_spec_on_fun_or_loop(
    erase: EraseGhost,
    outer_attr_tokens: proc_macro::TokenStream,
    f: AnyFnOrLoop,
) -> proc_macro::TokenStream {
    match f {
        AnyFnOrLoop::Fn(mut fun) => {
            match check_misuse_verus_spec(&fun.attrs, true) {
                Ok(_verus_applied) => {}
                Err(error_tokens) => return error_tokens,
            };

            // Note: trait default methods appear in this case,
            // since they look syntactically like non-trait functions
            let spec_attr =
                verus_syn::parse_macro_input!(outer_attr_tokens as verus_syn::SignatureSpecAttr);

            fun.attrs.push(mk_verus_attr_syn(fun.span(), quote! { verus_macro }));

            let is_hidden_impl_marker = |attr: &syn::Attribute| {
                attr.path().get_ident().map_or(false, |ident| {
                    ident == "allow"
                        && matches!(&attr.meta, syn::Meta::List(meta_list)
                        if meta_list.tokens.to_string().contains("verus_impl_method_marker"))
                })
            };

            // Check if the function has the impl method marker
            let is_impl_fn = fun.attrs.iter().any(&is_hidden_impl_marker);

            // Remove the marker attribute (internal use only)
            fun.attrs.retain(|attr| !is_hidden_impl_marker(attr));

            let mut new_stream = TokenStream::new();
            let mut rustdoc_attrs: Vec<syn::Attribute> = vec![];
            if crate::rustdoc::env_rustdoc() {
                let mut verus_fun: verus_syn::ItemFn = syn_to_verus_syn(fun.clone());
                verus_fun.sig.spec = spec_attr.spec.clone();

                // Set return variable name
                if let Some((verus_syn::Pat::Ident(pat_ident), _)) = &spec_attr.ret_pat {
                    if let verus_syn::ReturnType::Type(_, _, opt_name, _) =
                        &mut verus_fun.sig.output
                    {
                        *opt_name = Some(Box::new((
                            verus_syn::token::Paren::default(),
                            verus_syn::Pat::Ident(pat_ident.clone()),
                            verus_syn::Token![:](pat_ident.span()),
                        )));
                    }
                }

                crate::rustdoc::process_item_fn(&mut verus_fun);

                for attr in &verus_fun.attrs {
                    if attr.path().is_ident("doc")
                        && attr.to_token_stream().to_string().contains("verusdoc_special_attr")
                    {
                        if let Ok(doc_attrs) =
                            syn::Attribute::parse_outer.parse(attr.to_token_stream().into())
                        {
                            rustdoc_attrs.extend(doc_attrs);
                        }
                    }
                }
            }

            // Create a copy of unverified function.
            // To avoid misuse of the unverified function,
            // we add `requires false` and thus prevent verified function to use it.
            // Allow unverified code to use the function without changing in/output.
            if let Some(with) = &spec_attr.spec.with {
                let mut extra_funs = rewrite_unverified_func(&mut fun, with, erase);

                if crate::rustdoc::env_rustdoc() {
                    if let Some(unverified_fun) = extra_funs.last_mut() {
                        unverified_fun.attrs.extend(rustdoc_attrs.clone());
                    }
                    fun.attrs.push(crate::syntax::mk_rust_attr_syn(
                        with.with.span(),
                        "doc",
                        quote! {hidden},
                    ));
                }
                extra_funs.iter().for_each(|f| f.to_tokens(&mut new_stream));
            } else if crate::rustdoc::env_rustdoc() {
                fun.attrs.extend(rustdoc_attrs);
            }

            // Inject doc attribute in rustdoc mode
            if crate::rustdoc::env_rustdoc() {
                let mut verus_fun: verus_syn::ItemFn = syn_to_verus_syn(fun.clone());
                verus_fun.sig.spec = spec_attr.spec.clone();

                // Set return variable name
                if let Some((verus_syn::Pat::Ident(pat_ident), _)) = &spec_attr.ret_pat {
                    if let verus_syn::ReturnType::Type(_, _, opt_name, _) =
                        &mut verus_fun.sig.output
                    {
                        *opt_name = Some(Box::new((
                            verus_syn::token::Paren::default(),
                            verus_syn::Pat::Ident(pat_ident.clone()),
                            verus_syn::Token![:](pat_ident.span()),
                        )));
                    }
                }

                crate::rustdoc::process_item_fn(&mut verus_fun);

                for attr in &verus_fun.attrs {
                    if attr.path().is_ident("doc")
                        && attr.to_token_stream().to_string().contains("verusdoc_special_attr")
                    {
                        if let Ok(doc_attrs) =
                            syn::Attribute::parse_outer.parse(attr.to_token_stream().into())
                        {
                            fun.attrs.extend(doc_attrs);
                        }
                    }
                }
            }

            // Update function signature based on verus_spec.
            let spec_stmts =
                syntax::sig_specs_attr(erase, spec_attr, &mut fun.sig, is_impl_fn, false);

            if erase.erase() {
                // In erase mode, just return the stub functions.
                // No need to add proof statements.
                fun.to_tokens(&mut new_stream);
                return proc_macro::TokenStream::from(new_stream);
            }

            // Add the spec/proof (requires/ensures) to the function body.
            let new_stmts = spec_stmts.into_iter().map(|s| parse2(quote! { #s }).unwrap());
            let _ = fun.block_mut().unwrap().stmts.splice(0..0, new_stmts);

            // Parse and replace proof_xxx!() inside function and replace panic.
            let inside_external_code = has_external_code_syn(&fun.attrs);
            replace_block(erase, fun.block_mut().unwrap(), inside_external_code);
            fun.to_tokens(&mut new_stream);
            proc_macro::TokenStream::from(new_stream)
        }
        // erase non-function cases if in erase mode
        _ if erase.erase() => return f.to_token_stream().into(),
        AnyFnOrLoop::Closure(mut closure) => {
            replace_expr(erase, &mut closure.body);
            let mut spec_attr =
                verus_syn::parse_macro_input!(outer_attr_tokens as verus_syn::SignatureSpecAttr);
            if let Some(_) = &spec_attr.spec.with {
                return quote_spanned! {spec_attr.span() => ::core::compile_error!("`with` does not support closure")}.into();
            }
            let mut signature = closure_to_fn_sig(&closure);
            // A type in `$ret: $type =>` is used only for the specification.
            // We do not add it to the closure itself, because the compiled program
            // (where this attribute is erased) would not see it,
            // and the two programs could infer different types for the closure body.
            if let Some((verus_syn::Pat::Type(pat_ty), ar)) = spec_attr.ret_pat {
                spec_attr.ret_pat = Some((*pat_ty.pat.clone(), ar));
                signature.output = syn::ReturnType::Type(
                    syn::Token![->](pat_ty.span()),
                    Box::new(syn::Type::Verbatim(pat_ty.ty.to_token_stream())),
                );
            }
            if matches!(signature.output, syn::ReturnType::Default) {
                return quote_spanned! {closure.span() =>
                    ::core::compile_error!("Closure must have a return type, or add `$ret: $type =>` in verus_spec");
                }.into();
            }
            let spec_stmts = syntax::sig_specs_attr(erase, spec_attr, &mut signature, false, true);
            let body = &closure.body;
            let body_span = closure.body.span();
            let new_body = quote_spanned!(body_span =>
                #(#spec_stmts)*
                {#body}
            );
            // Construct an explicit block (rather than leaving the body as Verbatim) so that
            // syn does not wrap the body in braces with call_site spans when printing a closure
            // with a return type. A call_site span at the end of the closure would cause rustc
            // to give the whole closure the macro's span, and hence the edition of
            // builtin_macros rather than the user's edition, which affects closure capture
            // semantics (see https://github.com/verus-lang/verus/issues/2997).
            // The explicit block is also needed when the closure has no return type,
            // since the body then must be a single expression.
            *closure.body = Expr::Block(syn::ExprBlock {
                attrs: vec![],
                label: None,
                block: syn::Block {
                    brace_token: syn::token::Brace(body_span),
                    stmts: vec![syn::Stmt::Expr(Expr::Verbatim(new_body), None)],
                },
            });
            closure.to_token_stream().into()
        }
        AnyFnOrLoop::TraitMethod(mut method) => {
            // Note: default trait methods appear in the AnyFnOrLoop::Fn case, not here
            if let Err(error_tokens) = check_misuse_verus_spec(&method.attrs, true) {
                return error_tokens;
            }
            let spec_attr =
                verus_syn::parse_macro_input!(outer_attr_tokens as verus_syn::SignatureSpecAttr);
            let mut new_stream = TokenStream::new();

            if let Some(with) = &spec_attr.spec.with {
                // Trait method requires can only be inherited from the trait declaration
                // However, we cannot distinguish trait function impl vs other function impl.
                // let unverified_method = rewrite_unverified_func(&mut method, with.with.span());
                // unverified_method.to_tokens(&mut new_stream);
                return proc_macro::TokenStream::from(
                    quote_spanned!(with.with.span() => ::core::compile_error!("`with` does not support trait");),
                );
            }

            let inputs = method.sig.inputs.clone();
            let spec_stmts = syntax::sig_specs_attr(erase, spec_attr, &mut method.sig, true, false);
            let new_stmts = spec_stmts.into_iter().map(|s| parse2(quote! { #s }).unwrap());
            let mut spec_fun_opt = syntax_trait::split_trait_method_syn(&method, erase.erase());
            // restore the original args in the trait method, since Rust rejects
            // patterns like `__verus_param_N @ p` in methods without bodies
            method.sig.inputs = inputs;
            let spec_fun = spec_fun_opt.as_mut().unwrap_or(&mut method);
            let _ = spec_fun.block_mut().unwrap().stmts.splice(0..0, new_stmts);
            method.attrs.push(mk_verus_attr_syn(method.span(), quote! { verus_macro }));
            spec_fun_opt.to_tokens(&mut new_stream);
            method.to_tokens(&mut new_stream);
            proc_macro::TokenStream::from(new_stream)
        }
        AnyFnOrLoop::ForLoop(forloop) => {
            let spec_attr = verus_syn::parse_macro_input!(outer_attr_tokens as verus_syn::LoopSpec);
            syntax::for_loop_spec_attr(erase, spec_attr, forloop).to_token_stream().into()
        }
        AnyFnOrLoop::Loop(mut l) => {
            let spec_attr = verus_syn::parse_macro_input!(outer_attr_tokens as verus_syn::LoopSpec);
            let spec_stmts = syntax::while_loop_spec_attr(erase, spec_attr);
            let new_stmts = spec_stmts.into_iter().map(|s| parse2(quote! { #s }).unwrap());
            if erase.keep() {
                l.body.stmts.splice(0..0, new_stmts);
            }
            l.to_token_stream().into()
        }
        AnyFnOrLoop::While(mut l) => {
            let spec_attr = verus_syn::parse_macro_input!(outer_attr_tokens as verus_syn::LoopSpec);
            let spec_stmts = syntax::while_loop_spec_attr(erase, spec_attr);
            let new_stmts = spec_stmts.into_iter().map(|s| parse2(quote! { #s }).unwrap());
            if erase.keep() {
                l.body.stmts.splice(0..0, new_stmts);
            }
            l.to_token_stream().into()
        }
    }
}

pub(crate) fn proof_rewrite(erase: EraseGhost, input: TokenStream) -> proc_macro::TokenStream {
    if erase.keep() {
        let block: TokenStream =
            syntax::proof_block(erase, quote_spanned!(input.span() => {#input}).into()).into();
        quote! {
            #[#VERUS_INTERNAL(proof_block)]
            {
                #block;
            }
        }
        .into()
    } else {
        proc_macro::TokenStream::new()
    }
}

/// The `verus_spec(with)` annotation can be applied to either a local statement or an expression.
///
/// - When applied to an expression (`expr`), the trailing semicolon (`;`) is ignored due to limitations of the procedure macro.
///   To include the semicolon, developers must use the following syntax:
///   ```rust
///   {#[verus_spec(with ..)] expr};
///   ```
///
/// - When used with an expression, developers must explicitly declare the returned ghost or tracked patterns.
///   This is because the additional declarations cannot be automatically added in a meaningful way.
///
/// Example:
/// ```rust
/// if #[verus_io(with Tracked(arg1), Ghost(arg2) -> Tracked(out) |= Tracked(extra))]
/// call(arg0) == something {
/// }
/// ```
/// This will be transformed to the following:
/// ```rust
/// {
///     let (tmp, tmp_out) = call(arg0, Tracked(arg1), Tracked(arg2));
///     proof!{out = tmp_out.get();}  // Ensuring `out` is properly assigned.
///     (tmp, Tracked(extra))  // Returning the transformed values.
/// }
/// ```
///
/// The recommended approach for handling returned ghost/tracked outputs is to use a local statement:
///
/// Example:
/// ```rust
/// #[verus_spec(with Tracked(arg1), Ghost(arg2) -> Tracked(out) |= Tracked(extra))]
/// let out0 = call(arg0);
/// ```
/// This will be transformed to:
/// ```rust
/// let tracked mut out;
/// let out0 = {
///     let (tmp, tmp_out) = call(arg0, Tracked(arg1), Tracked(arg2));
///     proof!{out = tmp_out.get();}  // Ensure proper assignment of the ghost value.
///     (tmp, Tracked(extra))  // Returning the transformed values.
/// };
/// ```
fn rewrite_verus_spec_on_expr_local(
    erase: EraseGhost,
    attr_input: proc_macro::TokenStream,
    io_target: VerusIOTarget,
) -> proc_macro::TokenStream {
    if erase.erase() {
        return io_target.to_token_stream().into();
    }
    let call_with_spec = verus_syn::parse_macro_input!(attr_input as verus_syn::WithSpecOnExpr);
    let tokens = match io_target {
        VerusIOTarget::Local(mut local) => {
            if let Err(error_tokens) = check_misuse_verus_spec(&local.attrs, true) {
                return error_tokens;
            }
            let syn::Local { init, .. } = &mut local;
            if let Some(syn::LocalInit { expr, .. }) = init {
                let x_declares = rewrite_with_expr(erase, expr, call_with_spec);
                quote! {
                    #(#x_declares)*
                    #local
                }
            } else {
                proc_macro2::TokenStream::from(quote_spanned!(local.span() =>
                    ::core::compile_error!("with attribute cannot be applied to a local without init");
                ))
            }
        }
        VerusIOTarget::Expr(mut e) => {
            rewrite_with_expr(erase, &mut e, call_with_spec);
            e.into_token_stream()
        }
    };
    tokens.into()
}

/// Wrap an expression with a `|=` follow clause, producing a tuple `(expr, follow)`.
/// Used by both struct-constructor and function-call proof_with! handling.
fn apply_follows(erase: &EraseGhost, expr: &mut Expr, follow_tokens: TokenStream) {
    let follow: TokenStream =
        syntax::rewrite_expr(erase.clone(), false, follow_tokens.into()).into();
    *expr = Expr::Verbatim(
        quote_spanned!(expr.span() => #[#VERUS_INTERNAL(proof_with_follow)] (#expr, #follow)),
    );
}

/// The tokens of a `proof_with!` invocation before its `|=` follows, which come last
fn without_follows(tokens: &TokenStream) -> TokenStream {
    use proc_macro2::TokenTree;
    let is_punct = |t: &TokenTree, c| matches!(t, TokenTree::Punct(p) if p.as_char() == c);
    let mut tokens: Vec<TokenTree> = tokens.clone().into_iter().collect();
    if let Some(end) = tokens.windows(2).position(|t| is_punct(&t[0], '|') && is_punct(&t[1], '='))
    {
        tokens.truncate(end);
    }
    tokens.into_iter().collect()
}

fn is_tracked_ghost_expr(expr: &verus_syn::Expr) -> bool {
    // check expr is of the form Tracked(...) or Ghost(...)
    if let verus_syn::Expr::Call(verus_syn::ExprCall { func, .. }) = expr {
        if let verus_syn::Expr::Path(path) = func.as_ref() {
            if let Some(ident) = path.path.get_ident() {
                return ident == "Tracked" || ident == "Ghost";
            }
        }
    }
    false
}

/// Apply ghost/tracked fields in `with` clause to a struct constructor expression.
/// Return Err if the ghost/tracked fields are not valid.
fn apply_erased_fields<'a>(
    erase: EraseGhost,
    expr: &mut Expr,
    erased_fields: impl Iterator<Item = &'a verus_syn::FieldValue>,
) -> Result<(), ()> {
    let syn::Expr::Struct(expr_struct) = expr else {
        // If there's no struct constructor, we cannot apply ghost/tracked fields.
        if let Some(field) = erased_fields.last() {
            *expr = syn::Expr::Verbatim(quote_spanned! {field.span() =>
                ::core::compile_error!("Ghost/tracked fields can only be applied to struct constructors.")
            });
            return Err(());
        }
        // No ghost/tracked fields, just return.
        return Ok(());
    };
    for field in erased_fields {
        let rewritten =
            syntax::rewrite_expr(erase.clone(), false, field.expr.to_token_stream().into());
        let verus_syn::Member::Named(field_name) = &field.member else {
            *expr = syn::Expr::Verbatim(quote_spanned! {field.member.span() =>
                ::core::compile_error!("A ghost/tracked field must be a named field.")
            });
            return Err(());
        };
        if !is_tracked_ghost_expr(&field.expr) {
            *expr = syn::Expr::Verbatim(quote_spanned! {field.expr.span() =>
                ::core::compile_error!("A ghost/tracked field must be a tracked/ghost expression. If you want to add ghost/tracked fields to a struct constructor, you should use $ident: Tracked/Ghost($ident).")
            });
            return Err(());
        }
        assert!(field.attrs.is_empty()); // guarded by verus_syn::WithSpecOnExpr parsing
        let extra_field = syn::FieldValue {
            attrs: vec![],
            member: syn::Member::Named(field_name.clone()),
            colon_token: field.colon_token.and_then(|c| Some(syn::Token![:](c.span()))),
            expr: syn::Expr::Verbatim(rewritten.into()),
        };
        expr_struct.fields.push(extra_field);
    }
    return Ok(());
}

// Expand `with extra_in => extra_out` on a method call expr.
// Return some pre-statements that needs to be declared before the expr.
fn rewrite_with_expr(
    erase: EraseGhost,
    expr: &mut Expr,
    call_with_spec: verus_syn::WithSpecOnExpr,
) -> Vec<verus_syn::Stmt> {
    let verus_syn::WithSpecOnExpr { inputs, outputs, follows, erased_fields, .. } = call_with_spec;

    // The call as it appears in a build without Verus (where it is not renamed).
    // rust_verify checks that it resolves to the twin of the renamed verified callee.
    let mut compiled_call: Option<Expr> = None;
    if outputs.is_some() || inputs.len() > 0 {
        let mut original = expr.clone();
        // Nested proof_with! calls in the arguments were already rewritten;
        // use the calls as written in the copy.
        StripProofWithCallee { func: proof_with_callee_path(expr.span()).to_string() }
            .visit_expr_mut(&mut original);
        match expr {
            syn::Expr::Call(syn::ExprCall { func, .. }) => {
                if let Expr::Path(path) = func.as_mut() {
                    let x = &path.path.segments.last().unwrap().ident;
                    path.path.segments.last_mut().unwrap().ident =
                        syn::Ident::new(&format!("{VERIFIED}_{x}"), x.span());
                    compiled_call = Some(original);
                }
            }
            syn::Expr::MethodCall(syn::ExprMethodCall { method, .. }) => {
                let x = &method;
                *method = syn::Ident::new(&format!("{VERIFIED}_{x}"), x.span());
                compiled_call = Some(original);
            }
            syn::Expr::Try(syn::ExprTry { expr, .. }) => {
                let call_with_spec = verus_syn::WithSpecOnExpr {
                    inputs,
                    outputs,
                    follows,
                    erased_fields,
                    ..call_with_spec
                };
                return rewrite_with_expr(erase, expr, call_with_spec);
            }
            _ => {
                *expr = Expr::Verbatim(quote_spanned!(expr.span() =>
                    ::core::compile_error!("with ghost inputs/outputs cannot be applied to a non-call expression. You may want to use proof_with!(|= var) to append a ghost var to the expr.")
                ));
                return vec![];
            }
        }
    }

    if apply_erased_fields(erase.clone(), expr, erased_fields.iter()).is_err() {
        return vec![];
    }
    match expr {
        syn::Expr::Call(syn::ExprCall { args, .. })
        | syn::Expr::MethodCall(syn::ExprMethodCall { args, .. }) => {
            for arg in inputs {
                let arg =
                    syntax::rewrite_expr(erase.clone(), false, arg.into_token_stream().into());
                args.push(syn::Expr::Verbatim(arg.into()));
            }
        }
        _ => {}
    };
    let x_declares = if let Some((_, extra_pat)) = outputs {
        // The expected pat.
        let tmp_pat =
            verus_syn::Pat::Verbatim(quote_spanned! {expr.span() => __verus_tmp_expr_var__});
        let mut elems =
            verus_syn::punctuated::Punctuated::<verus_syn::Pat, verus_syn::Token![,]>::new();
        elems.push(tmp_pat.clone());
        elems.push(extra_pat);
        // The actual pat.
        let mut pat = verus_syn::Pat::Tuple(verus_syn::PatTuple {
            attrs: vec![],
            paren_token: verus_syn::token::Paren::default(),
            elems,
        });
        let (x_declares, x_assigns) = syntax::rewrite_exe_pat(&mut pat);
        *expr = syn::Expr::Verbatim(
            quote_spanned_builtin_builtin_macros! { _verus_builtin, verus_builtin_macros, expr.span() => {
                let #pat = #expr;
                #verus_builtin_macros::proof!{
                    #(#x_assigns)*
                }
                #tmp_pat
            }
            },
        );
        x_declares
    } else {
        vec![]
    };
    if let Some((_, follow)) = follows {
        apply_follows(&erase, expr, follow.into_token_stream());
    }
    if let Some(compiled_call) = compiled_call {
        // `proof_with_callee(verified_expr, compiled_call)`, where verified_expr is the call
        // to `_VERUS_VERIFIED_f`, possibly wrapped by the `=>` outputs block and `|=` tuple.
        // This is a syn node (not Verbatim), so that an enclosing proof_with! can find it.
        let span = expr.span();
        let func: syn::ExprPath = syn::parse2(proof_with_callee_path(span)).unwrap();
        let mut args = syn::punctuated::Punctuated::new();
        args.push(expr.clone());
        args.push(compiled_call);
        *expr = Expr::Call(syn::ExprCall {
            attrs: vec![],
            func: Box::new(Expr::Path(func)),
            paren_token: syn::token::Paren(span),
            args,
        });
    }
    x_declares
}

fn proof_with_callee_path(span: proc_macro2::Span) -> TokenStream {
    quote_spanned_builtin!(verus_builtin, span => #verus_builtin::proof_with_callee)
}

/// Replace `proof_with_callee(verified_expr, compiled_call)` (as emitted above,
/// `func` is the emitted path) by `compiled_call`
struct StripProofWithCallee {
    func: String,
}

impl VisitMut for StripProofWithCallee {
    fn visit_expr_mut(&mut self, e: &mut Expr) {
        if let Expr::Call(syn::ExprCall { func, args, .. }) = e {
            if let Expr::Path(path) = func.as_ref() {
                if args.len() == 2 && path.to_token_stream().to_string() == self.func {
                    *e = args[1].clone();
                    return;
                }
            }
        }
        syn::visit_mut::visit_expr_mut(self, e);
    }
}

// Create a copy of function with unverified function signature, to enable
// seamless use of unverified call to the function in verification.
// In keep mode, its body is `requires false`, declarations of the `with` inputs and the
// verified function's body without its `|=` follows.
fn rewrite_unverified_func(
    fun: &mut syn::ItemFn,
    with: &verus_syn::WithSpecOnFn,
    erase: EraseGhost,
) -> Vec<syn::ItemFn> {
    let span = with.with.span();
    let mut ret = vec![];
    let mut unverified_fun = fun.clone();
    let unimplemented = syn::Stmt::Expr(
        syn::Expr::Verbatim(quote_spanned! {span => ::core::unimplemented!()}),
        Some(syn::token::Semi { spans: [span] }),
    );
    let precondition_false = syn::Stmt::Expr(
        syn::Expr::Verbatim(quote_spanned_builtin!(verus_builtin, span =>
            #[#VERUS_INTERNAL(header_call)] #verus_builtin::requires([false])
        )),
        Some(syn::token::Semi { spans: [span] }),
    );
    unverified_fun.attrs_mut().push(mk_verus_attr_syn(span, quote! { external_body }));
    if !crate::rustdoc::env_rustdoc() {
        unverified_fun.attrs_mut().push(crate::syntax::mk_rust_attr_syn(
            span,
            "doc",
            quote! {hidden},
        ));
    }
    if let Some(block) = unverified_fun.block_mut() {
        if erase.keep() {
            let inside_external_code = has_external_code_syn(&fun.attrs);
            ExecReplacer { erase, inside_external_code, drop_follows: true }.visit_block_mut(block);
            // The body's ghost code names the `with` inputs, which unverified callers do not pass
            block.stmts.splice(0..0, with.inputs.iter().flat_map(with_input_declaration));
            block.stmts.insert(0, precondition_false);
        }
    }
    // change name to verified_{fname}
    let x = &fun.sig.ident;
    fun.sig.ident = syn::Ident::new(&format!("{VERIFIED}_{x}"), x.span());
    fun.attrs.push(crate::syntax::mk_rust_attr_syn(span, "allow", quote! {non_snake_case}));

    // In erase mode, we just keep the verified function with unimplemented!()
    // since we do not need to verifying the function body and only unverified
    // function is called in erase mode.
    if erase.erase() {
        fun.block.stmts.clear();
        fun.block.stmts.push(unimplemented);
    }
    ret.push(unverified_fun);
    ret
}

/// The declaration of the `with` input `p: T` in the unverified copy. A `Ghost` or `Tracked` input
/// gets a value, since executable code can pass it on.
fn with_input_declaration(arg: &verus_syn::FnArg) -> Vec<syn::Stmt> {
    let verus_syn::FnArgKind::Typed(verus_syn::PatType { pat, ty, .. }) = &arg.kind else {
        return vec![];
    };
    let is_wrapper = |path: &verus_syn::Path, has_args: bool| {
        path.segments.last().is_some_and(|name| {
            (name.ident == "Ghost" || name.ident == "Tracked")
                && name.arguments.is_none() != has_args
        })
    };
    let declaration = if matches!(&**pat, verus_syn::Pat::TupleStruct(p) if is_wrapper(&p.path, false))
        || matches!(&**ty, verus_syn::Type::Path(p) if is_wrapper(&p.path, true))
    {
        let mut pat = (**pat).clone();
        let (x_declares, x_assigns) = syntax::rewrite_exe_pat(&mut pat);
        quote_spanned!(arg.span() => {
            let #pat: #ty = <#ty>::assume_new();
            #(#x_declares)*
            #[#VERUS_INTERNAL(proof_block)] { #(#x_assigns)* }
        })
    } else {
        quote_spanned!(arg.span() => { let #pat: #ty; })
    };
    parse2::<syn::Block>(declaration).expect("declaration of a `with` input").stmts
}
