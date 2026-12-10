//! Runs the [Verus SpecCheck](https://github.com/verus-lang/verus-spec-check) engine over the
//! labeled items in vstd, for vstd's Verus SpecCheck tests (`source/vstd_spec_check/test`)
//!
//! A verus-spec-check project gets the engine by patching in a fork of
//! `verus_builtin_macros`. vstd can't do that, since it uses the in-tree macros crate, and the
//! in-tree macros crate can't depend on the engine without pulling it into every Verus build.
//! So with its `spec-check` feature, `verus!` hands each labeled item list in vstd to
//! [`vcheck_preprocess!`] (reached through `vstd::contrib::spec_check`) instead.
//!
//! The engine writes the paths a standalone verus-spec-check project would use, so this crate
//! points them into vstd itself:
//!
//! - `::verus_spec_check_vstd_ext` becomes `crate::contrib::spec_check`, since the real crate
//!   re-exports the published vstd's `contrib::exec_spec`, whose types and traits are distinct
//!   from this vstd's. The exception is the tracked-permission support (`resource`,
//!   `exec_mem_contents_from_option`), which works across the two, so it stays pointed at the
//!   real crate (a dependency of `source/vstd_spec_check/test`);
//! - the engine's macros `::verus_spec_check::verus_spec_check_{un,}verified` become this
//!   crate's [`verus_spec_check_unverified!`] / [`verus_spec_check_verified!`], again
//!   through `crate::contrib::spec_check`;
//! - everything else under `::verus_spec_check` is the verus-spec-check runtime crate, which
//!   vstd depends on under that name

use proc_macro2::{Group, Ident, Punct, Spacing, Span, TokenStream, TokenTree};
use quote::quote;
use verus_syn::parse::{Parse, ParseStream};

struct Items(Vec<verus_syn::Item>);

impl Parse for Items {
    fn parse(input: ParseStream) -> verus_syn::Result<Self> {
        let mut items = Vec::new();
        while !input.is_empty() {
            items.push(input.parse()?);
        }
        Ok(Items(items))
    }
}

/// Runs the engine's preprocessing pass (which folds `#[vcheck]`-labeled items into
/// `verus_spec_check_unverified!` blocks) over a `verus!` item list, then hands the result
/// back to `verus!` via `verus_spec_check_resume!`.
#[proc_macro]
pub fn vcheck_preprocess(input: proc_macro::TokenStream) -> proc_macro::TokenStream {
    let input = verus_syn::rejoin_tokens(input.into());
    let mut items = match verus_syn::parse2::<Items>(input) {
        Ok(Items(items)) => items,
        Err(err) => return err.to_compile_error().into(),
    };
    verus_spec_check_engine::vcheck_provide_preprocess(&mut items);
    to_vstd_paths(quote! {
        ::verus_builtin_macros::verus_spec_check_resume! { #(#items)* }
    })
    .into()
}

/// The engine's `verus_spec_check_unverified!`, with its output pointed into vstd.
#[proc_macro]
pub fn verus_spec_check_unverified(input: proc_macro::TokenStream) -> proc_macro::TokenStream {
    to_vstd_paths(verus_spec_check_engine::expand_verus_spec_check(input.into(), false)).into()
}

/// The engine's `verus_spec_check_verified!`, with its output pointed into vstd.
#[proc_macro]
pub fn verus_spec_check_verified(input: proc_macro::TokenStream) -> proc_macro::TokenStream {
    to_vstd_paths(verus_spec_check_engine::expand_verus_spec_check(input.into(), true)).into()
}

const ENGINE_MACROS: &[&str] = &["verus_spec_check_unverified", "verus_spec_check_verified"];

/// Items the harnesses take from the real `verus_spec_check_vstd_ext` (a test dependency)
const VSTD_EXT_ITEMS: &[&str] = &["resource", "exec_mem_contents_from_option"];

/// Rewrites the engine's paths for use inside vstd (see the crate docs!)
///
/// Matches `::verus_spec_check_vstd_ext` / `::verus_spec_check` wherever they occur, without
/// looking at the preceding token. Both are crate names, so they only ever start a path, and
/// a leading `::` can follow almost anything (`->`, `=>`, `>`, `ensures`, ...), so trying to
/// tell a leading `::` from a continuation `a::b` only loses matches.
fn to_vstd_paths(tokens: TokenStream) -> TokenStream {
    let tokens: Vec<TokenTree> = tokens.into_iter().collect();
    let mut out: Vec<TokenTree> = Vec::with_capacity(tokens.len());
    let mut i = 0;
    while i < tokens.len() {
        if let Some(root) = path_root(&tokens, i) {
            let next_is = |names: &[&str]| {
                path_root(&tokens, i + 3).is_some_and(|next| names.iter().any(|n| next == *n))
            };
            let replace = (root == "verus_spec_check_vstd_ext" && !next_is(VSTD_EXT_ITEMS))
                || (root == "verus_spec_check" && next_is(ENGINE_MACROS));
            if replace {
                out.extend(bridge_module(root.span()));
                i += 3;
                continue;
            }
        }
        out.push(match &tokens[i] {
            TokenTree::Group(g) => {
                let mut group = Group::new(g.delimiter(), to_vstd_paths(g.stream()));
                group.set_span(g.span());
                TokenTree::Group(group)
            }
            other => other.clone(),
        });
        i += 1;
    }
    out.into_iter().collect()
}

/// If `tokens[i..]` starts with `:: ident`, returns `ident`.
fn path_root(tokens: &[TokenTree], i: usize) -> Option<&Ident> {
    match (tokens.get(i), tokens.get(i + 1), tokens.get(i + 2)) {
        (Some(TokenTree::Punct(a)), Some(TokenTree::Punct(b)), Some(TokenTree::Ident(id)))
            if a.as_char() == ':' && a.spacing() == Spacing::Joint && b.as_char() == ':' =>
        {
            Some(id)
        }
        _ => None,
    }
}

/// `crate::contrib::spec_check`, vstd's stand-in for `verus_spec_check_vstd_ext`
fn bridge_module(span: Span) -> Vec<TokenTree> {
    let mut tokens = Vec::new();
    for (n, segment) in ["crate", "contrib", "spec_check"].into_iter().enumerate() {
        if n > 0 {
            tokens.push(punct(':', Spacing::Joint, span));
            tokens.push(punct(':', Spacing::Alone, span));
        }
        tokens.push(TokenTree::Ident(Ident::new(segment, span)));
    }
    tokens
}

fn punct(ch: char, spacing: Spacing, span: Span) -> TokenTree {
    let mut punct = Punct::new(ch, spacing);
    punct.set_span(span);
    TokenTree::Punct(punct)
}

#[cfg(test)]
mod tests {
    use super::to_vstd_paths;
    use quote::quote;

    fn rewrite(tokens: proc_macro2::TokenStream) -> String {
        to_vstd_paths(tokens).to_string()
    }

    #[test]
    fn leading_paths_after_any_token() {
        let cases = [
            (
                quote! { fn f() -> ::verus_spec_check_vstd_ext::X {} },
                quote! { fn f() -> crate::contrib::spec_check::X {} },
            ),
            (
                quote! { match x { _ => ::verus_spec_check_vstd_ext::f() } },
                quote! { match x { _ => crate::contrib::spec_check::f() } },
            ),
            (
                quote! { a > ::verus_spec_check_vstd_ext::f() },
                quote! { a > crate::contrib::spec_check::f() },
            ),
            (
                quote! { ensures ::verus_spec_check_vstd_ext::f(r) },
                quote! { ensures crate::contrib::spec_check::f(r) },
            ),
            (
                quote! { fn f(x: ::verus_spec_check_vstd_ext::exec_spec_type!(ref T)) },
                quote! { fn f(x: crate::contrib::spec_check::exec_spec_type!(ref T)) },
            ),
            (
                quote! { use ::verus_spec_check_vstd_ext::*; },
                quote! { use crate::contrib::spec_check::*; },
            ),
        ];
        for (input, expected) in cases {
            assert_eq!(rewrite(input), expected.to_string());
        }
    }

    #[test]
    fn engine_macros_only() {
        assert_eq!(
            rewrite(quote! { ::verus_spec_check::verus_spec_check_unverified! { x } }),
            quote! { crate::contrib::spec_check::verus_spec_check_unverified! { x } }.to_string(),
        );
        let runtime = quote! { fn f() -> ::verus_spec_check::cov_fuzz::CovFuzzRunStats {} };
        assert_eq!(rewrite(runtime.clone()), runtime.to_string());
    }

    #[test]
    fn real_vstd_ext_items_kept() {
        let kept = quote! {
            let g = ::verus_spec_check_vstd_ext::resource::VcheckDynResourceGuard::materialize(
                ::verus_spec_check_vstd_ext::exec_mem_contents_from_option(x),
            );
        };
        assert_eq!(rewrite(kept.clone()), kept.to_string());
    }

    #[test]
    fn nested_groups() {
        assert_eq!(
            rewrite(quote! { { (Vec::<::verus_spec_check_vstd_ext::T>::new()) } }),
            quote! { { (Vec::<crate::contrib::spec_check::T>::new()) } }.to_string(),
        );
    }
}
