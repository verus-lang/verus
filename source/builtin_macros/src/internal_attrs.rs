//! rust_verify only accepts `#[verus::internal(...)]` attributes whose path span has the
//! syntax context of a Verus macro expansion (see `check_no_hand_written_internal_attrs`).
//! Generated attributes often reuse user spans via `quote_spanned!`, which carry the user's
//! context, so every generated `verus::internal` path must be built with `expansion_span`,
//! either through `mk_verus_attr` or by interpolating `VERUS_INTERNAL` in a quote:
//!
//! ```ignore
//! quote_spanned!(span => #[#VERUS_INTERNAL(spec)] ...)
//! ```

use proc_macro2::{Ident, Punct, Spacing, Span, TokenStream};
use quote::{ToTokens, TokenStreamExt};

/// Keep `span`'s location, but take the syntax context of the current macro expansion.
/// rustc computes `Span::call_site()` once per expansion by applying a transparent mark for
/// that expansion (`ExtCtxt::with_call_site_ctxt`), and `resolved_at` copies the context
/// (`span.with_ctxt(at.ctxt())`), so the result's `outer_expn_data()` is this macro.
pub(crate) fn expansion_span(span: Span) -> Span {
    span.resolved_at(Span::call_site())
}

/// The path `verus::internal` with the expansion's context, for interpolating as
/// `#[#VERUS_INTERNAL(...)]` in `quote_spanned!` (see the module documentation).
///
/// quote can only interpolate names, so this is a constant rather than a function of the
/// quote's span. The path is therefore located at the macro call site; the rest of the
/// attribute (`#`, brackets, arguments) keeps the quote's span, so diagnostics that point
/// at the attribute are unaffected. `mk_verus_attr` keeps the precise location.
pub(crate) const VERUS_INTERNAL: VerusInternalPath = VerusInternalPath;

#[derive(Clone, Copy)]
pub(crate) struct VerusInternalPath;

impl ToTokens for VerusInternalPath {
    fn to_tokens(&self, tokens: &mut TokenStream) {
        let span = Span::call_site();
        let mut colon1 = Punct::new(':', Spacing::Joint);
        colon1.set_span(span);
        let mut colon2 = Punct::new(':', Spacing::Alone);
        colon2.set_span(span);
        tokens.append(Ident::new("verus", span));
        tokens.append(colon1);
        tokens.append(colon2);
        tokens.append(Ident::new("internal", span));
    }
}
