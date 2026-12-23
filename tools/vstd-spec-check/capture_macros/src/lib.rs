//! A stand-in for `verus!` that turns its input into a string constant, so that
//! `rustc -Zunpretty=expanded` prints the `verus!` blocks of a vstd module after its
//! `macro_rules!` macros have been expanded (see `../vstd_spec_check.py`).

extern crate proc_macro;
use proc_macro::{Literal, TokenStream, TokenTree};

/// `verus! { .. }` becomes `const _: &str = "..";`, holding the tokens of the block
#[proc_macro]
pub fn verus(input: TokenStream) -> TokenStream {
    let lit = TokenTree::Literal(Literal::string(&input.to_string()));
    let mut out: TokenStream = "const _: &str = ".parse().unwrap();
    out.extend([lit]);
    out.extend(";".parse::<TokenStream>().unwrap());
    out
}
