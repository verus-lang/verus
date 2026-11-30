#![cfg_attr(
    verus_keep_ghost,
    feature(proc_macro_tracked_env),
    feature(proc_macro_expand),
    feature(proc_macro_diagnostic),
    feature(proc_macro_def_site),
    feature(proc_macro_span)
)]

use std::sync::OnceLock;
use synstructure::{decl_attribute, decl_derive};

#[macro_use]
mod syntax;
mod atomic_ghost;
mod attr_block_trait;
mod attr_rewrite;
mod calc_macro;
mod contrib;
mod enum_synthesize;
mod fndecl;
mod internal_attrs;
mod is_variant;
mod rustdoc;
mod struct_decl_inv;
mod structural;
mod syntax_trait;
mod topological_sort;

decl_derive!([Structural] => structural::derive_structural);
decl_derive!([StructuralEq] => structural::derive_structural_eq);

decl_attribute! {
    [is_variant] =>
    /// Add `is_<VARIANT>` and `get_<VARIANT>` functions to an enum
    is_variant::attribute_is_variant
}
decl_attribute! {
    [is_variant_no_deprecation_warning] =>
    /// Add `is_<VARIANT>` and `get_<VARIANT>` functions to an enum
    is_variant::attribute_is_variant_no_deprecation_warning
}

#[proc_macro_attribute]
pub fn verus_enum_synthesize(
    attr: proc_macro::TokenStream,
    input: proc_macro::TokenStream,
) -> proc_macro::TokenStream {
    internal_attrs::mark(
        &[attr.clone(), input.clone()],
        enum_synthesize::attribute_verus_enum_synthesize(&cfg_erase(), attr, input),
    )
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum EraseGhost {
    /// keep all ghost code
    Keep,
    /// erase ghost code, but leave ghost stubs
    Erase,
    /// erase all ghost code
    EraseAll,
}

impl EraseGhost {
    fn keep(&self) -> bool {
        match self {
            EraseGhost::Keep => true,
            EraseGhost::Erase | EraseGhost::EraseAll => false,
        }
    }

    fn erase(&self) -> bool {
        match self {
            EraseGhost::Keep => false,
            EraseGhost::Erase | EraseGhost::EraseAll => true,
        }
    }

    fn erase_all(&self) -> bool {
        match self {
            EraseGhost::Keep | EraseGhost::Erase => false,
            EraseGhost::EraseAll => true,
        }
    }
}

// Proc macros must reside at the root of the crate
#[proc_macro]
pub fn fndecl(input: proc_macro::TokenStream) -> proc_macro::TokenStream {
    proc_macro::TokenStream::from(fndecl::fndecl(proc_macro2::TokenStream::from(input)))
}

#[proc_macro]
pub fn verus_keep_ghost(input: proc_macro::TokenStream) -> proc_macro::TokenStream {
    internal_attrs::mark_with(input, |input| syntax::rewrite_items(input, EraseGhost::Keep, true))
}

#[proc_macro]
pub fn verus_erase_ghost(input: proc_macro::TokenStream) -> proc_macro::TokenStream {
    internal_attrs::mark_with(input, |input| syntax::rewrite_items(input, EraseGhost::Erase, true))
}

#[proc_macro]
pub fn verus(input: proc_macro::TokenStream) -> proc_macro::TokenStream {
    internal_attrs::mark_with(input, |input| syntax::rewrite_items(input, cfg_erase(), true))
}

/// Like verus!, but for use inside a (non-trait) impl
#[proc_macro]
pub fn verus_impl(input: proc_macro::TokenStream) -> proc_macro::TokenStream {
    internal_attrs::mark_with(input, |input| {
        syntax::rewrite_impl_items(input, cfg_erase(), true, false)
    })
}

/// Like verus!, but for use inside a trait impl
#[proc_macro]
pub fn verus_trait_impl(input: proc_macro::TokenStream) -> proc_macro::TokenStream {
    internal_attrs::mark_with(input, |input| {
        syntax::rewrite_impl_items(input, cfg_erase(), true, true)
    })
}

#[proc_macro]
pub fn verus_proof_expr(input: proc_macro::TokenStream) -> proc_macro::TokenStream {
    internal_attrs::mark_with(input, |input| syntax::rewrite_expr(EraseGhost::Keep, true, input))
}

#[proc_macro]
pub fn verus_exec_expr_keep_ghost(input: proc_macro::TokenStream) -> proc_macro::TokenStream {
    internal_attrs::mark_with(input, |input| {
        let erase = match cfg_erase() {
            EraseGhost::Keep => EraseGhost::Keep,
            EraseGhost::Erase | EraseGhost::EraseAll => EraseGhost::Erase,
        };
        syntax::rewrite_expr(erase, false, input)
    })
}

#[proc_macro]
pub fn verus_exec_expr_erase_ghost(input: proc_macro::TokenStream) -> proc_macro::TokenStream {
    internal_attrs::mark_with(input, |input| syntax::rewrite_expr(EraseGhost::Erase, false, input))
}

#[proc_macro]
pub fn verus_exec_expr(input: proc_macro::TokenStream) -> proc_macro::TokenStream {
    internal_attrs::mark_with(input, |input| syntax::rewrite_expr(cfg_erase(), false, input))
}

#[cfg(verus_keep_ghost)]
pub(crate) fn cfg_erase() -> EraseGhost {
    let ts: proc_macro::TokenStream = quote::quote! { ::core::cfg!(verus_keep_ghost_body) }.into();
    let ts_stubs: proc_macro::TokenStream = quote::quote! { ::core::cfg!(verus_keep_ghost) }.into();
    let (bool_ts, bool_ts_stubs) = match (ts.expand_expr(), ts_stubs.expand_expr()) {
        (Ok(name), Ok(name_stubs)) => (name.to_string(), name_stubs.to_string()),
        _ => {
            panic!("cfg_erase call failed")
        }
    };
    match (bool_ts.as_str(), bool_ts_stubs.as_str()) {
        ("true", "true" | "false") => EraseGhost::Keep,
        ("false", "true") => EraseGhost::Erase,
        ("false", "false") => EraseGhost::EraseAll,
        _ => {
            panic!("cfg_erase call failed")
        }
    }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) fn cfg_erase() -> EraseGhost {
    EraseGhost::EraseAll
}

#[derive(Clone, Copy)]
enum VstdKind {
    /// The current crate is vstd.
    IsVstd,
    /// There is no vstd (only verus_builtin). Really only used for testing.
    NoVstd,
    /// Imports the vstd crate like usual.
    Imported,
    /// Embed vstd and verus_builtin as modules, necessary for verifying the `core` library.
    IsCore,
    /// For other crates in stdlib verification that import core
    ImportedViaCore,
}

fn vstd_kind() -> VstdKind {
    static VSTD_KIND: OnceLock<VstdKind> = OnceLock::new();
    *VSTD_KIND.get_or_init(|| {
        match std::env::var("VSTD_KIND") {
            Ok(s) => {
                if &s == "IsVstd" {
                    return VstdKind::IsVstd;
                } else if &s == "NoVstd" {
                    return VstdKind::NoVstd;
                } else if &s == "Imported" {
                    return VstdKind::Imported;
                } else if &s == "IsCore" {
                    return VstdKind::IsCore;
                } else if &s == "ImportedViaCore" {
                    return VstdKind::ImportedViaCore;
                } else {
                    panic!("The environment variable VSTD_KIND was set but its value ('{:}') is invalid. Allowed values are 'IsVstd', 'NoVstd', 'Imported', 'IsCore', and 'ImportedViaCore'", s);
                }
            }
            _ => { }
        }

        // When building vstd normally through cargo, we won't get a VSTD_KIND env var,
        // but we can use CARGO_PGK_NAME instead.
        let is_vstd = std::env::var("CARGO_PKG_NAME").map_or(false, |s| s == "vstd");
        if is_vstd {
            return VstdKind::IsVstd;
        }

        // For tests, which don't go through the verus binary, we infer the mode from
        // these cfg options
        if cfg_verify_core() {
            return VstdKind::IsCore;
        }
        if cfg_no_vstd() {
            return VstdKind::NoVstd;
        }

        // If none of the above, we assume a normal build
        return VstdKind::Imported;
    })
}

#[cfg(verus_keep_ghost)]
pub(crate) fn cfg_verify_core() -> bool {
    static CFG_VERIFY_CORE: OnceLock<bool> = OnceLock::new();
    *CFG_VERIFY_CORE.get_or_init(|| {
        let ts: proc_macro::TokenStream = quote::quote! { ::core::cfg!(verus_verify_core) }.into();
        let bool_ts = match ts.expand_expr() {
            Ok(name) => name.to_string(),
            _ => {
                panic!("cfg_verify_core call failed")
            }
        };
        match bool_ts.as_str() {
            "true" => true,
            "false" => false,
            _ => {
                panic!("cfg_verify_core call failed")
            }
        }
    })
}

// Because 'expand_expr' is unstable, we need a different impl when `not(verus_keep_ghost)`.
#[cfg(not(verus_keep_ghost))]
pub(crate) fn cfg_verify_core() -> bool {
    false
}

#[cfg(verus_keep_ghost)]
fn cfg_no_vstd() -> bool {
    static CFG_VERIFY_CORE: OnceLock<bool> = OnceLock::new();
    *CFG_VERIFY_CORE.get_or_init(|| {
        let ts: proc_macro::TokenStream = quote::quote! { ::core::cfg!(verus_no_vstd) }.into();
        let bool_ts = match ts.expand_expr() {
            Ok(name) => name.to_string(),
            _ => {
                panic!("cfg_no_vstd call failed")
            }
        };
        match bool_ts.as_str() {
            "true" => true,
            "false" => false,
            _ => {
                panic!("cfg_no_vstd call failed")
            }
        }
    })
}

// Because 'expand_expr' is unstable, we need a different impl when `not(verus_keep_ghost)`.
#[cfg(not(verus_keep_ghost))]
fn cfg_no_vstd() -> bool {
    false
}

/// verus_proof_macro_exprs!(f!(exprs)) applies verus syntax to transform exprs into exprs',
/// then returns f!(exprs'),
/// where exprs is a sequence of expressions separated by ",", ";", and/or "=>".
#[proc_macro]
pub fn verus_proof_macro_exprs(input: proc_macro::TokenStream) -> proc_macro::TokenStream {
    internal_attrs::mark_with(input, |input| {
        syntax::proof_macro_exprs(EraseGhost::Keep, true, input)
    })
}

#[proc_macro]
pub fn verus_exec_macro_exprs(input: proc_macro::TokenStream) -> proc_macro::TokenStream {
    internal_attrs::mark_with(input, |input| syntax::proof_macro_exprs(cfg_erase(), false, input))
}

// This is for expanding the body of an open_*_invariant in exec mode
#[proc_macro]
pub fn verus_exec_inv_macro_exprs(input: proc_macro::TokenStream) -> proc_macro::TokenStream {
    // We pass `treat_elements_as_ghost: false` to treat all elements besides
    // the third ($eexpr) as ghost.
    internal_attrs::mark_with(input, |input| {
        syntax::inv_au_macro_exprs(cfg_erase(), false, 1, input)
    })
}

// This is for expanding the body of an open_*_invariant in `proof` mode
#[proc_macro]
pub fn verus_ghost_inv_macro_exprs(input: proc_macro::TokenStream) -> proc_macro::TokenStream {
    // We pass `treat_elements_as_ghost: true` to treat all elements as ghost.
    internal_attrs::mark_with(input, |input| {
        syntax::inv_au_macro_exprs(cfg_erase(), true, 1, input)
    })
}

#[proc_macro]
pub fn verus_exec_open_au_macro_exprs(input: proc_macro::TokenStream) -> proc_macro::TokenStream {
    internal_attrs::mark_with(input, |input| {
        syntax::inv_au_macro_exprs(cfg_erase(), false, 0, input)
    })
}

#[proc_macro]
pub fn verus_ghost_open_au_macro_exprs(input: proc_macro::TokenStream) -> proc_macro::TokenStream {
    internal_attrs::mark_with(input, |input| {
        syntax::inv_au_macro_exprs(cfg_erase(), true, 0, input)
    })
}

/// `verus_proof_macro_explicit_exprs!(f!(tts))` applies verus syntax to transform `tts` into
/// `tts'`, then returns `f!(tts')`, only applying the transform to any of the exprs within it that
/// are explicitly prefixed with `@@`, leaving the rest as-is. Contrast this to
/// [`verus_proof_macro_exprs`] which is likely what you want to try first to see if it satisfies
/// your needs.
#[proc_macro]
pub fn verus_proof_macro_explicit_exprs(input: proc_macro::TokenStream) -> proc_macro::TokenStream {
    internal_attrs::mark_with(input, |input| {
        syntax::proof_macro_explicit_exprs(EraseGhost::Keep, true, input)
    })
}

#[proc_macro]
pub fn struct_with_invariants(input: proc_macro::TokenStream) -> proc_macro::TokenStream {
    struct_decl_inv::struct_decl_inv(input)
}

#[proc_macro]
pub fn atomic_with_ghost_helper(input: proc_macro::TokenStream) -> proc_macro::TokenStream {
    internal_attrs::mark_with(input, atomic_ghost::atomic_ghost)
}

#[proc_macro]
pub fn calc_proc_macro(input: proc_macro::TokenStream) -> proc_macro::TokenStream {
    internal_attrs::mark_with(input, calc_macro::calc_macro)
}

/*** Verus small macro definition for executable items ***/

// If no #[verus_verify] on the item, it is verifier::external by default.
// When compiling code with verus:
// #[verus_verify] annotates the item with verus::internal(verify)
// #[verus_verify(external_body)] annotates the item with verifier::external_body
// When compiling code with standard rust tool, the item has no verifier annotation.
#[proc_macro_attribute]
pub fn verus_verify(
    args: proc_macro::TokenStream,
    input: proc_macro::TokenStream,
) -> proc_macro::TokenStream {
    internal_attrs::mark(
        &[args.clone(), input.clone()],
        attr_rewrite::rewrite_verus_attribute(&cfg_erase(), args, input),
    )
}

#[proc_macro_attribute]
pub fn verus_spec(
    attr: proc_macro::TokenStream,
    input: proc_macro::TokenStream,
) -> proc_macro::TokenStream {
    internal_attrs::mark(
        &[attr.clone(), input.clone()],
        attr_rewrite::rewrite_verus_spec(cfg_erase(), attr.into(), input.into()).into(),
    )
}

/// proof_with add ghost input/output to the next function call.
/// In stable rust, we cannot add attribute-based macro to expr/statement.
/// Using proof_with! to tell #[verus_spec] to add ghost input/output.
/// Using proof_with outside of #[verus_spec] does not have any side effects.
#[proc_macro]
pub fn proof_with(_: proc_macro::TokenStream) -> proc_macro::TokenStream {
    proc_macro::TokenStream::new()
}

/// Add a verus proof block.
#[proc_macro]
pub fn proof(input: proc_macro::TokenStream) -> proc_macro::TokenStream {
    internal_attrs::mark_with(input, |input| {
        attr_rewrite::proof_rewrite(cfg_erase(), input.into()).into()
    })
}

/// proof_decl add extra stmts that are used only
/// for verification.
/// For example, declare a ghost/tracked variable.
/// To avoid confusion, let stmts without ghost/tracked is not supported.
/// Non-local stmts other than statement macros are treated similar to those in proof!
/// Statement macros are not supported; invoke declaration macros in the surrounding
/// scope or use proof! for proof statements.
#[proc_macro]
pub fn proof_decl(input: proc_macro::TokenStream) -> proc_macro::TokenStream {
    let erase = cfg_erase();
    if erase.keep() {
        internal_attrs::mark_with(input, |input| syntax::rewrite_proof_decl(erase, input.into()))
    } else {
        proc_macro::TokenStream::new()
    }
}

/*** End of verus small macro definition for executable items ***/

/*** Start of contrib proc macros
(unfortunately, proc macros must reside at the root of the crate)

To add a contrib proc macro, complete the following steps:
- Add a file in builtin_macros/src/contrib/ that contains the bulk of the macro implementation
  (example: builtin_macros/src/contrib/auto_spec.rs)
- Declare the file as a submodule of builtin_macros::contrib by adding "pub mod ..." to the top of
  builtin_macros/src/contrib/mod.rs (example: `pub mod auto_spec;`)
- Add a short macro declaration below, calling into your file in builtin_macros/src/contrib
  for any complex work (i.e. the macro declaration below should have a body of at most a few lines)
- Add a "pub use" to vstd/contrib/mod.rs (example: `pub use verus_builtin_macros::auto_spec;`)

If your macro needs to manipulate function signatures or function bodies,
it's generally cleaner to write this manipulation on the verus_syn representation of the function
before it is transformed by `verus!`, rather than trying to manipulate the more complicated output
of `verus!`.  To work with the verus_syn representation, complete this additional step:
- In builtin_macros/src/contrib/mod.rs,
  edit contrib_preprocess_item and/or contrib_preprocess_impl_item to match on your macro name and
  call into your code that processes the verus_syn item or impl_item.  Example:
  `"auto_spec" => auto_spec::auto_spec_item(item, tokens, new_items),`.
  Your code can then edit the item/impl_item in place.
  It can also optionally emit new items/impl_items by adding them to new_items.
***/

/// This macro takes an expresion of the form:
/// `set_build!{ elem_expr: optional_typ | x1: typ1 in ..., ..., xn: typn in ..., cond1, ..., condm }`
/// or just:
/// `set_build!{ x: typ in ..., cond1, ..., condm }`
/// where each `xk: typk in ...` has one of the following forms:
/// - `xk: typk` for finite types (implementing FiniteFull)
/// - `xk: typk in expr`, where expr has type Set<typk>
/// - `xk: typk in lo..hi`, where lo and hi have type typk, where typk implements FiniteRange
/// - `xk: typk in lo..=hi`, where lo and hi have type typk, where typk implements FiniteRange
/// and each condk is a boolean expression.
/// From this, the setbuild macro uses map_by, map_flatten_by, filter, etc. to build a set of
/// elements specified by elem_expr.
///
/// (Note: to see the code generated by set_build, use set_build_debug,
/// which is like set_build, but also prints the generated builder to stderr as a side effect.)
///
/// Important restriction: by default, the elem_expr must be a variable, tuple, or datatype such
/// that all of the variables x1, ..., xn can be easily found with nothing more that tuple/datatype
/// field accesses.  In exchange for this restriction, set_build guarantees not to introduce
/// any extra existential quantifiers into to constructed set.  This makes it easy for proofs
/// to use sets constructed with set_build, when compared to other forms of Set construction
/// (like Set::map or Set::flatten) that do introduce existential quantifiers.
/// To override this default and remove this restriction, you can mark one or more variables as
/// `exists x: typ` rather than just `x: typ`, and set_build will use map/flatten for these
/// variables. This will, however, make proofs about the constructed set more difficult.
///
/// ## Example: finite types
/// ```
/// proof fn test() {
///     use vstd::contrib::set_build;
///
///     let s: Set<u8> = set_build!{ x: u8 };
///     assert(s.finite());
///     assert(forall|u: u8| s.contains(u));
/// }
/// ```
/// This generates the set `Set::<u8>::from_finite_type(|x: u8| true)`.
///
/// ## Example: filtering
/// ```
/// let s: Set<u8> = set_build!{ x: u8, x < 100 };
/// assert(forall|u: u8| s.contains(u) <==> u < 100);
/// ```
/// This generates the set `Set::<u8>::from_finite_type(|x: u8| true).filter(|x: u8| (x < 100))`.
///
/// ## Example: ranges
/// ```
/// let s: Set<u8> = set_build!{ x: u8 in 10..20 };
/// assert(forall|u: u8| s.contains(u) <==> 10 <= u < 20);
/// ```
/// This generates the set `Set::<u8>::range(10, 20)`.
///
/// ## Example: tuples, mapping, and "exists"
/// ```
/// let s1: Set<(u8, u8)> = set_build!{ (x, x): (u8, u8) | exists x: u8, x < 100 };
/// let s2: Set<(u8, u8)> = set_build!{ (x, x): (u8, u8) | x: u8, x < 100 };
/// ```
/// Here, s1 generates a set based on `filter` and `map`:
/// ```
/// Set::<u8>::from_finite_type(|x: u8| true)
///     .filter(|x: u8| (x < 100))
///     .map(|x: u8| ((x, x)))
/// ```
/// while s2 generates the same set, but uses `map_by` rather than `map`:
/// ```
/// Set::<u8>::from_finite_type(|x: u8| true)
///     .filter(|x: u8| (x < 100))
///     .map_by(|x: u8| ((x, x)), |__VERUS_x: (u8, u8)| (__VERUS_x.0))
/// ```
/// Although s1 looks simpler, it is harder to work with in proofs.
/// For example, an obvious assertion about s1 fails, while succeeding for s2:
/// ```
/// assert(forall|p: (u8, u8)| s1.contains(p) <==> p.0 == p.1 && p.0 < 100); // FAILS
/// assert(forall|p: (u8, u8)| s2.contains(p) <==> p.0 == p.1 && p.0 < 100);
/// ```
/// Nevertheless, s1 and s2 are equal to each other.
/// In fact one way to prove the assertion above about s1 is to first use `=~=` to establish
/// that s1 and s2 are equal:
/// ```
/// assert(s1 =~= s2);
/// assert(forall|p: (u8, u8)| s1.contains(p) <==> p.0 == p.1 && p.0 < 100);
/// ```
///
/// ## Example: datatypes
/// ```
/// struct Address {
///     page: int,
///     offset: int,
/// }
///
/// proof fn test() {
///     use vstd::contrib::set_build;
///
///     let s: Set<Address> = set_build!{
///         Address { page, offset }: Address |
///         page: int in 10..20,
///         offset: int in 0..4096,
///     };
///     assert(s.finite());
///     assert(s.contains(Address { page: 15, offset: 1024 }));
///     assert(!s.contains(Address { page: 5, offset: 1024 }));
/// }
/// ```
/// This generates:
/// ```
/// Set::<int>::range(10, 20)
///     .map_flatten_by(
///         |__VERUS_x: int| {
///             let page = __VERUS_x;
///             Set::<int>::range(0, 4096)
///                 .map_by(
///                     |offset: int| (Address { page, offset }),
///                     |__VERUS_x: Address| (__VERUS_x.offset),
///                 )
///         },
///         |__VERUS_x: Address| __VERUS_x.page,
///     )
/// ```
///
/// ## Example: complex expressions
/// ```
/// let s = set_build!{ (x, y, y - x): (int, int, int) | x: int in 10..20, y: int in x..20, x + y != 25 };
/// assert(s.contains((12, 14, 2)));
/// assert(!s.contains((14, 12, 2))); // because y = 12 is not in 14..20
/// assert(s.contains((10, 13, 3)));
/// assert(s.contains((10, 14, 4)));
/// assert(!s.contains((10, 15, 5))); // because of x + y != 25
/// assert(s.contains((10, 16, 6)));
/// ```
/// From this, set_build generates:
/// ```
/// Set::<int>::range(10, 20)
///     .map_flatten_by(
///         |__VERUS_x: int| {
///             let x = __VERUS_x;
///             Set::<int>::range(x, 20)
///                 .filter(|y: int| (x + y != 25))
///                 .map_by(
///                     |y: int| ((x, y, y - x)),
///                     |__VERUS_x: (int, int, int)| (__VERUS_x.1),
///                 )
///         },
///         |__VERUS_x: (int, int, int)| __VERUS_x.0,
///     )
/// ```
#[proc_macro]
pub fn set_build(input: proc_macro::TokenStream) -> proc_macro::TokenStream {
    contrib::set_build::set_build(input, false)
}

/// Same as set_build, but prints the generated set builder to stderr
#[proc_macro]
pub fn set_build_debug(input: proc_macro::TokenStream) -> proc_macro::TokenStream {
    contrib::set_build::set_build(input, true)
}

/// This copies the body of an exec function into a "returns" clause,
/// so that the exec function will be also usable as a spec function.
/// For example,
///   `#[vstd::contrib::auto_spec] fn f(u: u8) -> u8 { u / 2 }`
/// becomes:
///   `#[verifier::allow_in_spec] fn f(u: u8) -> u8 returns (u / 2) { u / 2 }`
/// The macro performs some limited fixups, such as removing proof blocks
/// and turning +, -, and * into add, sub, mul.
/// However, only a few such fixups are currently implemented and not all exec bodies
/// will be usable as return clauses, so this macro will not work on all exec functions.
#[proc_macro_attribute]
pub fn auto_spec(
    _args: proc_macro::TokenStream,
    input: proc_macro::TokenStream,
) -> proc_macro::TokenStream {
    // All the work is done in the preprocesssing; this just double-checks name resolution
    input
}

/// Automatically compiles spec items to exec items, with proofs of functional correctness.
///
/// This macro takes a list of spec items, and generates a corresponding list of exec items:
/// - For every struct/enum `A`, we generate `ExecA`, which implements `DeepView<V = A>`
/// - For every spec function `spec fn f(T) -> U`, we generate
///   ```rust,ignore
///   fn exec_f(a: exec(T)) -> (r: exec(U))
///   ensures r.deep_view() == f(a.deep_view()) { ... }
///   ```
///   where `exec(T)` maps a subset of supported spec types to exec types, including
///   `Seq` (translated to `Vec`) and `Option`.
///
/// Below is a non-exhaustive list of supported spec expressions. Items marked with a \* utilize unverified translations from spec to exec code internally.
///   - Basic arithmetic operations
///   - Logical operators (&&, ||, &&&, |||, not, ==>)
///   - If, match and "matches"
///   - Field expressions
///   - Bounded quantifiers of the form `forall |i: <type>| <lower> <op> i <op> <upper> ==> <expr>` and `exists |i: <type>| <lower> <op> i <op> <upper> && <expr>`, where:
///     - `<op>` is either `<=` or `<`
///     - `<type>` is a Rust primitive integer (`i<N>`, `isize`, `u<N>`, `usize`)
///   - `SpecString` (an alias to `Seq<char>` to syntactically indicate that we want `String`/`&str`), equality\*, indexing, len, string literals
///   - `Option<T>` with these functions:
///     - equality, `unwrap`
///   - `Seq<T>` (compiled to `Vec<T>` or `&[T]` depending on the context), `seq!` literals, and these `Seq` functions:
///     - equality\*, `len`, indexing, `subrange`\*, `add`\*, `push`\*, `update`\*, `empty`, `to_multiset`\*, `drop_first`\*, `drop_last`\*, `take`\*, `skip`\*, `first`, `last`, `is_suffix_of`\*, `is_prefix_of`\*, `contains`\*, `index_of`\*, `index_of_first`\*, `index_of_last`\*
///   - `Map<K, V>` (compiled to `HashMap<K, V>`), and these `Map` functions:
///     - equality\*, `len`\*, indexing\*, `empty`, `dom`\*, `insert`\*, `remove`\*, `get`\*
///     - Note: indexing is only supported on `Map<K, V>` where `K` is a primitive type (e.g. `usize`); for other types `K`, use `get` instead.
///   - `Set<T>` (compiled to `HashSet<T>`), and these `Set` functions:
///     - equality\*, `len`\*, `empty`, `contains`\*, `insert`\*, `remove`\*, `union`\*, `intersect`\*, `difference`\*
///   - `Multiset<T>` (compiled to `ExecMultiset<T>`, a type implemented in `vstd::contrib::exec_spec` whose internal representation is a `HashMap`), and these `Multiset` functions:
///     - equality\*, `len`\*, `count`\*, `empty`\*, `singleton`\*, `add`\*, `sub`\*
///   - User-defined structs and enums. These types should be defined within the macro using spec-compatible types for the fields (e.g. `Seq`). Such types are then compiled to their `Exec-` versions, which use the exec versions of each field's type (e.g. `Vec`/slice).
///   - Primitive integer/boolean types (`i<N>`, `isize`, `u<N>`, `usize`, `char`, etc.). Note that `int` and `nat` cannot be used in `exec_spec_verified!`.
#[proc_macro]
pub fn exec_spec_verified(input: proc_macro::TokenStream) -> proc_macro::TokenStream {
    contrib::exec_spec::exec_spec(input, false)
}

/// Automatically compiles spec items to exec items, but without proofs of functional correctness.
/// This means that,iIn contrast to `exec_spec_verified!`, all specifications on compiled executable code generated by `exec_spec_unverified!` are trusted.
///
/// Supports all of the features supported by `exec_spec_verified!`, as well as these additional features:
///   - More general bounded quantifiers. Quantifier expressions must match this form: `forall |x1: <type1>, x2: <type2>, ..., xN: <typeN>| <guard1> && <guard2> && ... && <guardN> ==> <body>` or `exists |x1: <type1>, x2: <type2>, ..., xN: <typeN>| <guard1> && <guard2> && ... && <guardN> && <body>`, where:
///     - `<guardI>` is of the form: `<lowerI> <op> xI <op> <upperI>`, where:
///         - `<op>` is either `<=` or `<`
///         - `<lowerI>` and `<upperI>` can mention `xJ` for all `J < I`
///     - `<typeI>` is a Rust primitive integer (`i<N>`, `isize`, `u<N>`, `usize`) or `char`. Note that `char` is not supported by quantifiers in `exec_spec_verified!`.
#[proc_macro]
pub fn exec_spec_unverified(input: proc_macro::TokenStream) -> proc_macro::TokenStream {
    contrib::exec_spec::exec_spec(input, true)
}

/// Automate generating spec types and their View/DeepView implementations
/// https://github.com/verus-lang/verus/pull/1798
#[proc_macro_attribute]
pub fn make_spec_type(
    attr: proc_macro::TokenStream,
    input: proc_macro::TokenStream,
) -> proc_macro::TokenStream {
    contrib::spec_derive::make_spec_type(attr, input)
}

#[proc_macro_attribute]
pub fn self_view(
    attr: proc_macro::TokenStream,
    input: proc_macro::TokenStream,
) -> proc_macro::TokenStream {
    contrib::spec_derive::self_view(attr, input)
}

#[proc_macro]
pub fn exec_spec_type(input: proc_macro::TokenStream) -> proc_macro::TokenStream {
    contrib::exec_spec::exec_spec_type(input)
}

/*** End of contrib macros ***/
