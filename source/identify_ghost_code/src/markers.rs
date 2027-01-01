//! The `#[verus::internal(..)]` markers that the Verus macros put on ghost code

use rustc_ast::tokenstream::TokenTree;
use rustc_hir::Attribute;

/// A marker `#[verus::internal(<name>)]` on an item, `let` statement or expression
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Marker {
    /// On a ghost block, such as `proof { .. }`
    ProofBlock,
    /// On spec functions, consts and statics, and on the `let`s of spec variables
    Spec,
    /// On proof functions and consts, and on the `let`s of tracked variables, also those that open
    /// vstd's invariant and atomic-update blocks
    Proof,
    /// On the `let`s of a `let tracked` pattern's variables, whose modes the mode checker infers
    InferMode,
    /// On a `Ghost(e)` or `Tracked(e)` call, and on the value of vstd's atomic-update blocks
    GhostWrapper,
    /// On the call of a contract header or loop specification builtin
    HeaderCall,
    /// On the extra `atomically(..)` argument of an atomic call
    AtomicCallArgument,
    /// On the `open_invariant_end(..)` call that closes a vstd invariant block
    GhostCall,
    /// On vstd's atomic-update block and its result. These are exec code, but only ghost code
    /// determines their type, so the type check may leave it unresolved.
    GhostDeterminedType,
    /// On the const with the checks of a `global size_of` or `global layout` directive
    SizeOf,
    /// On the function that the macros generate for an `assume_specification`
    ExternalFnSpecification,
    /// On the function that the macros generate for a `reveal`
    RevealFn,
    /// On the method that the macros generate for the specification of a trait method
    TraitMethodSpec,
}

impl Marker {
    /// The name in `#[verus::internal(<name>)]`
    pub fn name(self) -> &'static str {
        match self {
            Marker::ProofBlock => "proof_block",
            Marker::Spec => "spec",
            Marker::Proof => "proof",
            Marker::InferMode => "infer_mode",
            Marker::GhostWrapper => "ghost_wrapper",
            Marker::HeaderCall => "header_call",
            Marker::AtomicCallArgument => "atomic_call_argument",
            Marker::GhostCall => "ghost_call",
            Marker::GhostDeterminedType => "ghost_determined_type",
            Marker::SizeOf => "size_of",
            Marker::ExternalFnSpecification => "external_fn_specification",
            Marker::RevealFn => "reveal_fn",
            Marker::TraitMethodSpec => "trait_method_spec",
        }
    }
}

/// The path segments and arguments of a tool attribute
fn tool_attribute(attr: &Attribute) -> Option<(&str, &str, &rustc_hir::attrs::AttrArgs)> {
    let Attribute::Unparsed(item) = attr else { return None };
    let [tool, name] = &*item.path.segments else { return None };
    Some((tool.as_str(), name.as_str(), &item.args))
}

/// Whether `attrs` have `marker`, also with arguments, as in `#[verus::internal(spec(checked))]`.
/// Hand-written attributes such as `#[verifier::tracked_block]` do not count.
pub fn has_marker(attrs: &[Attribute], marker: Marker) -> bool {
    attrs.iter().filter_map(tool_attribute).any(|attribute| {
        let ("verus", "internal", rustc_hir::attrs::AttrArgs::Delimited(args)) = attribute else {
            return false;
        };
        matches!(args.tokens.iter().next(), Some(TokenTree::Token(token, _))
            if token.ident().is_some_and(|(ident, _)| ident.name.as_str() == marker.name()))
    })
}
