use crate::util::{err_span, err_span_bare, vir_err_span_str};
use rustc_ast::token::{LitKind, TokenKind};
use rustc_ast::tokenstream::{TokenStream, TokenTree};
use rustc_hir::Attribute;
use rustc_hir::attrs::AttrArgs;
use rustc_hir::attrs::AttributeKind;
use rustc_span::Span;
use vir::ast::{AcceptRecursiveType, Mode, TriggerAnnotation, VirErr, VirErrAs};
use vir::messages::WarningAllow;

/// The syntax tree of an attribute.
///
/// For example, `#[trigger(42)]` would be encoded as follows:
/// `Fun(span, "trigger", [Lit(LitKind::Integer, "42")])`
#[derive(Debug)]
enum AttrTree {
    /// Similar to a function call, e.g. `trigger(42)`
    Fun(Span, String, Option<Box<[AttrTree]>>),
    /// A literal, e.g. `42`, `42.0`, `"forty-two"`, etc.
    Lit(LitKind, String),
    /// A path with at least one "::" (Vec length is always >= 2)
    /// (Usually, any attribute accepting PathSegments should also accept Fun(_, segment, None)
    /// for the case of a path with only one segment, unless the path must be >= 2 segments)
    PathSegments(Vec<String>),
    //Eq(Span, String, String), // TODO(main_new)
}

fn token_stream_to_trees(span: Span, stream: &TokenStream) -> Result<Box<[AttrTree]>, ()> {
    let mut token_trees: Vec<&TokenTree> = Vec::new();
    for x in stream.iter() {
        // TODO(1.83) trees?
        token_trees.push(x);
    }
    let mut i = 0;
    let mut trees: Vec<AttrTree> = Vec::new();
    while i < token_trees.len() {
        let TokenTree::Token(token, _spacing) = &token_trees[i] else {
            return Err(());
        };
        match token.kind {
            TokenKind::Literal(lit) => {
                let text = lit.symbol.as_str().to_string();
                trees.push(AttrTree::Lit(lit.kind, text));
            }
            TokenKind::Ident(symbol, _) => {
                let name = symbol.as_str().to_string();
                match &token_trees.get(i + 1) {
                    Some(TokenTree::Delimited(_, _, _, token_stream)) => {
                        i += 1;
                        let fargs = Some(token_stream_to_trees(span, token_stream)?);
                        trees.push(AttrTree::Fun(span, name, fargs));
                    }
                    Some(TokenTree::Token(token, _spacing)) if token.kind == TokenKind::PathSep => {
                        let mut segments: Vec<String> = vec![name];
                        loop {
                            match &token_trees.get(i + 1) {
                                Some(TokenTree::Token(token, _spacing))
                                    if token.kind == TokenKind::PathSep =>
                                {
                                    match &token_trees.get(i + 2) {
                                        Some(TokenTree::Token(token, _spacing)) => match token.kind
                                        {
                                            TokenKind::Ident(symbol, _) => {
                                                i += 2;
                                                segments.push(symbol.as_str().to_string());
                                            }
                                            _ => return Err(()),
                                        },
                                        _ => return Err(()),
                                    }
                                }
                                _ => {
                                    trees.push(AttrTree::PathSegments(segments));
                                    break;
                                }
                            }
                        }
                    }
                    _ => {
                        trees.push(AttrTree::Fun(span, name, None));
                    }
                }
            }
            TokenKind::Comma => {}
            _ => return Err(()),
        }
        i += 1;
    }
    Ok(trees.into_boxed_slice())
}

// TODO(main_new) fn mac_args_to_tree(span: Span, name: String, args: &MacArgs) -> Result<AttrTree, ()> {
// TODO(main_new)     match args {
// TODO(main_new)         MacArgs::Empty => Ok(AttrTree::Fun(span, name, None)),
// TODO(main_new)         MacArgs::Delimited(_, _, token_stream) => {
// TODO(main_new)             Ok(AttrTree::Fun(span, name, Some(token_stream_to_trees(span, token_stream)?)))
// TODO(main_new)         }
// TODO(main_new)         MacArgs::Eq(_, token) => match token_to_string(token)? {
// TODO(main_new)             None => Err(()),
// TODO(main_new)             Some(token) => Ok(AttrTree::Eq(span, name, token)),
// TODO(main_new)         },
// TODO(main_new)     }
// TODO(main_new) }

fn attr_args_to_tree(span: Span, name: String, args: &AttrArgs) -> Result<AttrTree, ()> {
    match args {
        AttrArgs::Empty => Ok(AttrTree::Fun(span, name, None)),
        AttrArgs::Delimited(delim) => {
            Ok(AttrTree::Fun(span, name, Some(token_stream_to_trees(span, &delim.tokens)?)))
        }
        AttrArgs::Eq { eq_span: _, expr } => {
            dbg!(&expr);
            // TODO(main_new) match token_to_string(expr.tokens)? {
            // TODO(main_new)     None => Err(()),
            // TODO(main_new)     Some(token) => Ok(AttrTree::Eq(span, name, token)),
            // TODO(main_new) },
            todo!()
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum VerusPrefix {
    None,
    Internal,
    // Unsafe,
    // Type,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum AttrPrefix {
    Verus(VerusPrefix),
    Verifier,
    Rustc,
}

fn attr_to_tree(attr: &Attribute) -> Result<Option<(AttrPrefix, Span, AttrTree)>, VirErr> {
    match attr {
        Attribute::Unparsed(item) => match &item.path.segments[..] {
            [segment] if segment.as_str() == "verifier" => match &item.args {
                // TODO(main_new) MacArgs::Delimited(_, _, token_stream) => {
                // TODO(main_new)     let trees: Box<[AttrTree]> = token_stream_to_trees(attr.span, token_stream)
                // TODO(main_new)         .map_err(|_| vir_err_span_str(attr.span, "invalid verifier attribute"))?;
                // TODO(main_new)     if trees.len() != 1 {
                // TODO(main_new)         return err_span(attr.span, "invalid verifier attribute");
                // TODO(main_new)     }
                // TODO(main_new)     let mut trees = trees.into_vec().into_iter();
                // TODO(main_new)     let tree: AttrTree = trees
                // TODO(main_new)         .next()
                // TODO(main_new)         .ok_or(vir_err_span_str(attr.span, "invalid verifier attribute"))?;
                // TODO(main_new)     Ok(Some((AttrPrefix::Verifier, attr.span, tree)))
                // TODO(main_new) }
                _ => return err_span(attr.span(), "invalid verifier attribute"),
            },
            [prefix_segment, segment] if prefix_segment.as_str() == "verifier" => {
                attr_args_to_tree(attr.span(), segment.to_string(), &item.args)
                    .map(|tree| Some((AttrPrefix::Verifier, attr.span(), tree)))
                    .map_err(|_| vir_err_span_str(attr.span(), "invalid verifier attribute"))
            }
            [prefix_segment, segment] if prefix_segment.as_str() == "verus" => {
                let name = segment.to_string();
                match &*name {
                    "internal" => match &item.args {
                        AttrArgs::Delimited(delim) => {
                            let trees: Box<[AttrTree]> =
                                token_stream_to_trees(attr.span(), &delim.tokens).map_err(
                                    |_| vir_err_span_str(attr.span(), "invalid verus attribute"),
                                )?;
                            if trees.len() != 1 {
                                return err_span(attr.span(), "invalid verus attribute");
                            }
                            let mut trees = trees.into_vec().into_iter();
                            let tree: AttrTree = trees.next().ok_or_else(|| {
                                vir_err_span_str(attr.span(), "invalid verus attribute")
                            })?;
                            Ok(Some((AttrPrefix::Verus(VerusPrefix::Internal), attr.span(), tree)))
                        }
                        _ => return err_span(attr.span(), "invalid verus attribute"),
                    },
                    _ => attr_args_to_tree(attr.span(), name, &item.args)
                        .map(|tree| Some((AttrPrefix::Verus(VerusPrefix::None), attr.span(), tree)))
                        .map_err(|_| vir_err_span_str(attr.span(), "invalid verifier attribute")),
                }
            }
            [segment]
                if segment.as_str() == "spec"
                    || segment.as_str() == "proof"
                    || segment.as_str() == "exec" =>
            {
                return err_span(
                    attr.span(),
                    "attributes spec, proof, exec are not supported anymore; use the `verus!` macro instead",
                );
            }
            [segment] if segment.as_str().starts_with("rustc_") => {
                if !RUSTC_ATTRS_OK_TO_IGNORE.contains(&segment.as_str()) {
                    Ok(Some((
                        AttrPrefix::Rustc,
                        attr.span(),
                        AttrTree::Fun(attr.span(), segment.as_str().into(), None),
                    )))
                } else {
                    Ok(None)
                }
            }
            _ => Ok(None),
        },
        _ => Ok(None),
    }
}

fn attrs_to_trees(attrs: &[Attribute]) -> Result<Vec<(AttrPrefix, Span, AttrTree)>, VirErr> {
    let mut attr_trees = Vec::new();
    for attr in attrs {
        if let Some(tree) = attr_to_tree(attr)? {
            attr_trees.push(tree);
        }
    }
    Ok(attr_trees)
}

/// Reject `#[verus::internal(...)]` attributes that were not generated by a Verus macro (issue #3216)
pub(crate) fn check_no_hand_written_internal_attrs<'tcx>(
    tcx: rustc_middle::ty::TyCtxt<'tcx>,
) -> Result<(), Vec<VirErr>> {
    const MACRO_CRATES_ALLOWED: &[&str] =
        &["verus_builtin_macros", "verus_state_machines_macros", "vstd"];
    let mut errs = Vec::new();
    for owner in tcx.hir_crate_items(()).owners() {
        for (_, attrs) in tcx.hir_attr_map(owner).map.iter() {
            for attr in attrs.iter() {
                let Attribute::Unparsed(item) = attr else { continue };
                let [prefix, segment] = &item.path.segments[..] else { continue };
                if prefix.as_str() != "verus" || segment.as_str() != "internal" {
                    continue;
                }
                // Hand-written paths have the user's (root) syntax context; paths generated by
                // Verus macros give the paths they generate the expansion's context (`internal_attrs`)
                let span = item.path.span;
                let generated = span.from_expansion()
                    && span.ctxt().outer_expn_data().macro_def_id.is_some_and(|def_id| {
                        MACRO_CRATES_ALLOWED.contains(&tcx.crate_name(def_id.krate).as_str())
                    });
                if !generated {
                    errs.push(vir_err_span_str(
                        item.span,
                        "`#[verus::internal(...)]` attributes must not be used directly",
                    ));
                }
            }
        }
    }
    if errs.is_empty() { Ok(()) } else { Err(errs) }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum GhostBlockAttr {
    Proof,
    GhostWrapped,
    TrackedWrapped,
    Tracked,
    Wrapper,
}

#[derive(Debug, PartialEq, Clone, Copy)]
pub(crate) enum AttrPublish {
    Open,
    Closed,
    Uninterp,
}

#[derive(Debug, PartialEq, Clone, Copy)]
pub(crate) enum TrustAttribute {
    Trusted,
    TrustedSpec,
    Untrusted,
}

#[derive(Debug, PartialEq)]
pub(crate) enum Attr {
    // specify mode (spec, proof, exec)
    Mode(Mode),
    // special case in modes.rs
    InferMode,
    // special case in modes.rs
    InferProph,
    // function return mode (spec, proof, exec)
    ReturnMode(Mode),
    // generated by verus! macro
    VerusMacro,
    // parse function to get header, but don't verify body
    ExternalBody,
    // don't parse function; function can't be called directly from verified code
    External,
    // opposite of External; verify item even if it's declared without VerusMacro
    Verify,
    // hide body (from all modules) until revealed
    Opaque,
    // publish body?
    Publish(AttrPublish),
    // publish body with zero fuel
    OpaqueOutsideModule,
    // inline spec function in SMT query
    Inline,
    // generate ext_equal lemmas for datatype
    ExtEqual,
    // Rust ghost block
    GhostBlock(GhostBlockAttr),
    // The type of this expression (or of the variables declared by this let statement)
    // may be determined by ghost code; it may only be used by ghost code
    // (see `ghost_determined_type_attrs` in identify_ghost_code)
    GhostDeterminedType,
    // proof block inside spec-mode code
    ProofInSpec,
    // use for loop_isolation_boundary, should be in a block surrounding a loop
    LoopIsolationBoundary,
    // Header to unwrap Tracked<T> and Ghost<T> parameters
    UnwrapParameter,
    // type parameter is not necessarily used in strictly positive positions
    RejectRecursiveTypes(Option<String>),
    // type parameter is used in strictly positive positions
    RejectGroundRecursiveTypes(Option<String>),
    // type parameter is used in strictly positive positions
    // and is not used by the ground variant
    AcceptRecursiveTypes(Option<String>),
    // export function's require/ensure as global forall
    BroadcastForall,
    // group together other BroadcastForall or RevealGroup
    RevealGroup,
    // this reveal_group is revealed by default when the group's crate is imported
    RevealedByDefaultWhenThisCrateIsImported,
    // accept the trigger chosen by triggers_auto without printing any diagnostics
    AutoTrigger,
    // accept all possible triggers chosen by triggers_auto without printing any diagnostics
    AllTriggers,
    // exclude a particular function from being chosen in a trigger by triggers_auto
    NoAutoTrigger,
    // when used in a ghost context, redirect to a specified spec method
    Autospec(String),
    // when used in a ghost context, redirect to the 'returns' clause
    AllowInSpec,
    // specify list of places where == is promoted to =~=
    AutoExtEqual(vir::ast::AutoExtEqual),
    /// Label for a proof obligation, i.e. `#[verifier::proof_note("label")]` or `#[verifier::custom_err("label")]`
    ProofNote {
        span: Span,
        text: String,
        is_custom_err: bool,
    },
    // add manual trigger to expression inside quantifier
    Trigger(Option<Vec<u64>>),
    // verify using bitvector theory
    BitVector,
    // for 'atomic' operations (e.g., CAS)
    Atomic,
    // specifies an invariant block
    InvariantBlock,
    // specifies an open atomic update block
    AtomicUpdateBlock,
    // for function calls with an `atomically` block
    LogatomFunctionCall,
    // mark that a loop was desugared from a for-loop in the syntax macro
    ForLoop,
    // mark the syntax macro inserted a synthetic decreases into a desugared for-loop
    AutoDecreases,
    // mark that the syntax macro inserted a synthetic ensures clause into a desugared for-loop
    AutoLoopEnsures,
    // this proof function is a termination proof
    DecreasesBy,
    // in a spec function, check the body for violations of recommends
    CheckRecommends,
    // set smt.arith.nl=true
    NonLinear,
    // verify non linear arithmetic using Singular
    IntegerRing,
    // Use a new dedicated Z3 process just for this query
    SpinoffProver,
    // Use a new dedicated Z3 process for loops
    LoopIsolation(bool),
    // Allow complex invariants (invariant_except_break, ensures) with loop_isolation(false)
    AllowComplexInvariants,
    // Memoize function call results during interpretation
    Memoize,
    // Override default rlimit
    RLimit(f32),
    // suppress warning
    Allow(WarningAllow),
    // Suppress the recommends check for narrowing casts that may truncate
    Truncate,
    // In order to apply a specification to a method externally
    ExternalFnSpecification,
    // In order to apply a specification to a datatype externally
    ExternalTypeSpecification,
    // In order to apply a specification to a trait externally
    // (the string is the name of the associated type pointing to the specified trait)
    ExternalTraitSpecification(String),
    // A trait or impl of a trait that extends an external_type_specification trait with ghost items
    ExternalTraitExtension(String, String),
    // Declare a bound of an external trait as being a private bound, which Verus will ignore
    // (in practice, this is for the Rust sealed trait idiom)
    // The private bound is a path (a Vec of segments)
    ExternalTraitPrivateBound(Vec<String>),
    // Mark the blanket trait impl for the external_type_specification trait
    // (needed so that trait_conflicts.rs knows to ignore it.)
    ExternalTraitBlanket,
    // On an impl of an external_trait_extension TSpecImpl trait whose matching impl of T
    // is not verified (e.g. written outside verus! or marked external):
    // explicitly mark that the TSpecImpl impl assumes the unverified impl satisfies T's specs
    AssumeExternalImpl,
    // Any auto-derives for this type should be treated external
    ExternalAutoDerives(Option<std::collections::HashSet<String>>),
    // Marks a variable that's spec or ghost mode in exec code
    UnwrappedBinding,
    // Marks the auxiliary function constructed by reveal/hide
    InternalRevealFn,
    // Marks the auxiliary function constructed by spec const
    InternalConstBody,
    // Marks code trusted or untrusted for --no-cheating
    Trust(TrustAttribute, Span),
    // global size_of
    SizeOfGlobal,
    // reveal item
    ItemBroadcastUse,
    // reveal item in a broadcast use
    BroadcastUseReveal,
    // Marks generated -> functions that are unsupported because a field appears in multiple variants
    InternalGetFieldManyVariants,
    // Marks a trait as "sealed", i.e. not implementable in Verus code
    // requires it to also be marked `unsafe`
    Sealed,
    // Marks a trait as "internal_trait", i.e. not usable in Verus code
    InternalTrait,
    // Marks spec functions that depend on resolved prophecies
    Prophetic,
    // Unrecognized attribute that starts with 'rustc_', internal to the stdlib
    UnsupportedRustcAttr(String, Span),
    // Broadcast proof for size_of global
    SizeOfBroadcastProof,
    // Is this a type_invariant spec function
    TypeInvariantFn,
    // Used for the encoding of `open([visibility qualified])`
    OpenVisibilityQualifier,
    // Allow the function to not have decreases clauses
    ExecAllowNoDecreasesClause,
    // Assume that external items can be used without a Verus declaration (unsound)
    ExternalsAvailableWithoutDeclaration(bool),
    // Prohibit impls from adding ensures clauses (to enable exec nontermination)
    ImplsCannotExtendSpec,
    // Assume that the function terminates
    AssumeTermination,
    // Allow a trait method impl even when the trait's spec (e.g., via
    // external_trait_specification) doesn't declare the method (unsound)
    AssumeCompatibilityWithTraitSpec,
    /// Marks the executable stub generated for a function with extra ghost or tracked state.
    UnverifiedStub,
    /// Marks the verified counterpart that receives the extra ghost or tracked state.
    VerifiedWith,
    /// On a companion trait: it declares the verified counterparts of the methods
    /// of an external trait, which cannot declare them itself.
    VerifiedTrait,
    /// On a companion trait: it declares the specifications of the counterparts that
    /// overriding implementations define. Nothing implements it in Rust.
    VerifiedImplTrait,
    /// On the helper trait generated for an implementation: VIR treats implementations
    /// of it as implementations of the `VerifiedImplTrait` companion of its supertrait.
    VerifiedImplHelper,
    // The "const _: () = { ... }" generated by synstructure for #[derive(Structural)]
    StructuralConstWrapper,
    MigratePostconditionsWithMutRefs(bool),
    TrackedSwap,
    TrackedTakeOption,
    AssumeUnsupportedAttributes,
    CreateOpenInvariantCredit,
}

fn get_trigger_arg(span: Span, attr_tree: &AttrTree) -> Result<u64, VirErr> {
    let err_fn = || err_span(span, format!("expected integer constant, found {:?}", attr_tree));
    match attr_tree {
        AttrTree::Lit(LitKind::Integer, digits) => digits.parse::<u64>().or_else(|_e| err_fn()),
        _ => err_fn(),
    }
}

/// Get the `"label"` part out of an attribute like `#[verifier::proof_note("label")]`
fn get_proof_note_label(span: Span, attrs: &Option<Box<[AttrTree]>>) -> Result<&String, VirErr> {
    let Some([AttrTree::Lit(LitKind::Str, label)]) = attrs.as_deref() else {
        return err_span(span, "expected exactly one argument, a string literal");
    };
    Ok(label)
}

/// Get the `42` part out of an attribute like `#[rlimit(42)]`
fn get_rlimit_arg(span: Span, attrs: &Option<Box<[AttrTree]>>) -> Result<f32, VirErr> {
    let err_fn = || err_span(span, "expected number, or `infinity` for rlimit");
    match attrs.as_deref() {
        Some([AttrTree::Lit(LitKind::Float | LitKind::Integer, text)]) => {
            text.parse::<f32>().or_else(|_| err_fn())
        }
        Some([AttrTree::Fun(_, text, None)]) if text == "infinity" => Ok(f32::INFINITY),
        _ => err_fn(),
    }
}

pub(crate) fn parse_attrs(
    attrs: &[Attribute],
    mut diagnostics: Option<&mut Vec<VirErrAs>>,
) -> Result<Vec<Attr>, VirErr> {
    let diagnostics = &mut diagnostics;
    let mut v: Vec<Attr> = Vec::new();
    let mut mode = None;
    for (prefix, span, attr) in attrs_to_trees(attrs)? {
        let prev_len = v.len();
        let mut report_deprecated = |attr_name: &str, msg: &str| {
            if let Some(diagnostics) = diagnostics {
                diagnostics.push(VirErrAs::Warning(crate::util::err_span_bare(
                    span,
                    format!("`#[verifier({attr_name})]` is deprecated, {msg}"),
                )));
            }
        };

        match prefix {
            AttrPrefix::Verifier => match &attr {
                AttrTree::Fun(_, name, None) if name == "spec" => v.push(Attr::Mode(Mode::Spec)),
                AttrTree::Fun(_, name, Some([AttrTree::Fun(_, arg, None)]))
                    if name == "spec" && arg == "checked" =>
                {
                    v.push(Attr::Mode(Mode::Spec));
                    v.push(Attr::CheckRecommends);
                }
                AttrTree::Fun(_, name, None) if name == "proof" => v.push(Attr::Mode(Mode::Proof)),
                AttrTree::Fun(_, name, None) if name == "exec" => v.push(Attr::Mode(Mode::Exec)),
                AttrTree::Fun(span, name, attrs) if name == "proof_note" => {
                    let label = get_proof_note_label(*span, attrs)?;
                    v.push(Attr::ProofNote {
                        span: *span,
                        text: label.clone(),
                        is_custom_err: false,
                    })
                }
                AttrTree::Fun(span, name, attrs) if name == "custom_err" => {
                    let label = get_proof_note_label(*span, attrs)?;
                    v.push(Attr::ProofNote {
                        span: *span,
                        text: label.clone(),
                        is_custom_err: true,
                    })
                }
                AttrTree::Fun(_, name, None) if name == "trigger" => v.push(Attr::Trigger(None)),
                AttrTree::Fun(span, name, Some(args)) if name == "trigger" => {
                    let mut groups: Vec<u64> = Vec::new();
                    for arg in args.iter() {
                        groups.push(get_trigger_arg(*span, arg)?);
                    }
                    if groups.len() == 0 {
                        return err_span(
                            *span,
                            "expected either `#[trigger]` or non-empty `#[trigger(...)]`",
                        );
                    }
                    v.push(Attr::Trigger(Some(groups)));
                }
                AttrTree::Fun(_, name, None) if name == "auto_trigger" => v.push(Attr::AutoTrigger),
                AttrTree::Fun(_, name, None) if name == "all_triggers" => v.push(Attr::AllTriggers),
                AttrTree::Fun(_, arg, None) if arg == "verus_macro" => v.push(Attr::VerusMacro),
                AttrTree::Fun(_, arg, None) if arg == "external_body" => v.push(Attr::ExternalBody),
                AttrTree::Fun(_, arg, None) if arg == "external" => v.push(Attr::External),
                AttrTree::Fun(_, arg, None) if arg == "verify" => {
                    report_deprecated(
                        "verifier::verify",
                        "use `verus! { ... }` or `#[verus_spec(...)]` or `#[verus_verify(...)]` instead",
                    );
                    v.push(Attr::Verify)
                }
                AttrTree::Fun(_, arg, None) if arg == "opaque" => v.push(Attr::Opaque),
                AttrTree::Fun(_, arg, None) if arg == "opaque_outside_module" => {
                    v.push(Attr::OpaqueOutsideModule)
                }
                AttrTree::Fun(_, arg, None) if arg == "inline" => v.push(Attr::Inline),
                AttrTree::Fun(_, arg, None) if arg == "ext_equal" => v.push(Attr::ExtEqual),
                AttrTree::Fun(_, arg, None) if arg == "proof_block" => {
                    v.push(Attr::GhostBlock(GhostBlockAttr::Proof))
                }
                AttrTree::Fun(_, arg, None) if arg == "tracked_block" => {
                    v.push(Attr::GhostBlock(GhostBlockAttr::Tracked))
                }
                AttrTree::Fun(_, arg, None) if arg == "proof_in_spec" => v.push(Attr::ProofInSpec),
                // TODO: remove maybe_negative, strictly_positive
                AttrTree::Fun(_, arg, None)
                    if arg == "maybe_negative" || arg == "reject_recursive_types" =>
                {
                    v.push(Attr::RejectRecursiveTypes(None))
                }
                AttrTree::Fun(_, arg, Some([AttrTree::Fun(_, ident, None)]))
                    if arg == "reject_recursive_types" =>
                {
                    v.push(Attr::RejectRecursiveTypes(Some(ident.clone())))
                }
                AttrTree::Fun(_, arg, None)
                    if arg == "reject_recursive_types_in_ground_variants" =>
                {
                    v.push(Attr::RejectGroundRecursiveTypes(None))
                }
                AttrTree::Fun(_, arg, Some([AttrTree::Fun(_, ident, None)]))
                    if arg == "reject_recursive_types_in_ground_variants" =>
                {
                    v.push(Attr::RejectGroundRecursiveTypes(Some(ident.clone())))
                }
                AttrTree::Fun(_, arg, None)
                    if arg == "strictly_positive" || arg == "accept_recursive_types" =>
                {
                    v.push(Attr::AcceptRecursiveTypes(None))
                }
                AttrTree::Fun(_, arg, Some([AttrTree::Fun(_, ident, None)]))
                    if arg == "accept_recursive_types" =>
                {
                    v.push(Attr::AcceptRecursiveTypes(Some(ident.clone())))
                }
                AttrTree::Fun(_, arg, None) if arg == "broadcast_forall" => {
                    report_deprecated("broadcast_forall", "use `broadcast proof fn` instead");
                    v.push(Attr::BroadcastForall)
                }
                AttrTree::Fun(_, arg, None) if arg == "prune_unless_this_module_is_used" => {
                    report_deprecated("prune_unless_this_module_is_used", "this has no effect");
                }
                AttrTree::Fun(_, arg, None)
                    if arg == "broadcast_use_by_default_when_this_crate_is_imported" =>
                {
                    v.push(Attr::RevealedByDefaultWhenThisCrateIsImported)
                }
                AttrTree::Fun(_, arg, None) if arg == "no_auto_trigger" => {
                    v.push(Attr::NoAutoTrigger)
                }
                AttrTree::Fun(_, arg, Some([AttrTree::Fun(_, ident, None)]))
                    if arg == "when_used_as_spec" =>
                {
                    v.push(Attr::Autospec(ident.clone()))
                }
                AttrTree::Fun(_, arg, None) if arg == "allow_in_spec" => v.push(Attr::AllowInSpec),
                AttrTree::Fun(_, arg, None) if arg == "atomic" => v.push(Attr::Atomic),
                AttrTree::Fun(_, arg, None) if arg == "invariant_block" => {
                    v.push(Attr::InvariantBlock)
                }
                AttrTree::Fun(_, arg, None) if arg == "open_au_block" => {
                    v.push(Attr::AtomicUpdateBlock)
                }
                AttrTree::Fun(_, arg, None) if arg == "bit_vector" => v.push(Attr::BitVector),
                AttrTree::Fun(_, arg, None) if arg == "decreases_by" || arg == "recommends_by" => {
                    v.push(Attr::DecreasesBy)
                }
                AttrTree::Fun(_, arg, Some([AttrTree::Fun(_, name, None)]))
                    if arg == "returns" && name == "spec" =>
                {
                    v.push(Attr::ReturnMode(Mode::Spec))
                }
                AttrTree::Fun(_, arg, Some([AttrTree::Fun(_, name, None)]))
                    if arg == "returns" && name == "proof" =>
                {
                    v.push(Attr::ReturnMode(Mode::Proof))
                }
                AttrTree::Fun(_, arg, Some([AttrTree::Fun(_, name, None)]))
                    if arg == "returns" && name == "exec" =>
                {
                    v.push(Attr::ReturnMode(Mode::Exec))
                }
                AttrTree::Fun(_, arg, None) if arg == "integer_ring" => v.push(Attr::IntegerRing),
                AttrTree::Fun(_, arg, None) if arg == "nonlinear" => v.push(Attr::NonLinear),
                AttrTree::Fun(_, arg, None) if arg == "spinoff_prover" => {
                    v.push(Attr::SpinoffProver)
                }
                AttrTree::Fun(_, arg, None) if arg == "loop_isolation" => {
                    v.push(Attr::LoopIsolation(true))
                }
                AttrTree::Fun(_, arg, Some([AttrTree::Fun(_, r, None)]))
                    if arg == "loop_isolation" && r == "true" =>
                {
                    v.push(Attr::LoopIsolation(true))
                }
                AttrTree::Fun(_, arg, Some([AttrTree::Fun(_, r, None)]))
                    if arg == "loop_isolation" && r == "false" =>
                {
                    v.push(Attr::LoopIsolation(false))
                }
                AttrTree::Fun(_, arg, Some([AttrTree::Fun(_, r, None)]))
                    if arg == "deprecated_postcondition_mut_ref_style" && r == "true" =>
                {
                    v.push(Attr::MigratePostconditionsWithMutRefs(true))
                }
                AttrTree::Fun(_, arg, Some([AttrTree::Fun(_, r, None)]))
                    if arg == "deprecated_postcondition_mut_ref_style" && r == "false" =>
                {
                    v.push(Attr::MigratePostconditionsWithMutRefs(false))
                }
                AttrTree::Fun(_, arg, _) if arg == "deprecated_postcondition_mut_ref_style" => {
                    v.push(Attr::MigratePostconditionsWithMutRefs(true))
                }
                AttrTree::Fun(_, arg, None) if arg == "allow_complex_invariants" => {
                    v.push(Attr::AllowComplexInvariants)
                }
                AttrTree::Fun(span, arg, Some(places)) if arg == "auto_ext_equal" => {
                    let mut auto_ext_equal = vir::ast::AutoExtEqual {
                        assert: false,
                        assert_by: false,
                        ensures: false,
                        invariant: false,
                    };
                    for place in places.into_iter() {
                        if let AttrTree::Fun(_, r, None) = place {
                            match &**r {
                                "assert" => {
                                    auto_ext_equal.assert = true;
                                    continue;
                                }
                                "assert_by" => {
                                    auto_ext_equal.assert_by = true;
                                    continue;
                                }
                                "ensures" => {
                                    auto_ext_equal.ensures = true;
                                    continue;
                                }
                                "invariant" => {
                                    auto_ext_equal.invariant = true;
                                    continue;
                                }
                                _ => {}
                            }
                        }
                        return err_span(
                            *span,
                            "expected `assert`, `assert_by`, and/or `ensures` for `auto_ext_equal`",
                        );
                    }
                    v.push(Attr::AutoExtEqual(auto_ext_equal))
                }
                AttrTree::Fun(_, arg, None) if arg == "memoize" => v.push(Attr::Memoize),
                AttrTree::Fun(span, name, attrs) if name == "rlimit" => {
                    let number = get_rlimit_arg(*span, attrs)?;
                    v.push(Attr::RLimit(number));
                }
                AttrTree::Fun(span, arg, Some([AttrTree::Fun(_, s, None)])) if arg == "allow" => {
                    if let Some(allow) = WarningAllow::from_str(s) {
                        v.push(Attr::Allow(allow));
                    } else {
                        return err_span(
                            *span,
                            format!("unrecognized warning name for allow attribute: {s}"),
                        );
                    }
                }
                AttrTree::Fun(_, arg, None) if arg == "truncate" => v.push(Attr::Truncate),
                AttrTree::Fun(_, arg, None) if arg == "external_fn_specification" => {
                    v.push(Attr::ExternalFnSpecification)
                }
                AttrTree::Fun(_, arg, None) if arg == "external_type_specification" => {
                    v.push(Attr::ExternalTypeSpecification)
                }
                AttrTree::Fun(_, arg, Some([AttrTree::Fun(_, r, None)]))
                    if arg == "external_derive" =>
                {
                    v.push(Attr::ExternalAutoDerives(Some(
                        r.split(",").map(|x| x.trim().to_owned()).collect(),
                    )));
                }
                AttrTree::Fun(_, arg, None) if arg == "external_derive" => {
                    v.push(Attr::ExternalAutoDerives(None));
                }
                AttrTree::Fun(_, arg, None) if arg == "external_trait_specification" => v.push(
                    Attr::ExternalTraitSpecification("ExternalTraitSpecificationFor".to_string()),
                ),
                AttrTree::Fun(_, arg, Some([AttrTree::Fun(_, r, None)]))
                    if arg == "external_trait_specification" =>
                {
                    v.push(Attr::ExternalTraitSpecification(r.clone()))
                }
                AttrTree::Fun(
                    _,
                    arg,
                    Some(
                        [
                            AttrTree::Fun(_, s, None),
                            AttrTree::Fun(_, via, None),
                            AttrTree::Fun(_, i, None),
                        ],
                    ),
                ) if arg == "external_trait_extension" && via == "via" => {
                    v.push(Attr::ExternalTraitExtension(s.clone(), i.clone()))
                }
                AttrTree::Fun(_, arg, None) if arg == "assume_external_impl" => {
                    v.push(Attr::AssumeExternalImpl)
                }
                AttrTree::Fun(_, arg, Some([AttrTree::PathSegments(segments)]))
                    if arg == "external_trait_private_bound" =>
                {
                    // The path must include the crate name,
                    // and so must be at least two segments,
                    // so we don't have to cover the one-segment case with AttrTree::Fun
                    v.push(Attr::ExternalTraitPrivateBound(segments.clone()))
                }
                AttrTree::Fun(_, arg, None) if arg == "sealed" => v.push(Attr::Sealed),
                AttrTree::Fun(_, arg, None) if arg == "internal_trait" => {
                    v.push(Attr::InternalTrait)
                }
                AttrTree::Fun(_, arg, None) if arg == "prophetic" => v.push(Attr::Prophetic),
                AttrTree::Fun(_, arg, None) if arg == "type_invariant" => {
                    v.push(Attr::TypeInvariantFn)
                }
                AttrTree::Fun(_, arg, None) if arg == "invalid_trigger_attribute" => {
                    return err_span(
                        span,
                        "invalid trigger attribute: to provide a trigger expression, use the `#![trigger <expr>]` attribute",
                    );
                }
                AttrTree::Fun(_, arg, None) if arg == "impls_cannot_extend_spec" => {
                    v.push(Attr::ImplsCannotExtendSpec);
                }
                AttrTree::Fun(_, arg, None) if arg == "assume_termination" => {
                    v.push(Attr::AssumeTermination);
                }
                AttrTree::Fun(_, arg, None) if arg == "assume_compatibility_with_trait_spec" => {
                    v.push(Attr::AssumeCompatibilityWithTraitSpec);
                }
                AttrTree::Fun(_, arg, None) if arg == "exec_allows_no_decreases_clause" => {
                    v.push(Attr::ExecAllowNoDecreasesClause);
                }
                AttrTree::Fun(_, arg, Some([AttrTree::Fun(_, r, None)]))
                    if arg == "assume" && r == "externals_available_without_declaration" =>
                {
                    v.push(Attr::ExternalsAvailableWithoutDeclaration(true))
                }
                AttrTree::Fun(_, arg, Some([AttrTree::Fun(_, r, None)]))
                    if arg == "deny" && r == "externals_available_without_declaration" =>
                {
                    v.push(Attr::ExternalsAvailableWithoutDeclaration(false))
                }
                AttrTree::Fun(_, arg, None) if arg == "tracked_swap_primitive" => {
                    v.push(Attr::TrackedSwap)
                }
                AttrTree::Fun(_, arg, None) if arg == "tracked_take_option_primitive" => {
                    v.push(Attr::TrackedTakeOption)
                }
                AttrTree::Fun(_, arg, None) if arg == "assume_unsupported_attributes" => {
                    v.push(Attr::AssumeUnsupportedAttributes)
                }
                AttrTree::Fun(_, arg, None) if arg == "create_open_invariant_credit" => {
                    v.push(Attr::CreateOpenInvariantCredit)
                }
                _ => return err_span(span, "unrecognized verifier attribute"),
            },
            AttrPrefix::Verus(verus_prefix) => match verus_prefix {
                VerusPrefix::Internal => match &attr {
                    AttrTree::Fun(_, name, None) if name == "spec" => {
                        v.push(Attr::Mode(Mode::Spec))
                    }
                    AttrTree::Fun(_, name, Some([AttrTree::Fun(_, arg, None)]))
                        if name == "spec" && arg == "checked" =>
                    {
                        v.push(Attr::Mode(Mode::Spec));
                        v.push(Attr::CheckRecommends);
                    }
                    AttrTree::Fun(_, name, None) if name == "proof" => {
                        v.push(Attr::Mode(Mode::Proof))
                    }
                    AttrTree::Fun(_, name, None) if name == "exec" => {
                        v.push(Attr::Mode(Mode::Exec))
                    }
                    AttrTree::Fun(_, name, None) if name == "infer_mode" => v.push(Attr::InferMode),
                    AttrTree::Fun(_, name, None) if name == "infer_proph" => {
                        v.push(Attr::InferProph)
                    }
                    AttrTree::Fun(_, name, None) if name == "trigger" => {
                        v.push(Attr::Trigger(None))
                    }
                    AttrTree::Fun(span, name, Some(args)) if name == "trigger" => {
                        let mut groups: Vec<u64> = Vec::new();
                        for arg in args.iter() {
                            groups.push(get_trigger_arg(*span, arg)?);
                        }
                        if groups.len() == 0 {
                            return err_span(
                                *span,
                                "expected either `#[trigger]` or non-empty `#[trigger(...)]`",
                            );
                        }
                        v.push(Attr::Trigger(Some(groups)));
                    }
                    AttrTree::Fun(_, name, None) if name == "auto_trigger" => {
                        v.push(Attr::AutoTrigger)
                    }
                    AttrTree::Fun(_, name, None) if name == "all_triggers" => {
                        v.push(Attr::AllTriggers)
                    }
                    AttrTree::Fun(_, arg, None) if arg == "verus_macro" => v.push(Attr::VerusMacro),
                    AttrTree::Fun(_, arg, None) if arg == "verify" => v.push(Attr::Verify),
                    AttrTree::Fun(_, arg, None) if arg == "proof_block" => {
                        v.push(Attr::GhostBlock(GhostBlockAttr::Proof))
                    }
                    AttrTree::Fun(_, arg, None) if arg == "ghost_block_wrapped" => {
                        v.push(Attr::GhostBlock(GhostBlockAttr::GhostWrapped))
                    }
                    AttrTree::Fun(_, arg, None) if arg == "tracked_block_wrapped" => {
                        v.push(Attr::GhostBlock(GhostBlockAttr::TrackedWrapped))
                    }
                    AttrTree::Fun(_, arg, None) if arg == "ghost_wrapper" => {
                        v.push(Attr::GhostBlock(GhostBlockAttr::Wrapper))
                    }
                    AttrTree::Fun(_, arg, None) if arg == "ghost_determined_type" => {
                        v.push(Attr::GhostDeterminedType)
                    }
                    AttrTree::Fun(_, arg, None) if arg == "external_body" => {
                        v.push(Attr::ExternalBody)
                    }
                    AttrTree::Fun(_, arg, None) if arg == "external_trait_blanket" => {
                        v.push(Attr::ExternalTraitBlanket)
                    }
                    AttrTree::Fun(_, arg, None) if arg == "open" => {
                        v.push(Attr::Publish(AttrPublish::Open))
                    }
                    AttrTree::Fun(_, arg, None) if arg == "closed" => {
                        v.push(Attr::Publish(AttrPublish::Closed))
                    }
                    AttrTree::Fun(_, arg, None) if arg == "uninterp" => {
                        v.push(Attr::Publish(AttrPublish::Uninterp))
                    }
                    AttrTree::Fun(_, arg, Some([AttrTree::Fun(_, name, None)]))
                        if arg == "returns" && name == "spec" =>
                    {
                        v.push(Attr::ReturnMode(Mode::Spec))
                    }
                    AttrTree::Fun(_, arg, Some([AttrTree::Fun(_, name, None)]))
                        if arg == "returns" && name == "proof" =>
                    {
                        v.push(Attr::ReturnMode(Mode::Proof))
                    }
                    AttrTree::Fun(_, arg, Some([AttrTree::Fun(_, name, None)]))
                        if arg == "returns" && name == "exec" =>
                    {
                        v.push(Attr::ReturnMode(Mode::Exec))
                    }
                    AttrTree::Fun(_, arg, None) if arg == "reveal_group" => {
                        v.push(Attr::RevealGroup)
                    }
                    AttrTree::Fun(_, arg, None) if arg == "header_unwrap_parameter" => {
                        v.push(Attr::UnwrapParameter)
                    }
                    AttrTree::Fun(_, arg, None) if arg == "reveal_fn" => {
                        v.push(Attr::InternalRevealFn)
                    }
                    AttrTree::Fun(_, arg, None) if arg == "const_body" => {
                        v.push(Attr::InternalConstBody)
                    }
                    AttrTree::Fun(_, arg, None) if arg == "broadcast_use_reveal" => {
                        v.push(Attr::BroadcastUseReveal)
                    }
                    AttrTree::Fun(_, arg, None) if arg == "broadcast_forall" => {
                        v.push(Attr::BroadcastForall)
                    }
                    AttrTree::Fun(_, arg, None) if arg == "for_loop" => v.push(Attr::ForLoop),
                    AttrTree::Fun(_, arg, None) if arg == "auto_decreases" => {
                        v.push(Attr::AutoDecreases)
                    }
                    AttrTree::Fun(_, arg, None) if arg == "auto_loop_ensures" => {
                        v.push(Attr::AutoLoopEnsures)
                    }
                    AttrTree::Fun(_, arg, Some([AttrTree::Fun(_, ident, None)]))
                        if arg == "prover" =>
                    {
                        match &**ident {
                            "nonlinear_arith" => v.push(Attr::NonLinear),
                            "bit_vector" => v.push(Attr::BitVector),
                            "integer_ring" => v.push(Attr::IntegerRing),
                            _ => return err_span(span, "invalid prover"),
                        }
                    }
                    AttrTree::Fun(_, arg, None) if arg == "via" => v.push(Attr::DecreasesBy),
                    AttrTree::Fun(_, arg, None) if arg == "unwrapped_binding" => {
                        v.push(Attr::UnwrappedBinding)
                    }
                    AttrTree::Fun(_, arg, None) if arg == "size_of" => v.push(Attr::SizeOfGlobal),
                    AttrTree::Fun(_, arg, None) if arg == "item_broadcast_use" => {
                        v.push(Attr::ItemBroadcastUse)
                    }
                    AttrTree::Fun(_, arg, None) if arg == "get_field_many_variants" => {
                        v.push(Attr::InternalGetFieldManyVariants)
                    }
                    AttrTree::Fun(_, arg, None) if arg == "size_of_broadcast_proof" => {
                        v.push(Attr::SizeOfBroadcastProof)
                    }
                    AttrTree::Fun(_, arg, None) if arg == "external_fn_specification" => {
                        v.push(Attr::ExternalFnSpecification)
                    }
                    AttrTree::Fun(_, arg, None) if arg == "open_visibility_qualifier" => {
                        v.push(Attr::OpenVisibilityQualifier)
                    }
                    AttrTree::Fun(_, arg, None) if arg == "unverified_stub" => {
                        v.push(Attr::UnverifiedStub)
                    }
                    AttrTree::Fun(_, arg, None) if arg == "verified_with" => {
                        v.push(Attr::VerifiedWith)
                    }
                    AttrTree::Fun(_, arg, None) if arg == "verified_trait" => {
                        v.push(Attr::VerifiedTrait)
                    }
                    AttrTree::Fun(_, arg, None) if arg == "verified_impl_trait" => {
                        v.push(Attr::VerifiedImplTrait)
                    }
                    AttrTree::Fun(_, arg, None) if arg == "verified_impl_helper" => {
                        v.push(Attr::VerifiedImplHelper)
                    }
                    AttrTree::Fun(_, arg, None) if arg == "structural_const_wrapper" => {
                        v.push(Attr::StructuralConstWrapper)
                    }
                    AttrTree::Fun(_, arg, None) if arg == "loop_isolation_boundary" => {
                        v.push(Attr::LoopIsolationBoundary)
                    }
                    AttrTree::Fun(_, arg, None) if arg == "logatom_function_call" => {
                        v.push(Attr::LogatomFunctionCall)
                    }
                    _ => {
                        return err_span(span, "unrecognized internal attribute");
                    }
                },
                VerusPrefix::None => match &attr {
                    AttrTree::Fun(_, name, None) if name == "trusted" => {
                        v.push(Attr::Trust(TrustAttribute::Trusted, span))
                    }
                    AttrTree::Fun(_, name, Some([AttrTree::Fun(_, arg, None)]))
                        if name == "trusted" && arg == "spec" =>
                    {
                        v.push(Attr::Trust(TrustAttribute::TrustedSpec, span))
                    }
                    AttrTree::Fun(_, name, None) if name == "untrusted" => {
                        v.push(Attr::Trust(TrustAttribute::Untrusted, span))
                    }
                    _ => {
                        return err_span(span, "unrecognized internal attribute");
                    }
                },
            },
            AttrPrefix::Rustc => {
                if let AttrTree::Fun(span, name, _) = &attr {
                    v.push(Attr::UnsupportedRustcAttr(name.clone(), *span));
                }
            }
        }
        // Conflicting modes can make verification and ghost erasure disagree.
        for attr in &v[prev_len..] {
            if let Attr::Mode(m) = attr {
                if let Some(mode) = mode {
                    if mode != *m {
                        return err_span(
                            span,
                            format!("conflicting mode attributes: `{mode}` and `{m}`"),
                        );
                    }
                }
                mode = Some(*m);
            }
        }
    }
    Ok(v)
}

// The prefixes below must match the names in builtin_macros/src/attr_rewrite.rs.

/// The proc macro uses this prefix for generated verified counterparts.
pub(crate) const VERIFIED_PREFIX: &str = "_VERUS_VERIFIED_";
/// The proc macro uses this prefix for counterparts that carry an overriding impl's body.
/// It extends `VERIFIED_PREFIX`, so it has to be stripped first where it applies.
pub(crate) const VERIFIED_IMPL_PREFIX: &str = "_VERUS_VERIFIED_IMPL_";
/// VIR uses this prefix for stubs after assigning the source name to their counterparts.
pub(crate) const UNVERIFIED_PREFIX: &str = "_VERUS_UNVERIFIED_";

pub(crate) fn is_unverified_stub(attrs: &[Attribute]) -> bool {
    parse_attrs_opt(attrs, None).into_iter().any(|a| matches!(a, Attr::UnverifiedStub))
}

/// The marker is authoritative because user functions may also start with `VERIFIED_PREFIX`.
pub(crate) fn is_verified_counterpart(attrs: &[Attribute]) -> bool {
    parse_attrs_opt(attrs, None).into_iter().any(|a| matches!(a, Attr::VerifiedWith))
}

pub(crate) fn is_verified_trait(attrs: &[Attribute]) -> bool {
    parse_attrs_opt(attrs, None).into_iter().any(|a| matches!(a, Attr::VerifiedTrait))
}

pub(crate) fn is_verified_impl_trait(attrs: &[Attribute]) -> bool {
    parse_attrs_opt(attrs, None).into_iter().any(|a| matches!(a, Attr::VerifiedImplTrait))
}

pub(crate) fn is_verified_impl_helper(attrs: &[Attribute]) -> bool {
    parse_attrs_opt(attrs, None).into_iter().any(|a| matches!(a, Attr::VerifiedImplHelper))
}

pub(crate) fn parse_attrs_opt(
    attrs: &[Attribute],
    diagnostics: Option<&mut Vec<VirErrAs>>,
) -> Vec<Attr> {
    match parse_attrs(attrs, diagnostics) {
        Ok(attrs) => attrs,
        Err(_) => vec![],
    }
}

pub(crate) fn get_trust_attributes(
    attrs: &[Attribute],
) -> Result<Vec<(TrustAttribute, Span)>, VirErr> {
    let mut trust_attrs = Vec::new();
    for attr in attrs {
        let Attribute::Unparsed(item) = attr else {
            continue;
        };
        let [prefix, name] = &item.path.segments[..] else {
            continue;
        };
        if prefix.as_str() != "verus" {
            continue;
        }
        let tree = attr_args_to_tree(attr.span(), name.to_string(), &item.args)
            .map_err(|_| vir_err_span_str(attr.span(), "invalid verus trust attribute"))?;
        let trust = match &tree {
            AttrTree::Fun(_, name, None) if name == "trusted" => TrustAttribute::Trusted,
            AttrTree::Fun(_, name, Some([AttrTree::Fun(_, arg, None)]))
                if name == "trusted" && arg == "spec" =>
            {
                TrustAttribute::TrustedSpec
            }
            AttrTree::Fun(_, name, None) if name == "untrusted" => TrustAttribute::Untrusted,
            AttrTree::Fun(_, name, _) if name == "trusted" || name == "untrusted" => {
                return err_span(
                    attr.span(),
                    "expected `#[verus::trusted]`, `#[verus::trusted(spec)]`, or `#[verus::untrusted]`",
                );
            }
            _ => continue,
        };
        trust_attrs.push((trust, attr.span()));
    }
    Ok(trust_attrs)
}

pub(crate) fn parse_attrs_walk_parents<'tcx>(
    tcx: rustc_middle::ty::TyCtxt<'tcx>,
    mut def_id: rustc_span::def_id::DefId,
) -> Vec<Attr> {
    let mut vattrs: Vec<Attr> = Vec::new();
    loop {
        if let Some(did) = def_id.as_local() {
            let hir_id = tcx.local_def_id_to_hir_id(did);
            let attrs = tcx.hir_attrs(hir_id);
            vattrs.extend(parse_attrs_opt(attrs, None));
        }
        if let Some(id) = tcx.opt_parent(def_id) {
            def_id = id;
        } else {
            return vattrs;
        }
    }
}

fn is_allow_walk_parents<'tcx>(
    tcx: rustc_middle::ty::TyCtxt<'tcx>,
    def_id: rustc_span::def_id::DefId,
    allow: &WarningAllow,
) -> bool {
    for attr in parse_attrs_walk_parents(tcx, def_id) {
        if let Attr::Allow(a) = &attr {
            if a == allow {
                return true;
            }
        }
    }
    false
}

struct WarningDefId<'tcx>(rustc_middle::ty::TyCtxt<'tcx>, rustc_span::def_id::DefId);

impl<'tcx> vir::messages::CheckAllowForWarning for WarningDefId<'tcx> {
    fn allowed(&self, allow: &WarningAllow) -> bool {
        let WarningDefId(tcx, def_id) = *self;
        is_allow_walk_parents(tcx, def_id, allow)
    }
}

pub(crate) fn warning_maybe<'tcx, S: Into<String>>(
    tcx: rustc_middle::ty::TyCtxt<'tcx>,
    def_id: rustc_span::def_id::DefId,
    span: Span,
    allow: &WarningAllow,
    note: impl FnOnce() -> S,
    emit: impl FnOnce(vir::messages::Message) -> (),
) {
    vir::messages::warning_maybe(
        &WarningDefId(tcx, def_id),
        &crate::spans::err_air_span(span),
        allow,
        note,
        emit,
    );
}

pub(crate) fn warning_config_walk_parents<'tcx>(
    tcx: rustc_middle::ty::TyCtxt<'tcx>,
    def_id: rustc_span::def_id::DefId,
) -> vir::context::WarningConfig {
    let mut allows = Vec::new();
    for attr in parse_attrs_walk_parents(tcx, def_id) {
        if let Attr::Allow(allow) = attr {
            allows.push(allow.clone());
        }
    }
    vir::context::WarningConfig(allows)
}

pub(crate) fn get_loop_isolation_walk_parents<'tcx>(
    tcx: rustc_middle::ty::TyCtxt<'tcx>,
    def_id: rustc_span::def_id::DefId,
) -> Option<bool> {
    for attr in parse_attrs_walk_parents(tcx, def_id) {
        if let Attr::LoopIsolation(flag) = attr {
            return Some(flag);
        }
    }
    None
}

pub(crate) fn migrate_postconditions_walk_parents<'tcx>(
    tcx: rustc_middle::ty::TyCtxt<'tcx>,
    def_id: rustc_span::def_id::DefId,
) -> Option<bool> {
    for attr in parse_attrs_walk_parents(tcx, def_id) {
        if let Attr::MigratePostconditionsWithMutRefs(flag) = attr {
            return Some(flag);
        }
    }
    None
}

pub(crate) fn get_allow_complex_invariants_walk_parents<'tcx>(
    tcx: rustc_middle::ty::TyCtxt<'tcx>,
    def_id: rustc_span::def_id::DefId,
) -> Option<bool> {
    for attr in parse_attrs_walk_parents(tcx, def_id) {
        if let Attr::AllowComplexInvariants = attr {
            return Some(true);
        }
    }
    None
}

pub(crate) fn get_auto_ext_equal_walk_parents<'tcx>(
    tcx: rustc_middle::ty::TyCtxt<'tcx>,
    def_id: rustc_span::def_id::DefId,
) -> vir::ast::AutoExtEqual {
    for attr in parse_attrs_walk_parents(tcx, def_id) {
        if let Attr::AutoExtEqual(auto_ext_equal) = attr {
            return auto_ext_equal;
        }
    }
    vir::ast::AutoExtEqual::default()
}

pub(crate) fn get_allow_exec_allows_no_decreases_clause_walk_parents<'tcx>(
    tcx: rustc_middle::ty::TyCtxt<'tcx>,
    def_id: rustc_span::def_id::DefId,
) -> bool {
    for attr in parse_attrs_walk_parents(tcx, def_id) {
        if let Attr::ExecAllowNoDecreasesClause = attr {
            return true;
        }
    }
    false
}

pub(crate) fn get_externals_available_without_declaration_walk_parents<'tcx>(
    tcx: rustc_middle::ty::TyCtxt<'tcx>,
    def_id: rustc_span::def_id::DefId,
) -> bool {
    for attr in parse_attrs_walk_parents(tcx, def_id) {
        if let Attr::ExternalsAvailableWithoutDeclaration(flag) = attr {
            return flag;
        }
    }
    false
}

pub(crate) fn get_ghost_block_opt(attrs: &[Attribute]) -> Option<GhostBlockAttr> {
    for attr in parse_attrs_opt(attrs, None) {
        match attr {
            Attr::GhostBlock(g) => return Some(g),
            _ => {}
        }
    }
    None
}

pub(crate) fn is_proof_in_spec(attrs: &[Attribute]) -> bool {
    for attr in parse_attrs_opt(attrs, None) {
        match attr {
            Attr::ProofInSpec => return true,
            _ => {}
        }
    }
    false
}

pub(crate) fn is_loop_isolation_boundary(attrs: &[Attribute]) -> bool {
    for attr in parse_attrs_opt(attrs, None) {
        match attr {
            Attr::LoopIsolationBoundary => return true,
            _ => {}
        }
    }
    false
}

pub(crate) fn get_mode_opt(attrs: &[Attribute]) -> Option<Mode> {
    for attr in parse_attrs_opt(attrs, None) {
        match attr {
            Attr::Mode(m) => return Some(m),
            _ => {}
        }
    }
    None
}

pub(crate) fn get_mode(default_mode: Mode, attrs: &[Attribute]) -> Mode {
    get_mode_opt(attrs).unwrap_or(default_mode)
}

pub(crate) fn get_var_mode(function_mode: Mode, attrs: &[Attribute]) -> Mode {
    let default_mode = if function_mode == Mode::Proof { Mode::Spec } else { function_mode };
    get_mode(default_mode, attrs)
}

pub(crate) fn get_ret_mode(function_mode: Mode, attrs: &[Attribute]) -> Mode {
    let mut mode = get_var_mode(function_mode, &[]);
    for attr in parse_attrs_opt(attrs, None) {
        match attr {
            Attr::ReturnMode(m) => mode = m,
            _ => {}
        }
    }
    mode
}

pub(crate) fn get_trigger(attrs: &[Attribute]) -> Result<Vec<TriggerAnnotation>, VirErr> {
    let mut groups: Vec<TriggerAnnotation> = Vec::new();
    for attr in parse_attrs(attrs, None)? {
        match attr {
            Attr::AutoTrigger => groups.push(TriggerAnnotation::AutoTrigger),
            Attr::AllTriggers => groups.push(TriggerAnnotation::AllTriggers),
            Attr::Trigger(None) => groups.push(TriggerAnnotation::Trigger(None)),
            Attr::Trigger(Some(group_ids)) => {
                groups.extend(group_ids.into_iter().map(|id| TriggerAnnotation::Trigger(Some(id))));
            }
            _ => {}
        }
    }
    Ok(groups)
}

pub(crate) fn has_auto_decreases_attr(attrs: &[Attribute]) -> bool {
    for attr in parse_attrs_opt(attrs, None) {
        if let Attr::AutoDecreases = attr {
            return true;
        }
    }
    false
}

pub(crate) fn has_auto_loop_ensures_attr(attrs: &[Attribute]) -> bool {
    for attr in parse_attrs_opt(attrs, None) {
        if let Attr::AutoLoopEnsures = attr {
            return true;
        }
    }
    false
}

pub(crate) fn get_proof_note_annotation(
    attrs: &[Attribute],
) -> Result<Option<(String, bool)>, VirErr> {
    let mut label = None;
    for attr in parse_attrs(attrs, None)? {
        if let Attr::ProofNote { span, text, is_custom_err } = attr {
            if label.is_some() {
                return err_span(span, "at most one `proof_note` attribute is allowed");
            }
            label = Some((text, is_custom_err));
        }
    }
    Ok(label)
}

#[derive(Debug, Clone)]
pub(crate) enum AutoDerivesAttr {
    Regular,
    AllExternal,
    SomeExternal(std::collections::HashSet<String>),
}

// Only those relevant to classifying an item as external / not external
// (external_body is relevant because it means anything on the inside of the item should
// be external)
#[derive(Debug, Clone)]
pub(crate) struct ExternalAttrs {
    pub(crate) external: bool,
    pub(crate) external_body: bool,
    pub(crate) external_fn_specification: bool,
    pub(crate) external_type_specification: bool,
    pub(crate) external_trait_specification: bool,
    pub(crate) sets_mode: bool,
    pub(crate) verify: bool,
    pub(crate) verus_macro: bool,
    pub(crate) size_of_global: bool,
    pub(crate) item_broadcast_use: bool,
    pub(crate) any_other_verus_specific_attribute: bool,
    pub(crate) internal_get_field_many_variants: bool,
    pub(crate) external_auto_derives: AutoDerivesAttr,
    pub(crate) structural_const_wrapper: bool,
}

#[derive(Debug, Clone)]
pub(crate) struct VerifierAttrs {
    pub(crate) verus_macro: bool,
    pub(crate) external_body: bool,
    pub(crate) opaque: bool,
    pub(crate) publish: Option<AttrPublish>,
    pub(crate) opaque_outside_module: bool,
    pub(crate) inline: bool,
    pub(crate) ext_equal: bool,
    // TODO: get rid of *_recursive_types: bool
    pub(crate) reject_recursive_types_in_ground_variants: bool,
    pub(crate) reject_recursive_types: bool,
    pub(crate) accept_recursive_types: bool,
    pub(crate) accept_recursive_type_list: Vec<(String, AcceptRecursiveType)>,
    pub(crate) broadcast_forall: bool,
    pub(crate) reveal_group: bool,
    pub(crate) broadcast_use_by_default_when_this_crate_is_imported: bool,
    pub(crate) no_auto_trigger: bool,
    pub(crate) autospec: Option<String>,
    pub(crate) allow_in_spec: bool,
    pub(crate) bit_vector: bool,
    pub(crate) for_loop: bool,
    pub(crate) auto_decreases: bool,
    pub(crate) auto_loop_ensures: bool,
    pub(crate) atomic: bool,
    pub(crate) integer_ring: bool,
    pub(crate) decreases_by: bool,
    pub(crate) check_recommends: bool,
    pub(crate) nonlinear: bool,
    pub(crate) spinoff_prover: bool,
    pub(crate) loop_isolation: Option<bool>,
    pub(crate) allow_complex_invariants: bool,
    pub(crate) memoize: bool,
    pub(crate) rlimit: Option<f32>,
    pub(crate) allow_list: Vec<WarningAllow>,
    pub(crate) truncate: bool,
    pub(crate) external_fn_specification: bool,
    pub(crate) external_type_specification: bool,
    pub(crate) external_trait_specification: Option<String>,
    pub(crate) external_trait_extension: Option<(String, String)>,
    pub(crate) external_trait_blanket: bool,
    pub(crate) assume_external_impl: bool,
    pub(crate) external_trait_private_bounds: Vec<Vec<String>>,
    pub(crate) unwrapped_binding: bool,
    pub(crate) sets_mode: bool,
    pub(crate) internal_reveal_fn: bool,
    pub(crate) internal_const_body: bool,
    pub(crate) broadcast_use_reveal: bool,
    pub(crate) trusted: bool,
    pub(crate) internal_get_field_many_variants: bool,
    pub(crate) size_of_global: bool,
    pub(crate) prophecy_dependent: bool,
    pub(crate) item_broadcast_use: bool,
    pub(crate) size_of_broadcast_proof: bool,
    pub(crate) type_invariant_fn: bool,
    pub(crate) open_visibility_qualifier: bool,
    pub(crate) impls_cannot_extend_spec: bool,
    pub(crate) assume_termination: bool,
    pub(crate) assume_compatibility_with_trait_spec: bool,
    pub(crate) exec_allows_no_decreases_clause: bool,
    pub(crate) externals_available_without_declaration: Option<bool>,
    pub(crate) structural_const_wrapper: bool,
    pub(crate) tracked_swap: bool,
    pub(crate) tracked_take_option: bool,
    pub(crate) create_open_invariant_credit: bool,
}

// Check for the `get_field_many_variants` attribute
// Skips additional checks that are meant to be applied only during the 'main' processing
// of an item.
pub(crate) fn is_get_field_many_variants(
    attrs: &[Attribute],
    diagnostics: Option<&mut Vec<VirErrAs>>,
) -> Result<bool, VirErr> {
    for attr in parse_attrs(attrs, diagnostics)? {
        match attr {
            Attr::InternalGetFieldManyVariants => {
                return Ok(true);
            }
            _ => {}
        }
    }
    Ok(false)
}

// Check for the `sealed` attribute
// Skips additional checks that are meant to be applied only during the 'main' processing
// of an item.
pub(crate) fn is_sealed(
    attrs: &[Attribute],
    diagnostics: Option<&mut Vec<VirErrAs>>,
) -> Result<bool, VirErr> {
    for attr in parse_attrs(attrs, diagnostics)? {
        match attr {
            Attr::Sealed => {
                return Ok(true);
            }
            _ => {}
        }
    }
    Ok(false)
}

// Check for the `internal_trait` attribute
// Skips additional checks that are meant to be applied only during the 'main' processing
// of an item.
pub(crate) fn is_internal_trait(
    attrs: &[Attribute],
    diagnostics: Option<&mut Vec<VirErrAs>>,
) -> Result<bool, VirErr> {
    for attr in parse_attrs(attrs, diagnostics)? {
        match attr {
            Attr::InternalTrait => {
                return Ok(true);
            }
            _ => {}
        }
    }
    Ok(false)
}

/// Get the attributes needed to determine if the item is external.
/// or needed to determine properties of external items.
pub(crate) fn get_external_attrs(
    attrs: &[Attribute],
    diagnostics: Option<&mut Vec<VirErrAs>>,
) -> Result<ExternalAttrs, VirErr> {
    let mut es = ExternalAttrs {
        external_body: false,
        external_fn_specification: false,
        external_type_specification: false,
        external_trait_specification: false,
        external: false,
        verify: false,
        sets_mode: false,
        verus_macro: false,
        size_of_global: false,
        item_broadcast_use: false,
        any_other_verus_specific_attribute: false,
        internal_get_field_many_variants: false,
        external_auto_derives: AutoDerivesAttr::Regular,
        structural_const_wrapper: false,
    };

    for attr in parse_attrs(attrs, diagnostics)? {
        match attr {
            Attr::ExternalBody => es.external_body = true,
            Attr::ExternalFnSpecification => es.external_fn_specification = true,
            Attr::ExternalTypeSpecification => es.external_type_specification = true,
            Attr::ExternalTraitSpecification(_) => es.external_trait_specification = true,
            Attr::External => es.external = true,
            Attr::Verify => es.verify = true,
            Attr::Mode(_) => es.sets_mode = true,
            Attr::VerusMacro => es.verus_macro = true,
            Attr::SizeOfGlobal => es.size_of_global = true,
            Attr::ItemBroadcastUse => es.item_broadcast_use = true,
            Attr::InternalGetFieldManyVariants => es.internal_get_field_many_variants = true,
            Attr::Trust(..) => {}
            // Emitted by derive(StructuralEq) even when the derived item is outside verus!,
            // so don't warn when Verus ignores the item
            Attr::AssumeExternalImpl => {}
            Attr::ExternalAutoDerives(None) => {
                es.external_auto_derives = AutoDerivesAttr::AllExternal
            }
            Attr::ExternalAutoDerives(Some(external_auto_derives)) => {
                // Several attributes on one item merge: the excluded names are their union.
                es.external_auto_derives =
                    match std::mem::replace(&mut es.external_auto_derives, AutoDerivesAttr::Regular)
                    {
                        AutoDerivesAttr::Regular => {
                            AutoDerivesAttr::SomeExternal(external_auto_derives)
                        }
                        AutoDerivesAttr::SomeExternal(mut names) => {
                            names.extend(external_auto_derives);
                            AutoDerivesAttr::SomeExternal(names)
                        }
                        AutoDerivesAttr::AllExternal => AutoDerivesAttr::AllExternal,
                    }
            }
            Attr::StructuralConstWrapper => es.structural_const_wrapper = true,
            Attr::MigratePostconditionsWithMutRefs(_) => {}
            Attr::UnsupportedRustcAttr(..) => {}
            _ => {
                es.any_other_verus_specific_attribute = true;
            }
        }
    }

    return Ok(es);
}

pub(crate) fn get_verifier_attrs(
    attrs: &[Attribute],
    diagnostics: Option<&mut Vec<VirErrAs>>,
) -> Result<VerifierAttrs, VirErr> {
    get_verifier_attrs_maybe_check(attrs, diagnostics, true)
}

pub(crate) fn get_verifier_attrs_no_check(
    attrs: &[Attribute],
    diagnostics: Option<&mut Vec<VirErrAs>>,
) -> Result<VerifierAttrs, VirErr> {
    get_verifier_attrs_maybe_check(attrs, diagnostics, false)
}

pub(crate) fn get_verifier_attrs_maybe_check(
    attrs: &[Attribute],
    diagnostics: Option<&mut Vec<VirErrAs>>,
    do_check: bool,
) -> Result<VerifierAttrs, VirErr> {
    let mut vs = VerifierAttrs {
        verus_macro: false,
        external_body: false,
        opaque: false,
        publish: None,
        opaque_outside_module: false,
        inline: false,
        ext_equal: false,
        reject_recursive_types: false,
        reject_recursive_types_in_ground_variants: false,
        accept_recursive_types: false,
        accept_recursive_type_list: vec![],
        broadcast_forall: false,
        reveal_group: false,
        broadcast_use_by_default_when_this_crate_is_imported: false,
        no_auto_trigger: false,
        autospec: None,
        allow_in_spec: false,
        bit_vector: false,
        for_loop: false,
        auto_decreases: false,
        auto_loop_ensures: false,
        atomic: false,
        integer_ring: false,
        decreases_by: false,
        check_recommends: false,
        nonlinear: false,
        spinoff_prover: false,
        loop_isolation: None,
        allow_complex_invariants: false,
        memoize: false,
        rlimit: None,
        allow_list: vec![],
        truncate: false,
        external_fn_specification: false,
        external_type_specification: false,
        external_trait_specification: None,
        external_trait_extension: None,
        external_trait_blanket: false,
        assume_external_impl: false,
        external_trait_private_bounds: vec![],
        unwrapped_binding: false,
        sets_mode: false,
        internal_reveal_fn: false,
        internal_const_body: false,
        broadcast_use_reveal: false,
        trusted: false,
        size_of_global: false,
        internal_get_field_many_variants: false,
        prophecy_dependent: false,
        item_broadcast_use: false,
        size_of_broadcast_proof: false,
        type_invariant_fn: false,
        open_visibility_qualifier: false,
        impls_cannot_extend_spec: false,
        assume_termination: false,
        assume_compatibility_with_trait_spec: false,
        exec_allows_no_decreases_clause: false,
        externals_available_without_declaration: None,
        structural_const_wrapper: false,
        tracked_swap: false,
        tracked_take_option: false,
        create_open_invariant_credit: false,
    };
    let mut unsupported_rustc_attr: Option<(String, Span)> = None;
    for attr in parse_attrs(attrs, diagnostics)? {
        match attr {
            Attr::VerusMacro => vs.verus_macro = true,
            Attr::ExternalBody => vs.external_body = true,
            Attr::ExternalFnSpecification => vs.external_fn_specification = true,
            Attr::ExternalTypeSpecification => vs.external_type_specification = true,
            Attr::ExternalTraitSpecification(assoc) => {
                vs.external_trait_specification = Some(assoc.clone())
            }
            Attr::ExternalTraitExtension(s, i) => vs.external_trait_extension = Some((s, i)),
            Attr::ExternalTraitBlanket => vs.external_trait_blanket = true,
            Attr::AssumeExternalImpl => vs.assume_external_impl = true,
            Attr::ExternalTraitPrivateBound(bound) => {
                vs.external_trait_private_bounds.push(bound.clone());
            }
            Attr::Opaque => vs.opaque = true,
            Attr::Publish(open) => vs.publish = Some(open),
            Attr::OpaqueOutsideModule => vs.opaque_outside_module = true,
            Attr::Inline => vs.inline = true,
            Attr::ExtEqual => vs.ext_equal = true,
            Attr::RejectRecursiveTypes(None) => vs.reject_recursive_types = true,
            Attr::RejectRecursiveTypes(Some(s)) => {
                vs.accept_recursive_type_list.push((s, AcceptRecursiveType::Reject))
            }
            Attr::RejectGroundRecursiveTypes(None) => {
                vs.reject_recursive_types_in_ground_variants = true
            }
            Attr::RejectGroundRecursiveTypes(Some(s)) => {
                vs.accept_recursive_type_list.push((s, AcceptRecursiveType::RejectInGround))
            }
            Attr::AcceptRecursiveTypes(None) => vs.accept_recursive_types = true,
            Attr::AcceptRecursiveTypes(Some(s)) => {
                vs.accept_recursive_type_list.push((s, AcceptRecursiveType::Accept))
            }
            Attr::BroadcastForall => vs.broadcast_forall = true,
            Attr::RevealGroup => vs.reveal_group = true,
            Attr::RevealedByDefaultWhenThisCrateIsImported => {
                vs.broadcast_use_by_default_when_this_crate_is_imported = true
            }
            Attr::NoAutoTrigger => vs.no_auto_trigger = true,
            Attr::Autospec(method_ident) => vs.autospec = Some(method_ident),
            Attr::AllowInSpec => vs.allow_in_spec = true,
            Attr::BitVector => vs.bit_vector = true,
            Attr::ForLoop => vs.for_loop = true,
            Attr::AutoDecreases => vs.auto_decreases = true,
            Attr::AutoLoopEnsures => vs.auto_loop_ensures = true,
            Attr::Atomic => vs.atomic = true,
            Attr::IntegerRing => vs.integer_ring = true,
            Attr::DecreasesBy => vs.decreases_by = true,
            Attr::CheckRecommends => vs.check_recommends = true,
            Attr::NonLinear => vs.nonlinear = true,
            Attr::SpinoffProver => vs.spinoff_prover = true,
            Attr::LoopIsolation(flag) => vs.loop_isolation = Some(flag),
            Attr::AllowComplexInvariants => vs.allow_complex_invariants = true,
            Attr::Memoize => vs.memoize = true,
            Attr::RLimit(rlimit) => vs.rlimit = Some(rlimit),
            Attr::Truncate => vs.truncate = true,
            Attr::Allow(name) => vs.allow_list.push(name.clone()),
            Attr::UnwrappedBinding => vs.unwrapped_binding = true,
            Attr::Mode(_) => vs.sets_mode = true,
            Attr::InternalRevealFn => vs.internal_reveal_fn = true,
            Attr::InternalConstBody => vs.internal_const_body = true,
            Attr::BroadcastUseReveal => vs.broadcast_use_reveal = true,
            Attr::Trust(TrustAttribute::Trusted | TrustAttribute::TrustedSpec, _) => {
                vs.trusted = true
            }
            Attr::Trust(TrustAttribute::Untrusted, _) => {}
            Attr::SizeOfGlobal => vs.size_of_global = true,
            Attr::ItemBroadcastUse => vs.item_broadcast_use = true,
            Attr::InternalGetFieldManyVariants => vs.internal_get_field_many_variants = true,
            Attr::Prophetic => vs.prophecy_dependent = true,
            Attr::UnsupportedRustcAttr(name, span) => {
                unsupported_rustc_attr = Some((name.clone(), span))
            }
            Attr::SizeOfBroadcastProof => vs.size_of_broadcast_proof = true,
            Attr::TypeInvariantFn => vs.type_invariant_fn = true,
            Attr::OpenVisibilityQualifier => vs.open_visibility_qualifier = true,
            Attr::ImplsCannotExtendSpec => vs.impls_cannot_extend_spec = true,
            Attr::AssumeTermination => vs.assume_termination = true,
            Attr::AssumeCompatibilityWithTraitSpec => {
                vs.assume_compatibility_with_trait_spec = true
            }
            Attr::ExecAllowNoDecreasesClause => vs.exec_allows_no_decreases_clause = true,
            Attr::ExternalsAvailableWithoutDeclaration(flag) => {
                vs.externals_available_without_declaration = Some(flag)
            }
            Attr::StructuralConstWrapper => vs.structural_const_wrapper = true,
            Attr::UnverifiedStub => {}
            Attr::VerifiedWith => {}
            Attr::VerifiedTrait => {}
            Attr::VerifiedImplTrait => {}
            Attr::VerifiedImplHelper => {}
            Attr::TrackedSwap => vs.tracked_swap = true,
            Attr::TrackedTakeOption => vs.tracked_take_option = true,
            Attr::CreateOpenInvariantCredit => vs.create_open_invariant_credit = true,
            _ => {}
        }
    }
    if do_check {
        if let Some((rustc_attr, span)) = unsupported_rustc_attr {
            return err_span(span, format!("the attribute `{rustc_attr:}` is not supported"));
        }
    }
    Ok(vs)
}

// Rust has a bunch of internal attributes it uses for the standard library,
// all of which start with "rustc_". They greatly vary in how interesting they
// are to Verus. Some are effectively 'unsafe', while others have to do with
// versioning or diagnostics and have nothing to do with semantics.
//
// Therefore, if we encounter any "rustc_" attribute, we will always error, unless either:
//  - It is explicitly allowed, in the RUSTC_ATTRS_OK_TO_IGNORE list, or
//  - We have carefully considered what it does and made sure Verus has relevant support.
//
// Here are some attributes not in the OK list, which require additional consideration
// or investigation:
//
// rustc_deny_explicit_impl: given to marker traits, which probably should be kept 'external' anyway
// rustc_coinductive
// rustc_nounwind
// rustc_promotable (see https://github.com/rust-lang/const-eval/blob/master/promotion.md)
// rustc_reservation_impl (see https://github.com/rust-lang/rust/issues/64631)
// rustc_never_returns_null_ptr
// rustc_safe_intrinsic
// rustc_const_panic_str
// rustc_do_not_const_check
// rustc_has_incoherent_inherent_impls
// rustc_inherit_overflow_checks
// rustc_layout_scalar_valid_range_end
// rustc_layout_scalar_valid_range_start
// rustc_skip_array_during_method_dispatch
// rustc_specialization_trait
// rustc_unsafe_specialization_marker
//
// More complete list of rustc attrs:
// https://doc.rust-lang.org/stable/nightly-rustc/src/rustc_feature/builtin_attrs.rs.html#539

pub const RUSTC_ATTRS_OK_TO_IGNORE: &[&str] = &[
    // Related to stability:
    // https://rustc-dev-guide.rust-lang.org/stability.html
    "rustc_allow_const_fn_unstable",
    "rustc_const_stable",
    "rustc_const_unstable",
    "rustc_allowed_through_unstable_modules",
    // Macros
    "rustc_builtin_macro",
    "rustc_macro_transparency",
    // This is a crate-level attribute on the stdlib
    "rustc_coherence_is_core",
    // Diagnostics
    "rustc_diagnostic_item",
    "rustc_on_unimplemented",
    "rustc_trivial_field_reads",
    // Docs
    "rustc_doc_primitive",
    // Syntax-related
    "rustc_paren_sugar",
    // This has to do with the an edition migration, so not really in scope
    // for verification.
    // https://rust-lang.github.io/rfcs/2229-capture-disjoint-fields.html
    "rustc_insignificant_dtor",
    // Boxes
    "rustc_box",
];

pub(crate) fn forbid_unsafe_attributes<'tcx>(
    ctxt: &crate::context::Context<'tcx>,
    owner_id: rustc_hir::OwnerId,
    errors: &mut Vec<VirErr>,
) {
    let tcx = ctxt.tcx;
    let attrs = tcx.hir_attrs(owner_id.into());

    let allow =
        parse_attrs_opt(attrs, None).iter().any(|a| matches!(a, Attr::AssumeUnsupportedAttributes));

    if allow && ctxt.cmd_line_args.no_cheating {
        let span = tcx.hir_span(owner_id.into());
        errors.push(err_span_bare(
            span,
            "`#[verifier::assume_unsupported_attributes]` cannot be used with --no-cheating",
        ));
    }

    if !allow {
        for attr in attrs.iter() {
            match attr {
                Attribute::Parsed(AttributeKind::RustcNonnullOptimizationGuaranteed) => {
                    if !nonnull_optimization_guaranteed_allowed(ctxt, owner_id) {
                        let span = tcx.hir_span(owner_id.into());
                        errors.push(err_span_bare(
                            span,
                            "Verus supports the `rustc_nonnull_optimization_guaranteed` attribute only on `NonNull` and `NonZero` in the core crate",
                        ));
                    }
                }
                Attribute::Parsed(kind) => {
                    let (unsupported, is_unsafe) = attr_is_unsupported(kind);
                    if let Some(name) = unsupported {
                        let span = tcx.hir_span(owner_id.into());
                        errors.push(err_span_bare(
                            span,
                            format!(
                                "Verus does not currently support the `{:}` attribute{:}",
                                name,
                                if is_unsafe { ", which is unsafe" } else { "" }
                            ),
                        )
                        .help("you may be able to silence this error with `#[verifier::assume_unsupported_attributes]`, but Verus will not be able to check the attribute is used correctly")
                        );
                    }
                }
                _ => {}
            }
        }
    }
}

// `rustc_nonnull_optimization_guaranteed` promises that a value of `Self` is never 0 (or null),
// so `Option<Self>` can store `None` as 0 and be the same size as `Self`.
// So that specs can rely on this promise, we allow the attribute only where it holds:
// on core's `NonNull` (identified by its lang item) and `NonZero` (identified by its diagnostic item).
// Lang items and diagnostic items are each defined by at most one crate in the crate graph.
fn nonnull_optimization_guaranteed_allowed<'tcx>(
    ctxt: &crate::context::Context<'tcx>,
    owner_id: rustc_hir::OwnerId,
) -> bool {
    if ctxt.crate_name != vir::ast::CrateId::Core {
        return false;
    }
    let tcx = ctxt.tcx;
    let def_id = owner_id.to_def_id();
    let non_null =
        rustc_hir::attrs::lang_items::LangItem::from_name(rustc_span::Symbol::intern("non_null"))
            .and_then(|item| tcx.lang_items().get(item));
    non_null == Some(def_id)
        || tcx.is_diagnostic_item(rustc_span::Symbol::intern("NonZero"), def_id)
}

fn attr_is_unsupported(kind: &AttributeKind) -> (Option<&'static str>, bool) {
    // rustc doesn't expose an easy function to see which attributes are unsafe
    // so we have to manually check.
    // Our unsupported set might not line up with Rust's unsafe set anyway

    use AttributeKind::*;
    match kind {
        LinkSection { .. } => (Some("link_section"), true),
        FfiConst => (Some("ffi_const"), true),
        FfiPure(..) => (Some("ffi_pure"), true),
        ExportName { .. } => (Some("export_name"), true),
        Naked(..) => (Some("naked"), true),
        NoMangle(..) => (Some("no_mangle"), true),
        TargetFeature { .. } => (Some("force_target_feature"), true),

        // These aren't unsafe, but look scary:
        DefaultLibAllocator => (Some("default_lib_allocator"), false),
        EiiDeclaration(..) => (Some("eii_declaration"), false),
        EiiImpl(..) => (Some("eii_impl"), false),
        Marker => (Some("marker"), false),
        AlwaysGca => (Some("rustc_always_gca"), false),
        // Allowed only in specific places; see `nonnull_optimization_guaranteed_allowed`
        RustcNonnullOptimizationGuaranteed => {
            (Some("rustc_nonnull_optimization_guaranteed"), false)
        }

        // safe
        | AllowInternalUnsafe(..)
        | AllowInternalUnstable(..)
        | AutomaticallyDerived
        | CfgAttrTrace(..)
        | CfgTrace(..)
        | CfiEncoding { .. }
        | Cold
        | CollapseDebugInfo(..)
        | CompilerBuiltins
        | ConstContinue(..)
        | Coroutine
        | Coverage(..)
        | CrateName { .. }
        | CrateType(..)
        | CustomMir(..)
        | DebuggerVisualizer(..)
        | Deprecated { .. }
        | DoNotRecommend
        | Doc(..)
        | DocComment { .. }
        | ExportStable
        | Feature(..)
        | Fundamental
        | Ignore { .. }
        | Inline(..)
        | InstructionSet(..)
        | InstrumentFn(..)
        | Lang(..)
        | Link(..)
        | LinkName { .. }
        | LinkOrdinal { .. }
        | Linkage(..)
        | LoopMatch(..)
        | MacroEscape
        | MacroExport { .. }
        | MacroUse { .. }
        | MayDangle(..)
        | MoveSizeLimit { .. }
        | MustNotSupend { .. }
        | MustUse { .. }
        | NeedsAllocator
        | NeedsPanicRuntime
        | NoBuiltins
        | NoCore
        | NoImplicitPrelude
        | NoLink
        | NoMain
        | NoStd
        | NonExhaustive(..)
        | OnConst { .. }
        | OnMove { .. }
        | OnTypeError { .. }
        | OnUnimplemented { .. }
        | OnUnknown { .. }
        | OnUnmatchedArgs { .. }
        | Opaque
        | Optimize(..)
        | PanicRuntime
        | PatchableFunctionEntry { .. }
        | Path(..)
        | PatternComplexityLimit { .. }
        | PinV2(..)
        | PreludeImport
        | ProcMacro
        | ProcMacroAttribute
        | ProcMacroDerive { .. }
        | ProfilerRuntime
        | RecursionLimit { .. }
        | ReexportTestHarnessMain(..)
        | RegisterTool { .. }
        | Repr { .. }
        // rustc attrs are checked separately
        | RustcAbi { .. }
        | RustcAlign { .. }
        | RustcAllocator
        | RustcAllocatorZeroed
        | RustcAllocatorZeroedVariant { .. }
        | RustcAllowConstFnUnstable(..)
        | RustcAllowIncoherentImpl(..)
        | RustcAllowLifetimeDependentSpecialization
        | RustcAsPtr
        | RustcAutodiff(..)
        | RustcBodyStability { .. }
        | RustcBuiltinMacro { .. }
        | RustcCanonicalSymbol
        | RustcCaptureAnalysis
        | RustcCguTestAttr(..)
        | RustcClean(..)
        | RustcCoherenceIsCore
        | RustcCoinductive
        | RustcComptime(..)
        | RustcConfusables { .. }
        | RustcConstStability { .. }
        | RustcConstStableIndirect
        | RustcConversionSuggestion
        | RustcDeallocator
        | RustcDelayedBugFromInsideQuery
        | RustcDenyExplicitImpl
        | RustcDeprecatedSafe2024 { .. }
        | RustcDiagnosticItem(..)
        | RustcDoNotConstCheck
        | RustcDocPrimitive(..)
        | RustcDummy
        | RustcDumpDefParents
        | RustcDumpDefPath(..)
        | RustcDumpGenerics
        | RustcDumpHiddenTypeOfOpaques
        | RustcDumpInferredOutlives
        | RustcDumpItemBounds
        | RustcDumpLayout(..)
        | RustcDumpObjectLifetimeDefaults
        | RustcDumpClauses
        | RustcDumpSymbolName(..)
        | RustcDumpUserArgs
        | RustcDumpVariances
        | RustcDumpVariancesOfOpaques
        | RustcDumpVtable(..)
        | RustcDynIncompatibleTrait(..)
        | RustcEffectiveVisibility
        | RustcEiiForeignItem
        | RustcEvaluateWhereClauses
        | RustcHasIncoherentInherentImpls
        | RustcIfThisChanged(..)
        | RustcInheritOverflowChecks
        | RustcInsignificantDtor
        | RustcIntrinsic
        | RustcIntrinsicConstStableIndirect
        | RustcLegacyConstGenerics { .. }
        | RustcLintOptDenyFieldAccess { .. }
        | RustcLintOptTy
        | RustcLintQueryInstability
        | RustcLintUntrackedQueryInformation
        | RustcMacroTransparency(..)
        | RustcMain
        | RustcMir(..)
        | RustcMustImplementOneOf { .. }
        | RustcMustMatchExhaustively(..)
        | RustcNeverReturnsNullPtr
        | RustcNoImplicitAutorefs
        | RustcNoImplicitBounds
        | RustcNoMirInline
        | RustcNoWritable
        | RustcNonConstTraitMethod
        | RustcNounwind
        | RustcObjcClass { .. }
        | RustcObjcSelector { .. }
        | RustcOffloadKernel
        | RustcPanicsWhenZero
        | RustcParenSugar
        | RustcPassByValue
        | RustcPassIndirectlyInNonRusticAbis(..)
        | RustcPreserveUbChecks
        | RustcProcMacroDecls
        | RustcPubTransparent(..)
        | RustcReallocator
        | RustcRegions
        | RustcScalableVector { .. }
        | RustcShouldNotBeCalledOnConstItems
        | RustcSimdMonomorphizeLaneLimit(..)
        | RustcSkipDuringMethodDispatch { .. }
        | RustcSpecializationTrait
        | RustcStdInternalSymbol
        | RustcStrictCoherence(..)
        | RustcTestMarker(..)
        | RustcThenThisWouldNeed(..)
        | RustcTrivialFieldReads
        | Sanitize { .. }
        | ShouldPanic { .. }
        | Splat(..)
        | Stability { .. }
        | TestRunner(..)
        | ThreadLocal
        | TrackCaller(..)
        | TypeLengthLimit { .. }
        | Unroll(..)
        | UnstableFeatureBound(..)
        | UnstableRemoved(..)
        | Used { .. }
        | WindowsSubsystem(..)
        => (None, false),
    }
}
