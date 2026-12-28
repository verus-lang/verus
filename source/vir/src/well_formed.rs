#![allow(clippy::unnecessary_map_on_constructor)]
use crate::ast::{
    BodyVisibility, CallTarget, CallTargetKind, Constant, Datatype, DatatypeTransparency, Dt, Expr,
    ExprX, FieldOpr, Fun, Function, FunctionKind, FunctionStub, Krate, MaskSpec, Mode, MultiOp,
    Opaqueness, Path, Pattern, PatternX, Place, PlaceX, Stmt, StmtX, Trait, Typ, TypDecoration,
    TypX, UnaryOp, UnaryOpr, UnwindSpec, VirErr, VirErrAs, Visibility,
};
use crate::ast_util::{
    ast_expr_get_proof_note, dt_as_friendly_rust_name, fun_as_friendly_rust_name, get_field_or_err,
    get_variant_or_err, is_body_visible_to, is_unit, is_visible_to_opt, path_as_friendly_rust_name,
    referenced_vars_expr, typ_contains_opaque, typ_to_diagnostic_str, types_equal, undecorate_typ,
};
use crate::context::WarningConfig;
use crate::def::user_local_name;
use crate::early_exit_cf::assert_no_early_exit_in_inv_block;
use crate::internal_err;
use crate::messages::{Message, Span, WarningAllow, error, error_with_label};
use crate::traits::{DemoteTraitLookup, MergedTraits, method_if_not_demoted};
use indexmap::IndexMap;
use indexmap::map::Entry;
use std::collections::HashMap;
use std::collections::HashSet;
use std::sync::Arc;

pub struct WfLookup {
    pub reveal_groups: HashSet<Fun>,
    pub dts: Arc<HashMap<Path, Datatype>>,
    pub merged_traits: MergedTraits,
}

struct Ctxt<'a> {
    pub(crate) funs: Arc<HashMap<Fun, FunctionStub>>,
    pub(crate) lookup: Arc<WfLookup>,
    pub(crate) krate: &'a Krate,
    no_cheating: bool,
}

impl<'a> Ctxt<'a> {
    fn assumptions_allowed(&self, function: &Function) -> bool {
        function.x.attrs.no_cheating_trusted || in_vstd(function)
    }
}

/// Is `function` vstd's (or verus_builtin's), whether vstd is its own crate or embedded in core
/// (along with verus_builtin) via `Vstd::IsCore`?
fn in_vstd(function: &Function) -> bool {
    let Some(path) = &function.x.owning_module else {
        return false;
    };
    path.is_vstd_path()
        || (path.krate == crate::ast::CrateId::Core
            && path
                .segments
                .first()
                .is_some_and(|s| s.is_name("vstd") || s.is_name("verus_builtin")))
}

pub type DynCompatabilityChecks = Arc<IndexMap<Path, Span>>;

#[derive(Clone)]
pub struct InitialWfResults {
    pub lookup: Arc<WfLookup>,
    pub dyn_compatability_checks: DynCompatabilityChecks,
}

/// Details from well-formedness checking.
pub struct PerFunctionCheckResults {
    /// For each function, collects proof notes that fail due to `--no-cheating`.
    pub func_failed_proof_notes: HashSet<String>,
    pub dyn_compatability_checks: DynCompatabilityChecks,
}

pub struct WFErr {
    /// "Normal" errors
    pub errors: Vec<VirErr>,
    /// Boundary errors: these need additional processing in the rust_verify crate
    pub boundary_errors: Vec<(Path, VirErr)>,
    /// For each function, collects proof notes that fail due to `--no-cheating`.
    pub func_failed_proof_notes: HashSet<String>,
}

// REVIEW: why is this a trait?
pub trait EmitError {
    fn emit(&mut self, err: VirErrAs);
    fn emit_deferred_err(&mut self, err: VirErr);
    fn emit_boundary_err(&mut self, path: Path, err: VirErr);
    fn has_fatal_errors(&self) -> bool;
    fn record_func_failed_proof_note(&mut self, note: String);
}

struct EmitErrorState {
    /// Errors that need more processing by the caller in rust_verify
    boundary_errors: IndexMap<Path, VirErr>,
    func_failed_proof_notes: HashSet<String>,
    /// Legit errors that nonetheless don't prevent us from proceeding
    /// down the rest of the VC pipeline
    deferred_errors: Vec<VirErr>,
    /// Warnings, notes
    diags: Vec<VirErrAs>,
    dyn_compatability_checks: IndexMap<Path, Span>,
}

impl EmitError for EmitErrorState {
    fn emit(&mut self, err: VirErrAs) {
        self.diags.push(err);
    }

    fn emit_deferred_err(&mut self, err: VirErr) {
        self.deferred_errors.push(err);
    }

    fn emit_boundary_err(&mut self, path: Path, err: VirErr) {
        match self.boundary_errors.entry(path) {
            Entry::Vacant(entry) => {
                entry.insert(err);
            }
            Entry::Occupied(mut entry) => {
                *entry.get_mut() = entry.get().merge(&err);
            }
        }
    }

    fn has_fatal_errors(&self) -> bool {
        self.boundary_errors.len() > 0
    }

    fn record_func_failed_proof_note(&mut self, note: String) {
        self.func_failed_proof_notes.insert(note);
    }
}

/// These checks are delayed because during the initial traversal, the 'dyn_compatible' on the
/// trait hasn't been computed yet.
pub fn finish_dyn_compatability_checks(
    krate: &Krate,
    other_crates: &[Krate],
    checks: Vec<DynCompatabilityChecks>,
) -> Result<(), Vec<VirErr>> {
    // Traits may be declared in imported crates (e.g. external_trait_specification in vstd);
    // local declarations take precedence.
    let mut trait_map = HashMap::new();
    for traitt in other_crates.iter().flat_map(|k| k.traits.iter()).chain(krate.traits.iter()) {
        trait_map.insert(traitt.x.name.clone(), traitt.clone());
    }

    let mut errors = vec![];
    for (path, span) in checks.iter().flat_map(|s| s.iter()) {
        if let Err(err) = dyn_compatability_check(&trait_map, path, span) {
            errors.push(err);
        }
    }
    if errors.len() > 0 { Err(errors) } else { Ok(()) }
}

pub fn dyn_compatability_check(
    trait_map: &HashMap<Path, Trait>,
    path: &Path,
    span: &Span,
) -> Result<(), VirErr> {
    if let Some(tr) = trait_map.get(path) {
        use crate::ast::DynCompatible;
        match &**tr.x.dyn_compatible.as_ref().expect("dyn_compatible should be Some") {
            DynCompatible::Accept => Ok(()),
            DynCompatible::Reject { reason } => {
                let msg = format!("trait is not Verus dyn-compatible: {}", reason);
                Err(error(span, msg))
            }
            DynCompatible::RejectUnsizedBlanketImpl { trait_path } => {
                let name = path_as_friendly_rust_name(trait_path);
                let msg = format!(
                    "Verus disallows dyn for trait {} because it has an unsized blanket impl (see https://github.com/rust-lang/rust/issues/57893 )",
                    name,
                );
                Err(error(span, msg))
            }
        }
    } else {
        Err(error(
            span,
            &format!("trait {} not declared to Verus", path_as_friendly_rust_name(path)),
        ))
    }
}

#[warn(unused_must_use)]
fn check_one_typ(
    ctxt: &Ctxt,
    typ: &Typ,
    span: &crate::messages::Span,
    emit: &mut EmitErrorState,
) -> Result<(), VirErr> {
    match &**typ {
        TypX::Datatype(Dt::Path(path), _, _) => {
            let _ = check_path_and_get_datatype(ctxt, path, span, emit)?;
            Ok(())
        }
        TypX::Dyn(path, _, _) => {
            if ctxt.lookup.merged_traits.trait_map.contains_key(path) {
                emit.dyn_compatability_checks.entry(path.clone()).or_insert(span.clone());
                Ok(())
            } else {
                Err(error(
                    span,
                    &format!("trait {} not declared to Verus", path_as_friendly_rust_name(path)),
                ))
            }
        }
        TypX::FnDef(fun, _typs, opt_res_fun) => {
            let f = check_path_and_get_function(ctxt, fun, None, span, emit)?;
            if let Some(res_fun) = opt_res_fun
                && let Ok(f) = f
                && !f.x.kind.has_default()
            {
                check_function_access(ctxt, res_fun, None, span, emit)?;
            }
            Ok(())
        }
        TypX::Projection { trait_typ_args: _, trait_path, name } => {
            if let Some(tr) = ctxt.lookup.merged_traits.trait_map.get(trait_path) {
                if tr.x.assoc_typs.iter().any(|n| n == name) {
                    Ok(())
                } else {
                    Err(error(
                        span,
                        &format!("Verus does not recognize associated type `{}` of trait `{}`", name, path_as_friendly_rust_name(trait_path)),
                    ).help("if this trait was declared to Verus via `external_trait_specification`, it may need the associated type declared"))
                }
            } else {
                Err(error(
                    span,
                    &format!(
                        "trait {} not declared to Verus",
                        path_as_friendly_rust_name(trait_path)
                    ),
                ))
            }
        }
        _ => Ok(()),
    }
}

#[warn(unused_must_use)]
fn check_typ(
    ctxt: &Ctxt,
    typ: &Arc<TypX>,
    span: &crate::messages::Span,
    emit: &mut EmitErrorState,
) -> Result<(), VirErr> {
    crate::ast_visitor::typ_visitor_check(typ, &mut |t| check_one_typ(ctxt, t, span, emit))
}

// Returns:
// - Ok(Ok(d)) on success
// - Ok(Err(())) to indicate that an error was reported via "emit",
//   but that the caller can proceed with additional checks to try to find additional errors
// - Err(...) to indicate that the caller should abort entirely
#[warn(unused_must_use)]
fn check_path_and_get_datatype<'a>(
    ctxt: &'a Ctxt,
    path: &Path,
    span: &crate::messages::Span,
    emit: &mut EmitErrorState,
) -> Result<Result<Datatype, ()>, VirErr> {
    fn is_proxy<'a>(ctxt: &'a Ctxt, path: &Path) -> Option<&'a Dt> {
        for (_, dt) in ctxt.lookup.dts.iter() {
            match &dt.x.proxy {
                Some(proxy) => {
                    if &proxy.x == path {
                        return Some(&dt.x.name);
                    }
                }
                None => {}
            }
        }
        return None;
    }

    fn is_known_external<'a>(ctxt: &'a Ctxt, path: &Path) -> bool {
        ctxt.krate.external_types.contains(path)
    }

    match ctxt.lookup.dts.get(path) {
        Some(dt) => Ok(Ok(dt.clone())),
        None => {
            if let Some(actual_path) = is_proxy(ctxt, path) {
                return Err(error(
                    span,
                    &format!(
                        "cannot use type `{:}` marked `external_type_specification` directly; use `{:}` instead",
                        path_as_friendly_rust_name(path),
                        dt_as_friendly_rust_name(actual_path),
                    ),
                ));
            } else {
                let path_string = path_as_friendly_rust_name(path);
                let msg = if is_known_external(ctxt, path) {
                    format!(
                        "cannot use type `{path_string:}` which is ignored because it is either declared outside the verus! macro or it is marked as `external`",
                    )
                } else {
                    format!(
                        "`{path_string:}` is not supported (note: you may be able to add a Verus specification to this type with the `external_type_specification` attribute){:}",
                        if path.is_rust_std_path() {
                            " (note: the vstd library provides some specification for the Rust std library, but it is currently limited)"
                        } else {
                            ""
                        },
                    )
                };
                emit.emit_boundary_err(path.clone(), error(span, msg));

                Ok(Err(()))
            }
        }
    }
}

fn default_method_specification_error(span: &Span, method: &str) -> VirErr {
    error(
        span,
        format!(
            "cannot use the default implementation of trait method `{method}` \
            here: Verus has no specification connecting this call to the \
            trait's default method body"
        ),
    )
    .help(format!(
        "either declare `{method}` in the trait's `external_trait_specification`, \
        with `default_ensures` if the default body's contract should be usable, \
        or implement the trait inside the verus! macro / register the \
        implementation with `assume_specification`"
    ))
}

// Returns:
// - Ok(Ok(f)) on success
// - Ok(Err(())) to indicate that an error was reported via "emit",
//   but that the caller can proceed with additional checks to try to find additional errors
// - Err(...) to indicate that the caller should abort entirely
fn check_path_and_get_function<'a>(
    ctxt: &'a Ctxt,
    x: &Fun,
    disallow_private_access: Option<(&Visibility, &str)>,
    span: &crate::messages::Span,
    emit: &mut EmitErrorState,
) -> Result<Result<FunctionStub, ()>, VirErr> {
    fn is_proxy<'a>(ctxt: &'a Ctxt, path: &Path) -> Option<&'a Path> {
        // Linear scan, but this only happens if this uncommon error message triggers
        for (_, function) in ctxt.funs.iter() {
            match &function.x.proxy {
                Some(proxy) => {
                    if &proxy.x == path {
                        return Some(&function.x.name.path);
                    }
                }
                None => {}
            }
        }
        return None;
    }

    let f = match ctxt.funs.get(x) {
        Some(f) => Ok(f.clone()),
        None => {
            if let Some(actual_path) = is_proxy(ctxt, &x.path) {
                return Err(error(
                    span,
                    &format!(
                        "cannot call function `{:}` which is an artificial function for `assume_specification`; call `{:}` instead",
                        path_as_friendly_rust_name(&x.path),
                        path_as_friendly_rust_name(actual_path),
                    ),
                ));
            } else {
                let locally_defined = match ctxt.krate.external_fns.iter().find(|info| *info == x) {
                    Some(_) => true,
                    _ => false,
                };
                if let Some(method) = crate::def::trait_inherit_default_method_name(x) {
                    emit.emit_boundary_err(
                        x.path.clone(),
                        default_method_specification_error(span, method),
                    );
                    return Ok(Err(()));
                }
                let path_string = path_as_friendly_rust_name(&x.path);
                let err_str = if locally_defined {
                    format!(
                        "cannot use function `{:}` which is ignored because it is either declared outside the verus! macro or it is marked as `external`",
                        path_string
                    )
                } else {
                    format!(
                        "`{path_string:}` is not supported (note: you may be able to add a Verus specification to this function with `assume_specification`){:}",
                        if x.path.is_rust_std_path() {
                            " (note: the vstd library provides some specification for the Rust std library, but it is currently limited)"
                        } else {
                            ""
                        },
                    )
                };
                emit.emit_boundary_err(x.path.clone(), error(span, &err_str));
                Err(())
            }
        }
    };

    if let (Some((required_vis, reason)), Ok(f)) = (disallow_private_access, &f) {
        if !required_vis.at_least_as_restrictive_as(&f.x.visibility) {
            let kind = f.x.item_kind.to_string();
            let msg = format!("in {reason:}, cannot refer to private {kind:}");
            return Err(error(&span, msg));
        }
    }

    Ok(f)
}

fn check_datatype_access(
    ctxt: &Ctxt,
    path: &Path,
    disallow_private_access: Option<(&Visibility, &str)>,
    my_module: &Option<Path>,
    span: &Span,
    access_type: &str,
    emit: &mut EmitErrorState,
) -> Result<(), VirErr> {
    let dt = check_path_and_get_datatype(ctxt, path, span, emit)?;
    let Ok(dt) = dt else {
        // Found an error resolving dt; skip this and proceed to find more errors
        assert!(emit.has_fatal_errors());
        return Ok(());
    };
    match &dt.x.transparency {
        DatatypeTransparency::Never => {
            // This can only happen if the datatype is 'external_body'
            return Err(error_with_label(
                span,
                format!("disallowed: {:} for an opaque datatype", access_type),
                format!("this {:} is disallowed", access_type),
            )
            .secondary_label(
                &dt.span,
                "Verus treats this datatype as `opaque` because it is marked `external_body`",
            ));
        }
        DatatypeTransparency::WhenVisible(vis) => {
            let required_vis = if let Some((required_vis, _reason)) = disallow_private_access {
                required_vis.clone()
            } else {
                if my_module.is_none() {
                    return Ok(());
                }
                Visibility { restricted_to: my_module.clone() }
            };

            // Is the datatype *name* visible throughout the entire required area?
            if !required_vis.at_least_as_restrictive_as(&dt.x.visibility) {
                let visibility_module = dt.x.visibility.restricted_to.clone().unwrap();
                let mut er = error_with_label(
                    span,
                    format!("disallowed: {:} for a non-visible datatype", access_type),
                    format!("this {:} is disallowed because of non-visibility", access_type),
                )
                .secondary_label(
                    &dt.span,
                    format!(
                        "this datatype is only visible to `{:}`",
                        path_as_friendly_rust_name(&visibility_module)
                    ),
                );

                if let Some((_required_vis, reason)) = disallow_private_access {
                    let required_vis_str = match &required_vis.restricted_to {
                        None => "everywhere".to_string(),
                        Some(module) if module.segments.len() == 0 => format!(
                            "everywhere in the crate `{:}`",
                            path_as_friendly_rust_name(module)
                        ),
                        Some(module) => format!(
                            "everywhere in the module `{:}`",
                            path_as_friendly_rust_name(module)
                        ),
                    };
                    er = er.help(
                        format!("note that because this is a {:}, this {:} must be well-formed {:}, which is wider than `{:}`",
                            reason,
                            access_type,
                            required_vis_str,
                            path_as_friendly_rust_name(&visibility_module),
                        )
                    );
                }

                return Err(er);
            }

            // Is the datatype *transparent* throughout the entire required area?
            // (i.e., is the datatype body visible?)
            if !required_vis.at_least_as_restrictive_as(vis) {
                let transp_module = vis.restricted_to.clone().unwrap();
                let mut er = error_with_label(
                    span,
                    format!("disallowed: {:} for an opaque datatype", access_type),
                    format!("this {:} is disallowed because of datatype opaqueness", access_type),
                ).secondary_label(
                    &dt.span,
                    format!("Verus treats this datatype as `opaque` outside `{:}` (note that Verus always considers the most restrictive field for determining this)",
                            path_as_friendly_rust_name(&transp_module))
                );

                if let Some((_required_vis, reason)) = disallow_private_access {
                    let required_vis_str = match &required_vis.restricted_to {
                        None => "everywhere".to_string(),
                        Some(module) if module.segments.len() == 0 => format!(
                            "everywhere in the crate `{:}`",
                            path_as_friendly_rust_name(module)
                        ),
                        Some(module) => format!(
                            "everywhere in the module `{:}`",
                            path_as_friendly_rust_name(module)
                        ),
                    };
                    er = er.help(
                        format!("note that because this is a {:}, this {:} must be well-formed {:}, which is wider than `{:}`",
                            reason,
                            access_type,
                            required_vis_str,
                            path_as_friendly_rust_name(&transp_module),
                        )
                    );
                }

                return Err(er);
            }
        }
    }

    Ok(())
}

fn check_function_access<'a>(
    ctxt: &'a Ctxt,
    x: &Fun,
    disallow_private_access: Option<(&Visibility, &str)>,
    span: &crate::messages::Span,
    emit: &mut EmitErrorState,
) -> Result<(), VirErr> {
    match check_path_and_get_function(ctxt, x, disallow_private_access, span, emit) {
        Err(err) => Err(err),
        // Ok(Err(_)) case means an error was already emitted, so we can continue
        Ok(Ok(_)) | Ok(Err(_)) => Ok(()),
    }
}

fn check_one_expr(
    ctxt: &Ctxt,
    function: &Function,
    expr: &Expr,
    disallow_private_access: Option<(&Visibility, &str)>,
    area: Area,
    emit: &mut EmitErrorState,
    warn_config: &Option<WarningConfig>,
) -> Result<(), VirErr> {
    check_typ(ctxt, &expr.typ, &expr.span, emit)?;
    match &expr.x {
        ExprX::ConstVar(x, _) => {
            check_function_access(ctxt, x, disallow_private_access, &expr.span, emit)?;
        }
        ExprX::Call {
            target: CallTarget::Fun(kind, x, _, _, attrs),
            args: _,
            post_args: _,
            body: _,
        } => {
            if attrs.assume_external_allowed && !ctxt.funs.contains_key(x) {
                if ctxt.no_cheating && !ctxt.assumptions_allowed(function) {
                    return Err(error(
                        &expr.span,
                        "call via `externals_available_without_declaration` not allowed with `--no-cheating`",
                    ));
                }
                // allow missing function via AssumeExternal
                return Ok(());
            }
            let f =
                check_path_and_get_function(ctxt, x, disallow_private_access, &expr.span, emit)?;
            let Ok(f) = f else {
                // Found an error resolving f; skip this and proceed to find more errors
                assert!(emit.has_fatal_errors());
                return Ok(());
            };
            match kind {
                CallTargetKind::Static => {}
                CallTargetKind::ProofFn(..) => {}
                CallTargetKind::Dynamic => {}
                CallTargetKind::DynamicResolved { resolved: resolved_fun, .. } => {
                    if !f.x.kind.has_default() {
                        check_function_access(
                            ctxt,
                            resolved_fun,
                            disallow_private_access,
                            &expr.span,
                            emit,
                        )?;
                    }
                }
                CallTargetKind::ExternalTraitDefault => {}
            }
            if f.x.attrs.is_decrease_by {
                // a decreases_by function isn't a real function;
                // it's just a container for proof code that goes in the corresponding spec function
                return Err(error(
                    &expr.span,
                    "cannot call a `decreases_by`/`recommends_by` function directly",
                ));
            }
            if f.x.attrs.broadcast_forall && f.x.params.len() == 0 {
                // REVIEW: this is a rather arbitrary restriction due to ast_simplify's treatment of 0-argument functions.
                // When we generalize broadcast_forall, this restriction should be removed.
                return Err(error(
                    &expr.span,
                    "cannot call a `broadcast_forall` function with 0 arguments directly",
                ));
            }
        }
        ExprX::Ctor(Dt::Path(path), _variant, _fields, _update) => {
            check_datatype_access(
                ctxt,
                path,
                disallow_private_access,
                &function.x.owning_module,
                &expr.span,
                "constructor",
                emit,
            )?;
        }
        ExprX::UnaryOpr(
            UnaryOpr::Field(FieldOpr {
                datatype: Dt::Path(path),
                variant: _,
                field: _,
                get_variant: _,
                check: _,
            }),
            _,
        ) => {
            check_datatype_access(
                ctxt,
                path,
                disallow_private_access,
                &function.x.owning_module,
                &expr.span,
                "field expression",
                emit,
            )?;
        }
        ExprX::Multi(MultiOp::Chained(ops), _) => {
            if ops.len() < 1 {
                return Err(error(
                    &expr.span,
                    "chained inequalities must have at least one inequality",
                ));
            }
        }
        ExprX::OpenInvariant(_credit, _inv, _binder, body, _atomicity) => {
            assert_no_early_exit_in_inv_block(&body.span, body)?;
        }
        ExprX::AssertQuery { requires, ensures, proof, mode: _ } => {
            if function.x.attrs.nonlinear {
                return Err(error(
                    &expr.span,
                    "`assert_by_query` not allowed in `#[verifier::nonlinear]` functions",
                ));
            }

            let mut referenced = HashSet::new();
            for r in requires.iter() {
                referenced.extend(referenced_vars_expr(r).into_iter());
            }
            for r in ensures.iter() {
                referenced.extend(referenced_vars_expr(r).into_iter());
            }

            crate::ast_visitor::ast_visitor_check_with_scope_map(
                proof,
                &mut crate::ast_visitor::VisitorScopeMap::new(),
                &mut (),
                &mut |_, scope_map, e| match &e.x {
                    ExprX::Var(x) if !scope_map.contains_key(&x) && !referenced.contains(x) => {
                        Err(error(
                            &e.span,
                            format!("variable {} not mentioned in `requires`/`ensures`", x)
                                .as_str(),
                        ))
                    }
                    _ => Ok(()),
                },
                &mut |_, _, _| Ok(()),
                &mut |_, _, _| Ok(()),
                &mut |_, _, _, _| Ok(()),
                &mut |_, scope_map, p| match &p.x {
                    PlaceX::Local(x) if !scope_map.contains_key(&x) && !referenced.contains(x) => {
                        Err(error(
                            &p.span,
                            format!("variable {} not mentioned in `requires`/`ensures`", x)
                                .as_str(),
                        ))
                    }
                    _ => Ok(()),
                },
            )?;
        }
        ExprX::AssertAssume { is_assume, expr: inner_expr, .. } => {
            if ctxt.no_cheating && *is_assume && !ctxt.assumptions_allowed(function) {
                let mut msg =
                    error(&expr.span, "`assume`/`admit` not allowed with `--no-cheating`");
                if let Some(label) = ast_expr_get_proof_note(inner_expr) {
                    msg =
                        msg.proof_note_label(&expr.span, label.text.as_str(), label.is_custom_err);
                    if !label.is_custom_err {
                        emit.record_func_failed_proof_note(label.text.to_string());
                    }
                }
                emit.emit_deferred_err(msg);
            }
        }
        ExprX::AssertBy { ensure, vars, .. } => match &ensure.x {
            ExprX::Logical(crate::ast::LogicalOp::Implies, _, _) => {
                if !vars.is_empty() {
                    crate::messages::warning_maybe_if_in_local_crate(
                        warn_config,
                        &expr.span,
                        &WarningAllow::AssertForallImplication,
                        || "using ==> in `assert forall` does not currently assume the antecedent in the body; consider using `implies` instead of `==>`",
                        |msg| {
                            let msg = msg.help("if you didn't mean to assume the antecedent, we're very curious to hear why! To tell us, please open an issue on the Verus issue tracker on github with the title `Don't always make assert forall assume the antecedent`. If no one opens such an issue, we'll soon change the behavior of Verus to always assume the antecedent of the outermost implication");
                            emit.emit(VirErrAs::Warning(msg));
                        },
                    );
                }
            }
            _ => {}
        },
        ExprX::NonSpecClosure { params: _, ret: _, proof_fn_modes, .. } => {
            crate::closures::check_closure_well_formed(expr, proof_fn_modes.is_some())?;
        }
        ExprX::Fuel(f, fuel, is_broadcast_use) => {
            if ctxt.lookup.reveal_groups.contains(f) && *fuel == 1 {
                return Ok(());
            }
            let f = check_path_and_get_function(ctxt, f, None, &expr.span, emit)?;
            let Ok(f) = f else {
                // Found an error resolving f; skip this and proceed to find more errors
                assert!(emit.has_fatal_errors());
                return Ok(());
            };
            if *is_broadcast_use {
                if !f.x.attrs.broadcast_forall {
                    return Err(error(
                        &expr.span,
                        &format!("`broadcast use` statements require a broadcast proof fn",),
                    ));
                }
            } else {
                if f.x.mode != Mode::Spec {
                    return Err(error(
                        &expr.span,
                        &format!(
                            "reveal/fuel statements require a spec-mode function, got {:}-mode function",
                            f.x.mode
                        ),
                    ));
                }
                if *fuel > 1 && (f.x.mode != Mode::Spec || f.x.decreases_len == 0) {
                    return Err(error(
                        &expr.span,
                        "`reveal_with_fuel` statements require a spec function with a `decreases` clause",
                    ));
                }
                if let Some(my_module) = &function.x.owning_module {
                    if !is_body_visible_to(&f.x.body_visibility, my_module) {
                        return Err(error(
                            &expr.span,
                            format!(
                                "reveal/fuel statement is not allowed here because the function `{:}` is marked `closed` and thus its body is not visible here (note: `reveal` statements are intended for functions that are opaque, not functions that are closed)",
                                path_as_friendly_rust_name(&f.x.name.path),
                            ),
                        ));
                    }
                }
            }
        }
        ExprX::ExecFnByName(fun) => {
            let func =
                check_path_and_get_function(ctxt, fun, disallow_private_access, &expr.span, emit)?;
            let Ok(_func) = func else {
                // Found an error resolving f; skip this and proceed to find more errors
                assert!(emit.has_fatal_errors());
                return Ok(());
            };
        }
        ExprX::ProofInSpec(_) => {
            // At the moment, spec termination checking is the only place set up to handle
            // proofs properly.
            // Recommendation checks could also handle proof blocks in the future,
            // but they are not ready yet since ast_to_sst doesn't generate,
            // for example, assertions for "assert" for recommends.
            // (see https://github.com/verus-lang/verus/issues/692 )
            match (area, function.x.mode, function.x.decrease.len()) {
                (Area::Body, Mode::Spec, dec) if dec > 0 => {}
                _ => {
                    return Err(error(
                        &expr.span,
                        "Verus currently supports proof blocks inside spec code only for spec functions with `decreases`",
                    ));
                }
            }
        }
        ExprX::Header(header) => {
            return Err(error(
                &expr.span,
                format!(
                    "this Verus builtin header should go at the {:} (this is probably a Verus bug, unless you are manually writing calls to Verus builtin headers, which is unusual)",
                    header.location_for_diagnostic()
                ),
            ));
        }
        ExprX::Unary(UnaryOp::MutRefFinal(migrated), _) => {
            return Err(error(
                &expr.span,
                if *migrated {
                    "this `&mut` parameter must be dereferenced (either explicitly, as in `*x`, or implicitly, as in `x.field`); for more flexible mutable reference support, disable the backwards-compatibility (add `#[verifier::deprecated_postcondition_mut_ref_style(false)]` to the function)"
                } else {
                    "the result of `final` must be dereferenced (either explicitly, as in `*final(x)`, or implicitly, as in `final(x).field`)"
                },
            ));
        }
        ExprX::Match(_place, arms, _assert_irrefutable) => {
            for (i, arm) in arms.iter().enumerate() {
                // Error if the arm contains more than 1 of these 3 nontrivial features:
                let has_guard = !matches!(&arm.x.guard.x, ExprX::Const(Constant::Bool(true)));
                let has_or = crate::patterns::pattern_has_or(&arm.x.pattern);
                let has_ref_mut_binding = crate::patterns::pattern_find_mut_binding(&arm.x.pattern);

                if has_guard && has_or {
                    // This is nontrivial because we might need to evaluate the guard condition more than once
                    return Err(error(
                        &arm.x.pattern.span,
                        "Verus does not currently support a match arm containing both an or-pattern (|) and a match guard",
                    ));
                }
                if let Some(span) = has_ref_mut_binding {
                    if has_or {
                        // This probably isn't that bad to support
                        return Err(error(
                            &span,
                            "Verus does not currently support a pattern containing both an or-pattern (|) and a `ref mut` binding",
                        ));
                    }
                    if has_guard {
                        // This is complicated because we need to create a mutable borrow to evaluate
                        // the test condition, but the mutable borrow is immutable until it ends
                        return Err(error(
                            &span,
                            "Verus does not currently support a match arm containing both a match guard and a `ref mut` binding",
                        ));
                    }
                }

                // Error if the last arm has a guard (this would just be a warning from Rust)
                if i == arms.len() - 1 && has_guard {
                    return Err(error(
                        &arm.x.guard.span,
                        "Verus does not currently support a match where the last arm has a match guard (this would necessarily mean the entire arm is unreachable)",
                    ));
                }
            }
        }
        ExprX::Old(..) if function.x.mode == Mode::Spec => {
            return Err(error(
                &expr.span,
                "`old` is meaningless in spec functions",
            ).help("you can dereference the mutable reference normally to get the \"current\"/\"old\" value"));
        }
        ExprX::ShrRefStructWrap(_e1, _e2, t1, t2, variant_ident, field_ident) => {
            // The target must be the datatype itself (not &X, Box<X>, ...), since lifetime
            // checking looks up the field on this exact type
            let (dt, typ_args) = match &**t2 {
                TypX::Datatype(dt, typ_args, ..) => (dt, typ_args),
                _ => {
                    return Err(error(
                        &expr.span,
                        "second argument to `shr_ref_struct_wrap` should be a datatype",
                    ));
                }
            };
            let Dt::Path(path) = dt else {
                return Err(error(&expr.span, "`shr_ref_struct_wrap` not supported for tuples"));
            };
            check_datatype_access(
                ctxt,
                path,
                disallow_private_access,
                &function.x.owning_module,
                &expr.span,
                "`shr_ref_struct_wrap` operator",
                emit,
            )?;
            let datatype = ctxt.lookup.dts.get(path).unwrap();
            let variant = if datatype.x.variants.len() == 1 && **variant_ident == "" {
                &datatype.x.variants[0]
            } else {
                get_variant_or_err(&expr.span, &datatype.x.variants, variant_ident)?
            };
            let field = get_field_or_err(&expr.span, &variant.fields, field_ident)?;
            let field_typ = crate::sst_util::subst_typ_for_datatype(
                &datatype.x.typ_params,
                typ_args,
                &field.a.0,
            );
            // REVIEW: not robust to normalization
            if !types_equal(t1, &field_typ) {
                return Err(error(
                    &expr.span,
                    format!(
                        "shr_ref_struct_wrap: first argument of type `{:}` should match field type `{:}`",
                        typ_to_diagnostic_str(t1),
                        typ_to_diagnostic_str(&field_typ)
                    ),
                ));
            }
            if datatype.x.mode == Mode::Spec {
                return Err(error(
                    &expr.span,
                    "`shr_ref_struct_wrap` cannot target ghost-mode datatype",
                ));
            };
            if field.a.1 == Mode::Spec {
                return Err(error(
                    &expr.span,
                    "`shr_ref_struct_wrap` cannot target ghost-mode field",
                ));
            }
            for field in variant.fields.iter() {
                if &field.name != field_ident {
                    if field.a.1 != Mode::Spec
                        && !matches!(&*field.a.0, TypX::Decorate(TypDecoration::Ghost, ..))
                    {
                        return Err(error(
                            &expr.span,
                            format!(
                                "`shr_ref_struct_wrap` can only be applied when all other fields of the relevant variant are ghost-mode or of type `Ghost` (field `{:}` does not meet this requirement)",
                                field.name
                            ),
                        ));
                    }
                }
            }
        }
        _ => {}
    }
    Ok(())
}

fn check_one_stmt(_ctxt: &Ctxt, stmt: &Stmt) -> Result<(), VirErr> {
    match &stmt.x {
        StmtX::Decl { pattern, .. } => {
            let has_ref_mut_binding = crate::patterns::pattern_find_mut_binding(&pattern);
            if let Some(span) = has_ref_mut_binding {
                let has_or = crate::patterns::pattern_has_or(&pattern);
                if has_or {
                    return Err(error(
                        &span,
                        "Verus does not currently support a pattern containing both an or-pattern (|) and a `ref mut` binding",
                    ));
                }
            }
        }
        _ => {}
    }
    Ok(())
}

fn check_one_place(
    ctxt: &Ctxt,
    function: &Function,
    place: &Place,
    disallow_private_access: Option<(&Visibility, &str)>,
    _area: Area,
    emit: &mut EmitErrorState,
) -> Result<(), VirErr> {
    check_typ(ctxt, &place.typ, &place.span, emit)?;
    match &place.x {
        PlaceX::Field(
            FieldOpr { datatype: Dt::Path(path), variant: _, field: _, get_variant: _, check: _ },
            _,
        ) => {
            check_datatype_access(
                ctxt,
                path,
                disallow_private_access,
                &function.x.owning_module,
                &place.span,
                "field expression",
                emit,
            )?;
        }
        _ => {}
    }
    Ok(())
}

fn check_one_pattern(
    ctxt: &Ctxt,
    function: &Function,
    pattern: &Pattern,
    disallow_private_access: Option<(&Visibility, &str)>,
    emit: &mut EmitErrorState,
) -> Result<(), VirErr> {
    match &pattern.x {
        PatternX::Constructor(Dt::Path(path), _id, _binders) => {
            check_datatype_access(
                ctxt,
                path,
                disallow_private_access,
                &function.x.owning_module,
                &pattern.span,
                "pattern constructor",
                emit,
            )?;
            Ok(())
        }
        _ => Ok(()),
    }
}

#[allow(dead_code)]
#[derive(Clone, Copy)]
enum Area {
    PreState(&'static str),
    PostState,
    Body,
}

fn check_expr(
    ctxt: &Ctxt,
    function: &Function,
    expr: &Expr,
    disallow_private_access: Option<(&Visibility, &str)>,
    area: Area,
    emit: &mut EmitErrorState,
    warn_config: &Option<WarningConfig>,
) -> Result<(), VirErr> {
    let check_result = crate::ast_visitor::ast_visitor_check(
        expr,
        emit,
        &mut |emit, _scope_map, expr: &Arc<crate::ast::SpannedTyped<ExprX>>| {
            check_one_expr(ctxt, function, expr, disallow_private_access, area, emit, warn_config)
        },
        &mut |_emit, _scope_map, stmt| check_one_stmt(ctxt, stmt),
        &mut |emit, _scope_map, pattern: &Arc<crate::ast::SpannedTyped<PatternX>>| {
            check_one_pattern(ctxt, function, pattern, disallow_private_access, emit)
        },
        &mut |emit, _scope_map, typ, span| check_one_typ(ctxt, typ, span, emit),
        &mut |emit, _scope_map, place| {
            check_one_place(ctxt, function, place, disallow_private_access, area, emit)
        },
    );

    check_result
}

pub fn check_function(
    krate: &Krate,
    funs: Arc<HashMap<Fun, FunctionStub>>,
    lookup: Arc<WfLookup>,
    demote_trait_lookup: &DemoteTraitLookup,
    function: &Function,
    warning_ctx: &crate::context::WarningCtx,
    no_cheating: bool,
    no_verify: bool,
) -> (Result<PerFunctionCheckResults, WFErr>, Vec<VirErr>, Vec<VirErrAs>) {
    let mut emit = EmitErrorState {
        boundary_errors: IndexMap::new(),
        diags: vec![],
        func_failed_proof_notes: HashSet::new(),
        deferred_errors: vec![],
        dyn_compatability_checks: IndexMap::new(),
    };
    let wf = check_function_inner(
        krate,
        funs,
        lookup,
        demote_trait_lookup,
        function,
        &mut emit,
        warning_ctx,
        no_cheating,
        no_verify,
    );
    let res = match wf {
        Ok(()) if emit.boundary_errors.len() == 0 => Ok(PerFunctionCheckResults {
            func_failed_proof_notes: emit.func_failed_proof_notes,
            dyn_compatability_checks: Arc::new(emit.dyn_compatability_checks),
        }),
        _ => Err(WFErr {
            errors: match wf {
                Ok(()) => vec![],
                Err(e) => vec![e],
            },
            boundary_errors: emit.boundary_errors.into_iter().collect(),
            func_failed_proof_notes: emit.func_failed_proof_notes,
        }),
    };
    (res, emit.deferred_errors, emit.diags)
}

fn check_function_inner(
    krate: &Krate,
    funs: Arc<HashMap<Fun, FunctionStub>>,
    lookup: Arc<WfLookup>,
    demote_trait_lookup: &DemoteTraitLookup,
    function: &Function,
    emit: &mut EmitErrorState,
    warning_ctx: &crate::context::WarningCtx,
    no_cheating: bool,
    _no_verify: bool,
) -> Result<(), VirErr> {
    let ctxt = Ctxt { funs, lookup, krate, no_cheating };

    // TODO remove once `uninterp` is enforced for uninterpreted functions
    let Some(warn_config) = warning_ctx.fun_warn_configs.get(&function.x.name) else {
        panic!("missing warn_config for function {:?}", function.x.name);
    };

    if let Some(method) = method_if_not_demoted(demote_trait_lookup, function) {
        if let FunctionKind::TraitMethodImpl { trait_path, trait_typ_args, .. }
        | FunctionKind::ForeignTraitMethodImpl { trait_path, trait_typ_args, .. } =
            &function.x.kind
        {
            // trait_method_impl_typ_args relies on trait_typ_args being Self plus the trait generics
            if let Some(tr) = ctxt.lookup.merged_traits.trait_map.get(trait_path) {
                assert!(trait_typ_args.len() == tr.x.typ_params.len() + 1);
            }
        }
        if function.x.require.len() > 0 {
            return Err(error(
                &function.span,
                "trait method implementation cannot declare `requires` clauses; these can only be inherited from the trait declaration",
            ));
        }
        if function.x.mask_spec.is_some() {
            return Err(error(
                &function.span,
                "trait method implementation cannot declare an `opens_invariants` spec; this can only be inherited from the trait declaration",
            ));
        }
        if function.x.unwind_spec.is_some() {
            return Err(error(
                &function.span,
                "trait method implementation cannot declare an `unwind` specification; this can only be inherited from the trait declaration",
            ));
        }

        let orig_decl = ctxt.funs.get(&method).ok_or_else(|| {
            error(&function.span, "implementing a trait method that doesn't exist")
        })?;

        if matches!(orig_decl.x.body_visibility, BodyVisibility::Uninterpreted) {
            return Err(error(
                &function.span,
                "trait method implementation cannot be marked as `uninterp`",
            )
            .secondary_span(&orig_decl.span));
        }

        // An atomic specification (`atomically`) adds a last parameter, the atomic update, whose
        // type names a predicate type generated for this function. rustc compares an impl's
        // signature with the trait's (E0050, E0053) only when it checks the erased program, after
        // verification (and not at all with --no-lifetime). So nothing here would relate an
        // impl's atomic specification (its own predicate type) to the trait's, which is all that
        // callers through the trait establish.
        if function.x.atomic_update.is_some() {
            return Err(error(
                &function.span,
                "trait method implementation cannot declare an atomic specification (`atomically`)",
            )
            .secondary_span(&orig_decl.span));
        }
        // modes and later passes assume that the impl's parameters match the declaration's.
        // Before rustc checks the erased program, they can differ because of an atomic
        // specification on the declaration (a provided method), or because of an ordinary
        // mismatch that rustc would report only later.
        let (n_impl, n_decl) = (function.x.params.len(), orig_decl.x.params.len());
        if n_impl != n_decl {
            let decl_atomic = n_decl == n_impl + 1
                && orig_decl.x.params.last().is_some_and(|p| {
                    matches!(&*undecorate_typ(&p.x.typ), TypX::Datatype(Dt::Path(path), _, _)
                        if *path == crate::def::au_type_path())
                });
            let msg = if decl_atomic {
                "trait method implementation cannot override a trait method that has an atomic specification (`atomically`)".to_string()
            } else {
                let s = if n_impl == 1 { "" } else { "s" };
                format!(
                    "trait method implementation has {n_impl} parameter{s}, but the trait method declaration has {n_decl}"
                )
            };
            return Err(error(&function.span, msg).secondary_span(&orig_decl.span));
        }

        if orig_decl.x.attrs.impls_cannot_extend_spec {
            if function.x.ensure.0.len() + function.x.ensure.1.len() > 0 {
                return Err(error(
                    &function.span,
                    "trait method implementation cannot declare `ensures` clauses because the trait declaration is marked `impls_cannot_extend_spec`",
                ));
            }
            // (a `returns` clause becomes an `ensures` clause in ast_simplify)
            if function.x.returns.is_some() {
                return Err(error(
                    &function.span,
                    "trait method implementation cannot declare a `returns` clause because the trait declaration is marked `impls_cannot_extend_spec`",
                ));
            }
        }

        if orig_decl.x.returns && function.x.returns.is_some() {
            return Err(error(
                &function.span,
                "a `returns` clause cannot be declared on both a trait method implementation and its declaration",
            ).secondary_span(&orig_decl.span));
        }
    } else {
    }
    if function.x.attrs.impls_cannot_extend_spec {
        if !matches!(&function.x.kind, FunctionKind::TraitMethodDecl { .. })
            || function.x.mode != Mode::Exec
        {
            return Err(error(
                &function.span,
                "only exec trait methods can be marked `impls_cannot_extend_spec`",
            ));
        }
        if function.x.ensure.1.len() > 0 {
            return Err(error(
                &function.span,
                "`impls_cannot_extend_spec` functions cannot use `default_ensures`",
            ));
        }
    }
    if let FunctionKind::TraitMethodDecl { has_default: false, .. } = &function.x.kind {
        if function.x.attrs.exec_allows_no_decreases_clause {
            return Err(error(
                &function.span,
                "trait method declaration cannot declare `exec_allows_no_decreases_clause`",
            ));
        }
    }

    if function.x.attrs.is_decrease_by {
        match function.x.kind {
            FunctionKind::Static => {}
            FunctionKind::TraitMethodDecl { .. }
            | FunctionKind::TraitMethodImpl { .. }
            | FunctionKind::ForeignTraitMethodImpl { .. } => {
                return Err(error(
                    &function.span,
                    "`decreases_by`/`recommends_by` function cannot be a trait method",
                ));
            }
        }
        if function.x.mode != Mode::Proof {
            return Err(error(
                &function.span,
                "`decreases_by`/`recommends_by` function must have mode proof",
            ));
        }

        if function.x.mode != Mode::Exec && typ_contains_opaque(&function.x.outer_ret.x.typ) {
            return Err(error(
                &function.x.outer_ret.span,
                format!("`impl Trait` types are not supported in {} mode", function.x.mode),
            ));
        }

        if function.x.decrease.len() != 0 {
            return Err(error(
                &function.span,
                "`decreases_by`/`recommends_by` function cannot have its own `decreases` clause",
            ));
        }
        if function.x.require.len() != 0 {
            return Err(error(
                &function.span,
                "`decreases_by`/`recommends_by` function cannot have `requires` clauses (use `decreases ... when` in the spec function instead)",
            ));
        }
        if function.x.ensure.0.len() + function.x.ensure.1.len() != 0 {
            return Err(error(
                &function.span,
                "`decreases_by`/`recommends_by` function cannot have `ensures` clauses",
            ));
        }
        if function.x.returns.is_some() {
            return Err(error(
                &function.span,
                "`decreases_by`/`recommends_by` function cannot have `returns` clauses",
            ));
        }
        if !is_unit(&function.x.outer_ret.x.typ) {
            return Err(error(
                &function.span,
                "`decreases_by`/`recommends_by` function cannot have a return value",
            ));
        }
    }

    if function.x.decrease_by.is_some() {
        if function.x.mode != Mode::Spec {
            return Err(error(
                &function.span,
                "only spec functions can use `decreases_by`/`recommends_by`",
            ));
        }
    }

    let outer_ret_name = user_local_name(&function.x.outer_ret.x.name);
    let inner_ret_name = user_local_name(&function.x.inner_ret.x.name);
    for p in function.x.params.iter() {
        check_typ(&ctxt, &p.x.typ, &p.span, emit)?;
        let param_name = user_local_name(&p.x.name);
        if param_name == outer_ret_name || param_name == inner_ret_name {
            return Err(error(
                &p.span,
                "parameter name cannot be the same as the return value name",
            ));
        }
    }
    check_typ(&ctxt, &function.x.outer_ret.x.typ, &function.x.outer_ret.span, emit)?;
    check_typ(&ctxt, &function.x.inner_ret.x.typ, &function.x.inner_ret.span, emit)?;
    if !function.x.attrs.is_async {
        assert!(function.x.outer_ret.x.name == function.x.inner_ret.x.name);
        assert!(types_equal(&function.x.outer_ret.x.typ, &function.x.inner_ret.x.typ));
    } else {
        assert!(function.x.outer_ret.x.name != function.x.inner_ret.x.name);
    }

    if function.x.attrs.inline {
        if function.x.mode != Mode::Spec {
            return Err(error(&function.span, "`inline` is only allowed for `spec` functions"));
        }
        // make sure we don't leak private bodies by inlining
        if BodyVisibility::Visibility(function.x.visibility.clone()) != function.x.body_visibility {
            // TODO error message could be improved
            return Err(error(
                &function.span,
                "`inline` is only allowed for private or `open spec` functions",
            ));
        }
        if function.x.decrease.len() != 0 {
            return Err(error(&function.span, "`inline` functions cannot be recursive"));
        }
        if function.x.body.is_none() {
            return Err(error(&function.span, "`inline` functions must have a body"));
        }
    }

    if function.x.attrs.atomic {
        if function.x.mode != Mode::Exec {
            return Err(error(&function.span, "`atomic` only makes sense on an `exec` function"));
        }
        match function.x.kind {
            FunctionKind::TraitMethodDecl { .. } | FunctionKind::TraitMethodImpl { .. } => {
                return Err(error(&function.span, "`atomic` not supported for trait methods"));
            }
            FunctionKind::Static | FunctionKind::ForeignTraitMethodImpl { .. } => {
                // ok
            }
        }
    }
    if function.x.mask_spec.is_some() && function.x.mode == Mode::Spec {
        return Err(error(&function.span, "invariants cannot be opened in spec functions"));
    }
    if function.x.unwind_spec.is_some() && function.x.mode != Mode::Exec {
        return Err(error(
            &function.span,
            "an `unwind` specification can only be given on exec functions",
        ));
    }
    if function.x.attrs.broadcast_forall {
        if function.x.mode != Mode::Proof {
            return Err(error(&function.span, "broadcast function must be declared as proof"));
        }
        if !is_unit(&function.x.outer_ret.x.typ) {
            return Err(error(&function.span, "broadcast function cannot have return type"));
        }
        for param in function.x.params.iter() {
            if param.x.mode != Mode::Spec {
                return Err(error(&function.span, "broadcast function must have spec parameters"));
            }
        }
    }

    if (function.x.attrs.bit_vector
        && (function.x.attrs.nonlinear || function.x.attrs.integer_ring))
        || (!function.x.attrs.bit_vector
            && function.x.attrs.nonlinear
            && function.x.attrs.integer_ring)
    {
        return Err(error(
            &function.span,
            "select at most one verifier attribute: `integer_ring`, `nonlinear`, `bit_vector`",
        ));
    }

    if function.x.attrs.bit_vector {
        if function.x.mode != Mode::Proof {
            return Err(error(&function.span, "`bit_vector` function must be declared as proof"));
        }
        if let Some(body) = &function.x.body {
            crate::ast_visitor::expr_visitor_check(body, &mut |_scope_map, expr| {
                match &expr.x {
                    ExprX::Block(_, _) => {}
                    _ => {
                        return Err(error(
                            &function.span,
                            "`bit_vector` function cannot have a body",
                        ));
                    }
                }
                Ok(())
            })?;
        }
        for p in function.x.params.iter() {
            match *p.x.typ {
                TypX::Bool | TypX::Int(_) | TypX::Boxed(_) => {}
                _ => {
                    return Err(error(
                        &p.span,
                        "`bit_vector` function parameters must have type `bool` or an integer type (e.g., `u64` or `int`)",
                    ));
                }
            }
        }
    }

    #[cfg(not(feature = "singular"))]
    if function.x.attrs.integer_ring && !_no_verify {
        return Err(error(
            &function.span,
            "please cargo build with `--features singular` to use `integer_ring` attribute",
        ));
    }

    if function.x.attrs.exec_assume_termination
        && ctxt.no_cheating
        && !ctxt.assumptions_allowed(function)
    {
        let msg = error(
            &function.span,
            "`#[verifier::assume_termination]` not allowed with `--no-cheating`",
        );
        emit.emit_deferred_err(msg);
    }

    if function.x.attrs.assume_compatibility_with_trait_spec
        && ctxt.no_cheating
        && !ctxt.assumptions_allowed(function)
    {
        let msg = error(
            &function.span,
            "`#[verifier::assume_compatibility_with_trait_spec]` not allowed with `--no-cheating`",
        );
        emit.emit_deferred_err(msg);
    }

    #[cfg(feature = "singular")]
    if function.x.attrs.integer_ring {
        let _ = match std::env::var("VERUS_SINGULAR_PATH") {
            Ok(_) => {}
            Err(_) => {
                return Err(error(
                    &function.span,
                    "please provide `VERUS_SINGULAR_PATH` to use `integer_ring` attribute",
                ));
            }
        };

        if function.x.mode != Mode::Proof {
            return Err(error(&function.span, "`integer_ring` mode must be declared as proof"));
        }
        if let Some(body) = &function.x.body {
            crate::ast_visitor::expr_visitor_check(body, &mut |_scope_map, expr| {
                match &expr.x {
                    ExprX::Block(_, _) => {}
                    _ => {
                        return Err(error(
                            &function.span,
                            "`integer_ring` mode cannot have a body",
                        ));
                    }
                }
                Ok(())
            })?;
        }
        for p in function.x.params.iter() {
            match *undecorate_typ(&p.x.typ) {
                TypX::Int(crate::ast::IntRange::Int) => {}
                TypX::Boxed(_) => {}
                _ => {
                    return Err(error(
                        &p.span,
                        "`integer_ring` proof's parameters should all be int type",
                    ));
                }
            }
        }
        if !is_unit(&function.x.outer_ret.x.typ) {
            return Err(error(
                &function.span,
                "`integer_ring` mode function cannot have a return value",
            ));
        }
        for req in function.x.require.iter() {
            crate::ast_visitor::expr_visitor_check(req, &mut |_scope_map, expr| {
                match *undecorate_typ(&expr.typ) {
                    TypX::Int(crate::ast::IntRange::Int) => {}
                    TypX::Int(_) => {
                        if let ExprX::Const(..) = &expr.x {
                            return Ok(());
                        } else {
                            return Err(error(
                                &req.span,
                                "`integer_ring` mode's expressions should be `int`/`bool` type",
                            ));
                        }
                    }
                    TypX::Bool => {}
                    TypX::Boxed(_) => {}
                    _ => {
                        return Err(error(
                            &req.span,
                            "`integer_ring` mode's expressions should be `int`/`bool` type",
                        ));
                    }
                }
                Ok(())
            })?;
        }
        for ens in function.x.ensure.0.iter().chain(function.x.ensure.1.iter()) {
            crate::ast_visitor::expr_visitor_check(ens, &mut |_scope_map, expr| {
                match *undecorate_typ(&expr.typ) {
                    TypX::Int(crate::ast::IntRange::Int) => {}
                    TypX::Int(_) => {
                        if let ExprX::Const(..) = &expr.x {
                            return Ok(());
                        } else {
                            return Err(error(
                                &ens.span,
                                "`integer_ring` mode's expressions should be `int`/`bool` type",
                            ));
                        }
                    }
                    TypX::Bool => {}
                    TypX::Boxed(_) => {}
                    _ => {
                        return Err(error(
                            &ens.span,
                            "`integer_ring` mode's expressions should be `int`/`bool` type",
                        ));
                    }
                }
                Ok(())
            })?;
        }
        if let Some(r) = &function.x.returns {
            return Err(error(&r.span, "`integer_ring` should not have a `returns` clause"));
        }
    }

    if function.x.is_main() && function.x.mode != Mode::Exec {
        return Err(error(&function.span, "`main` function must be `exec`"));
    }

    // These should be true by construction in Rust->VIR; sanity check them here.
    if let crate::ast::BodyVisibility::Visibility(vis) = &function.x.body_visibility {
        if !vis.at_least_as_restrictive_as(&function.x.visibility) {
            crate::internal_err!(
                function.span.clone(),
                "the function body is more public than the function itself"
            );
        }
        match &function.x.opaqueness {
            Opaqueness::Opaque => {}
            Opaqueness::Revealed { visibility } => {
                if !visibility.at_least_as_restrictive_as(vis) {
                    crate::internal_err!(
                        function.span.clone(),
                        "the function reveal scope is more public the function body"
                    );
                }
            }
        }
    }

    for req in function.x.require.iter() {
        let msg = "`requires` clause of public function";
        let disallow_private_access = Some((&function.x.visibility, msg));
        check_expr(
            &ctxt,
            function,
            req,
            disallow_private_access,
            Area::PreState("requires"),
            emit,
            warn_config,
        )?;
    }
    for ens in function.x.ensure.0.iter().chain(function.x.ensure.1.iter()) {
        let msg = "`ensures` clause of public function";
        let disallow_private_access = Some((&function.x.visibility, msg));
        check_expr(
            &ctxt,
            function,
            ens,
            disallow_private_access,
            Area::PostState,
            emit,
            warn_config,
        )?;
    }
    if let Some(r) = &function.x.returns {
        if typ_contains_opaque(&function.x.inner_ret.x.typ) {
            return Err(error(
                &r.span,
                "`returns` clause is not allowed for function that returns an `impl Trait` type",
            )
            .secondary_label(
                &function.span,
                format!(
                    "this function returns `{}`",
                    typ_to_diagnostic_str(&function.x.inner_ret.x.typ)
                ),
            ));
        }

        if !types_equal(&undecorate_typ(&r.typ), &undecorate_typ(&function.x.inner_ret.x.typ)) {
            return Err(error(
                &r.span,
                "type of `returns` clause does not match function return type",
            )
            .secondary_label(
                &function.span,
                format!(
                    "this function returns `{}`",
                    typ_to_diagnostic_str(&function.x.inner_ret.x.typ)
                ),
            )
            .secondary_label(
                &r.span,
                format!("the `returns` clause has type `{}`", typ_to_diagnostic_str(&r.typ)),
            ));
        }

        let msg = "`requires` clause of public function";
        let disallow_private_access = Some((&function.x.visibility, msg));
        check_expr(
            &ctxt,
            function,
            r,
            disallow_private_access,
            Area::PreState("returns"),
            emit,
            warn_config,
        )?;
    }
    match &function.x.mask_spec {
        None => {}
        Some(MaskSpec::InvariantOpens(_span, es) | MaskSpec::InvariantOpensExcept(_span, es)) => {
            for expr in es.iter() {
                let msg = "`opens_invariants` clause of public function";
                let disallow_private_access = Some((&function.x.visibility, msg));
                check_expr(
                    &ctxt,
                    function,
                    expr,
                    disallow_private_access,
                    Area::PreState("`opens_invariants` clause"),
                    emit,
                    warn_config,
                )?;
            }
        }
        Some(MaskSpec::InvariantOpensSet(expr)) => {
            let msg = "`opens_invariants` clause of public function";
            let disallow_private_access = Some((&function.x.visibility, msg));
            check_expr(
                &ctxt,
                function,
                expr,
                disallow_private_access,
                Area::PreState("`opens_invariants` clause"),
                emit,
                warn_config,
            )?
        }
    }
    match &function.x.unwind_spec {
        None | Some(UnwindSpec::MayUnwind | UnwindSpec::NoUnwind) => {}
        Some(UnwindSpec::NoUnwindWhen(expr)) => {
            let msg = "`unwind` clause of public function";
            let disallow_private_access = Some((&function.x.visibility, msg));
            check_expr(
                &ctxt,
                function,
                expr,
                disallow_private_access,
                Area::PreState("`opens_invariants` clause"),
                emit,
                warn_config,
            )?;
        }
    }
    for expr in function.x.decrease.iter() {
        let msg = "`decreases` clause of public function";
        let disallow_private_access = Some((&function.x.visibility, msg));
        check_expr(
            &ctxt,
            function,
            expr,
            disallow_private_access,
            Area::PreState("decreases clause"),
            emit,
            warn_config,
        )?;
    }
    if let Some(expr) = &function.x.decrease_when {
        let msg = "`when` clause of public function";
        let disallow_private_access = Some((&function.x.visibility, msg));
        if function.x.mode != Mode::Spec {
            return Err(error(
                &function.span,
                "only spec functions can use `decreases ... when` (use `requires` for proof/exec functions)",
            ));
        }
        if function.x.decrease.len() == 0 {
            return Err(error(
                &function.span,
                "`decreases ... when` can only be used when there is a `decreases` clause (use `recommends` for nonrecursive functions)",
            ));
        }
        check_expr(
            &ctxt,
            function,
            expr,
            disallow_private_access,
            Area::PreState("when clause"),
            emit,
            warn_config,
        )?;
    }

    if function.x.mode == Mode::Exec
        && (function.x.decrease.len() > 0 || function.x.decrease_by.is_some())
        && (function.x.attrs.exec_assume_termination
            || function.x.attrs.exec_allows_no_decreases_clause)
    {
        crate::messages::warning_maybe_if_in_local_crate(
            warn_config,
            &function.span,
            &WarningAllow::DecreasesWhenExecAllowsNoDecreasesClause,
            || "if `exec_allows_no_decreases_clause` is set, decreases checks in exec functions do not guarantee termination of functions with loops",
            |msg| emit.emit(VirErrAs::Warning(msg)),
        );
    }

    for f in function.x.hidden.iter() {
        if ctxt.lookup.reveal_groups.contains(f) {
            continue;
        }
        let Ok(f) = check_path_and_get_function(&ctxt, f, None, &function.span, emit)? else {
            continue;
        };
        if f.x.mode != Mode::Spec && !f.x.attrs.broadcast_forall {
            return Err(error(
                &function.span,
                format!(
                    "hide statements require a spec-mode function, but `{:}` is {:}-mode",
                    path_as_friendly_rust_name(&f.x.name.path),
                    f.x.mode
                ),
            ));
        }
    }

    if let Some(body) = &function.x.body {
        let BodyVisibility::Visibility(body_visibility) = &function.x.body_visibility else {
            internal_err!(function.span.clone(), "an uninterpreted function cannot have a body");
        };
        // Check that public, non-abstract spec function bodies don't refer to private items:
        let disallow_private_access = if function.x.mode == Mode::Spec {
            let msg = "pub open spec function";
            Some((body_visibility, msg))
        } else {
            None
        };
        check_expr(&ctxt, function, body, disallow_private_access, Area::Body, emit, warn_config)?;
    }

    if function.x.attrs.is_type_invariant_fn {
        if function.x.mode != Mode::Spec {
            return Err(error(
                &function.span,
                "`#[verifier::type_invariant]` function must be `spec`",
            ));
        }
        if !matches!(&*function.x.outer_ret.x.typ, TypX::Bool) {
            return Err(error(
                &function.span,
                "`#[verifier::type_invariant]` function must return `bool`",
            ));
        }
        if !matches!(function.x.kind, FunctionKind::Static) {
            return Err(error(
                &function.span,
                "`#[verifier::type_invariant]` function cannot be a trait method",
            ));
        }

        // Not strictly needed, but probably a mistake on the user's part
        if function.x.decrease_when.is_some() {
            return Err(error(
                &function.span,
                "`#[verifier::type_invariant]` function cannot have a `when` clause (consider adding it as a conjunct in the body)",
            ));
        }
        if function.x.require.len() > 0 {
            return Err(error(
                &function.span,
                "`#[verifier::type_invariant]` function cannot have a `recommends` clause (consider adding it as a conjunct in the body)",
            ));
        }
    }

    for (claimed, name) in [
        (function.x.attrs.writes_no_tracked_memory, "writes_no_tracked_memory"),
        (function.x.attrs.returns_permission_place, "returns_permission_place"),
        (function.x.attrs.only_runs_its_closure, "only_runs_its_closure"),
    ] {
        if !claimed {
            continue;
        }
        // A trusted claim about a body that Verus does not verify, like the rest of such a
        // function's specification (an impl's method claims it for that impl; a trait's method
        // declaration cannot claim it for all impls)
        let unverified_body = function.x.attrs.is_external_body
            || (function.x.proxy.is_some() && function.x.body.is_none());
        if function.x.mode != Mode::Exec
            || !unverified_body
            || !matches!(
                function.x.kind,
                FunctionKind::Static
                    | FunctionKind::TraitMethodImpl { .. }
                    | FunctionKind::ForeignTraitMethodImpl { .. }
            )
        {
            return Err(error(
                &function.span,
                format!(
                    "`#[verifier::{name}]` is only allowed on an `exec` function that is not a trait method declaration and whose body Verus does not verify (an `assume_specification`, or an `external_body` function or impl method)"
                ),
            ));
        }
        // (a claim about vstd's `thread::spawn` and `JoinHandle::join`, which tcb.md describes and
        // which a reader can check against those functions: not for other crates' functions)
        if name == "only_runs_its_closure" && !in_vstd(function) {
            return Err(error(
                &function.span,
                "`#[verifier::only_runs_its_closure]` is only allowed on functions of vstd (`thread::spawn` and `JoinHandle::join`)",
            ));
        }
        if ctxt.no_cheating && !ctxt.assumptions_allowed(function) {
            let msg = error(
                &function.span,
                format!("`#[verifier::{name}]` not allowed with `--no-cheating`"),
            );
            emit.emit_deferred_err(msg);
        }
    }

    if ctxt.no_cheating
        && (function.x.attrs.is_external_body || function.x.proxy.is_some())
        && !ctxt.assumptions_allowed(function)
    {
        let msg = error(
            &function.span,
            "`external_body`/`assume_specification` not allowed with `--no-cheating`",
        );
        emit.emit_deferred_err(msg);
    }

    if function.x.attrs.is_drop {
        if !function.x.require.is_empty() {
            return Err(error(
                &function.span,
                "`requires` clauses are not allowed on `Drop` implementations",
            ));
        }
        if !matches!(&function.x.mask_spec, Some(crate::ast::MaskSpec::InvariantOpens(_span, es)) if es.len() == 0)
        {
            return Err(error(
                &function.span,
                "a `Drop` implementation must be marked `opens_invariants none`",
            ));
        }
        if !matches!(&function.x.unwind_spec, Some(crate::ast::UnwindSpec::NoUnwind)) {
            return Err(error(
                &function.span,
                "a `Drop` implementation must be marked `no_unwind`",
            ));
        }
    }

    Ok(())
}

fn check_datatype(ctxt: &Ctxt, dt: &Datatype, emit: &mut EmitErrorState) -> Result<(), VirErr> {
    for variant in dt.x.variants.iter() {
        for field in variant.fields.iter() {
            let typ = &field.a.0;
            check_typ(ctxt, typ, &dt.span, emit)?;

            if dt.x.mode == Mode::Exec && field.a.1 != Mode::Exec {
                let (wrapper, mode) = match field.a.1 {
                    Mode::Spec => ("Ghost", "ghost"),
                    Mode::Proof => ("Tracked", "tracked"),
                    Mode::Exec => unreachable!(),
                };
                emit.diags.push(VirErrAs::Warning(error(
                    &dt.span,
                    "field in an exec-mode datatype cannot have a mode qualifier; this will eventually be a hard error",
                )
                .help(format!("try using the `{wrapper:}` type to embed {mode:} data in an exec-mode struct"))
                .help("if you meant for the datatype to be only used in ghost code, mark it `ghost struct` or `tracked struct`")
                ));
            }
        }
    }

    if dt.x.user_defined_invariant_fn.is_some() {
        if dt.x.proxy.is_some() {
            return Err(error(
                &dt.span,
                "`#[verifier::type_invariant]` cannot be applied to a datatype that uses `#[verifier::external_type_specification]`",
            ));
        }
        match &dt.x.transparency {
            DatatypeTransparency::Never => {}
            DatatypeTransparency::WhenVisible(vis) => {
                if vis.is_public() {
                    return Err(error(
                        &dt.span,
                        "a struct with a `#[verifier::type_invariant]` cannot have any fields public to the crate",
                    ));
                }
            }
        }
    }

    // I actually think it's impossible to trigger this, at least when the datatype's public
    // signature is well-formed (i.e., Verus recognizes all trait bounds, etc.)
    // See the notes in `get_sized_constraint` in rust_to_vir_adts.rs.
    if let Some(sized_constraint) = &dt.x.sized_constraint {
        match check_typ(ctxt, sized_constraint, &dt.span, emit) {
            Ok(()) => {}
            Err(e) => {
                let typ_args = Arc::new(
                    dt.x.typ_params
                        .iter()
                        .map(|(id, _)| Arc::new(TypX::TypParam(id.clone())))
                        .collect::<Vec<_>>(),
                );
                let t = Arc::new(TypX::Datatype(dt.x.name.clone(), typ_args, Arc::new(vec![])));
                let e = e.help(format!(
                    "this type appears in the implicit trait bound, `{:}: Sized where {:}: Sized`",
                    typ_to_diagnostic_str(&t),
                    typ_to_diagnostic_str(sized_constraint)
                ));
                return Err(e);
            }
        }
    }

    Ok(())
}

fn check_functions_match(
    msg: &str,
    check_names: bool,
    check_modes: bool,
    check_return: bool,
    f1: &Function,
    f2: &Function,
) -> Result<(), VirErr> {
    if f1.x.typ_params.len() != f2.x.typ_params.len() {
        return Err(crate::messages::error(
            &f1.span,
            format!("{msg} function should have the same type parameters"),
        )
        .secondary_span(&f2.span));
    }
    if f1.x.typ_bounds.len() != f2.x.typ_bounds.len() {
        return Err(crate::messages::error(
            &f1.span,
            format!("{msg} function should have the same type bounds"),
        )
        .secondary_span(&f2.span));
    }
    for (x1, x2) in f1.x.typ_params.iter().zip(f2.x.typ_params.iter()) {
        if x1 != x2 {
            return Err(crate::messages::error(
                &f1.span,
                format!("{msg} function should have the same type bounds"),
            )
            .secondary_span(&f2.span));
        }
    }
    for (b1, b2) in f1.x.typ_bounds.iter().zip(f2.x.typ_bounds.iter()) {
        if !crate::ast_util::generic_bounds_equal(&b1, &b2) {
            return Err(crate::messages::error(
                &f1.span,
                format!("{msg} function should have the same type bounds"),
            )
            .secondary_span(&f2.span));
        }
    }
    if f1.x.params.len() != f2.x.params.len() {
        return Err(crate::messages::error(
            &f1.span,
            format!("{msg} function should have the same number of parameters"),
        )
        .secondary_span(&f2.span));
    }
    for (pp, fp) in f1.x.params.iter().zip(f2.x.params.iter()) {
        if !crate::ast_util::params_equal_opt(&pp, &fp, check_names, check_modes) {
            return Err(crate::messages::error(
                &pp.span,
                format!("{msg} function should have the same parameters"),
            )
            .secondary_span(&fp.span));
        }
    }
    if check_return {
        if !crate::ast_util::params_equal_opt(
            &f1.x.outer_ret,
            &f2.x.outer_ret,
            check_names,
            check_modes,
        ) {
            return Err(crate::messages::error(
                &f1.x.outer_ret.span,
                format!("{msg} function should have the same return types"),
            )
            .secondary_span(&f2.x.outer_ret.span));
        }
    }
    Ok(())
}

/// Construct an error message for when our Krate has two functions of the same name.
/// If this happen it's probably either:
///  (i) an issue with our conversion from rust paths to VIR paths not being injective
///  (ii) the user's use of external_fn_specification/assume_specification resulting in overlap
///  (iii) an existing issue related to traits
pub fn func_conflict_error(function1: &FunctionStub, function2: &FunctionStub) -> Message {
    let add_label = |err: Message, function: &FunctionStub| match &function.x.proxy {
        Some(proxy) => {
            err.primary_label(&proxy.span, "specification declared via `assume_specification`")
        }
        None => err.primary_label(&function.span, "declared here (and not marked as `external`)"),
    };

    let err = crate::messages::error_bare(format!(
        "duplicate specification for `{:}`",
        crate::ast_util::path_as_friendly_rust_name(&function1.x.name.path)
    ));
    let err = add_label(err, function1);
    let err = add_label(err, function2);
    err
}

/// Similar to above, for datatypes
fn datatype_conflict_error(dt1: &Datatype, dt2: &Datatype) -> Message {
    let add_label = |err: Message, dt: &Datatype| match &dt.x.proxy {
        Some(proxy) => err
            .primary_label(&proxy.span, "specification declared via `external_type_specification`"),
        None => err.primary_label(&dt.span, "declared here (and not marked as `external`)"),
    };

    let err = crate::messages::error_bare(format!(
        "duplicate specification for `{:}`",
        crate::ast_util::dt_as_friendly_rust_name(&dt1.x.name)
    ));
    let err = add_label(err, dt1);
    let err = add_label(err, dt2);
    err
}

pub(crate) fn trait_conflict_error(tr1: &Trait, tr2: &Trait, msg: &str) -> Message {
    let add_label = |err: Message, tr: &Trait| match &tr.x.proxy {
        Some(proxy) => err.primary_label(
            &proxy.span,
            "specification declared via `external_trait_specification`",
        ),
        None => err.primary_label(&tr.span, "declared here (and not marked as `external`)"),
    };

    let err = crate::messages::error_bare(format!(
        "{msg} `{:}`",
        crate::ast_util::path_as_friendly_rust_name(&tr1.x.name)
    ));
    let err = add_label(err, tr1);
    let err = add_label(err, tr2);
    err
}

fn check_broadcast_groups(krate: &Krate) -> Result<(), VirErr> {
    let mut reveal_group_default = None;
    for group in krate.reveal_groups.iter() {
        if group.x.broadcast_use_by_default_when_this_crate_is_imported.is_some() {
            if let Some(prev) = reveal_group_default {
                let err = error(
                    &group.span,
                    "only one `broadcast_use_by_default_when_this_crate_is_imported` is allowed",
                );
                let err = err.primary_span(&prev);
                return Err(err);
            }
            reveal_group_default = Some(group.span.clone());
        }
    }
    Ok(())
}

fn to_wf(v: VirErr) -> WFErr {
    WFErr { errors: vec![v], boundary_errors: vec![], func_failed_proof_notes: HashSet::new() }
}

fn check_conflicts(
    krate: &Krate,
    other_crates: &[Krate],
) -> Result<HashMap<Path, Datatype>, VirErr> {
    let mut dts: HashMap<Path, Datatype> = HashMap::new();
    for datatype in
        krate.datatypes.iter().chain(other_crates.iter().flat_map(|k| k.datatypes.iter()))
    {
        let path = match &datatype.x.name {
            Dt::Path(p) => p,
            Dt::Tuple(_) => {
                panic!("Verus Internal Error: Dt::Tuple not expected in well_formed.rs")
            }
        };
        match dts.get(path) {
            Some(other_datatype) => {
                return Err(datatype_conflict_error(datatype, other_datatype));
            }
            None => {}
        }
        dts.insert(path.clone(), datatype.clone());
    }
    Ok(dts)
}

fn check_decreases_by_consistency(
    krate: &Krate,
    diags: &mut Vec<VirErrAs>,
    warning_ctx: &crate::context::WarningCtx,
) -> Result<(), VirErr> {
    let funs: HashMap<Fun, Function> =
        krate.functions.iter().map(|f| (f.x.name.clone(), f.clone())).collect();

    // Check connections between decreases_by specs and proofs
    let mut decreases_by_proof_to_spec: HashMap<Fun, Fun> = HashMap::new();
    for function in krate.functions.iter() {
        let Some(warn_config) = warning_ctx.fun_warn_configs.get(&function.x.name) else {
            panic!("missing warn_config for function {:?}", function.x.name);
        };
        if let Some(proof_fun) = &function.x.decrease_by {
            let proof_function = if let Some(proof_function) = funs.get(proof_fun) {
                proof_function
            } else {
                return Err(error(
                    &function.span,
                    "cannot find function referred to in `decreases_by`/`recommends_by`",
                ));
            };
            if !proof_function.x.attrs.is_decrease_by {
                return Err(error(
                    &proof_function.span,
                    "proof function must be marked `#[verifier::decreases_by]` or `#[verifier::recommends_by]` to be used as `decreases_by`/`recommends_by`",
                )
                .secondary_span(&function.span));
            }
            if let Some(prev) = decreases_by_proof_to_spec.get(proof_fun) {
                return Err(error(
                    &proof_function.span,
                    "same proof function used for two different `decreases_by`/`recommends_by`",
                )
                .secondary_span(&funs[prev].span)
                .secondary_span(&function.span));
            }
            if proof_fun.path.pop_segment() != function.x.name.path.pop_segment() {
                return Err(error(
                    &proof_function.span,
                    "a `decreases_by` function must be in the same module as the function definition",
                )
                .secondary_span(&function.span));
            }

            if proof_function.x.mode != Mode::Proof {
                return Err(error(
                    &proof_function.span,
                    "`decreases_by`/`recommends_by` function must have mode proof",
                ));
            }

            decreases_by_proof_to_spec.insert(proof_fun.clone(), function.x.name.clone());
            check_functions_match(
                "decreases_by/recommends_by",
                true,
                true,
                false,
                &proof_function,
                &function,
            )?;
        }
        if let Some(spec_fun) = &function.x.attrs.autospec {
            let spec_function = if let Some(spec_function) = funs.get(spec_fun) {
                spec_function
            } else {
                return Err(error(
                    &function.span,
                    format!(
                        "cannot find function referred to in when_used_as_spec: {}",
                        fun_as_friendly_rust_name(spec_fun),
                    ),
                ));
            };
            if function.x.mode != Mode::Exec || spec_function.x.mode != Mode::Spec {
                return Err(error(
                    &spec_function.span,
                    "`when_used_as_spec` must point from an exec function to a spec function",
                )
                .secondary_span(&function.span));
            }
            match (&function.x.kind, &spec_function.x.kind) {
                (
                    FunctionKind::TraitMethodDecl { trait_path: p1, .. },
                    FunctionKind::TraitMethodDecl { trait_path: p2, .. },
                ) if p1 == p2 => {}
                (FunctionKind::TraitMethodDecl { .. }, _) => {
                    return Err(error(
                        &spec_function.span,
                        "`when_used_as_spec` on trait declaration must refer to a spec function in the same trait",
                    )
                    .secondary_span(&function.span));
                }
                (_, FunctionKind::Static) => {}
                (_, _) => {
                    // We can't yet handle FunctionKind::TraitMethodImpl because we don't
                    // have the corresponding Dynamic info (typs, impl_paths) in general.
                    return Err(error(
                        &spec_function.span,
                        "`when_used_as_spec` must point to a non-trait spec function",
                    )
                    .secondary_span(&function.span));
                }
            }
            if !is_visible_to_opt(&spec_function.x.visibility, &function.x.visibility.restricted_to)
            {
                return Err(error(
                    &function.span,
                    "`when_used_as_spec` refers to function which is more private",
                ));
            }

            check_functions_match(
                "when_used_as_spec",
                false,
                false,
                true,
                &spec_function,
                &function,
            )?;
        }
        if function.x.ensure.1.len() > 0
            && !matches!(&function.x.kind, FunctionKind::TraitMethodDecl { .. })
        {
            return Err(error(&function.span, "`default_ensures` not allowed here"));
        }
        if let FunctionKind::TraitMethodDecl { .. } = &function.x.kind {
            if function.x.body.is_some() {
                if function.x.decrease.len() > 0 {
                    return Err(error(
                        &function.span,
                        "Verus does not currently support recursion and `decreases` in provided methods",
                    ));
                }
            }
        }
        if function.x.attrs.broadcast_forall {
            use crate::ast_visitor::{VisitorControlFlow, VisitorScopeMap};
            let mut f_find_trigger = |_: &mut VisitorScopeMap, expr: &Expr| match &expr.x {
                ExprX::WithTriggers { .. } => VisitorControlFlow::Stop(()),
                ExprX::Unary(UnaryOp::Trigger(..), _) => VisitorControlFlow::Stop(()),
                ExprX::Quant(..) => VisitorControlFlow::Return,
                _ => VisitorControlFlow::Recurse,
            };
            let mut found_trigger = false;
            for expr in function
                .x
                .require
                .iter()
                .chain(function.x.ensure.0.iter())
                .chain(function.x.ensure.1.iter())
                .chain(function.x.returns.iter())
            {
                let control = crate::ast_visitor::expr_visitor_dfs(
                    expr,
                    &mut air::scope_map::ScopeMap::new(),
                    &mut f_find_trigger,
                );
                if control == VisitorControlFlow::Stop(()) {
                    found_trigger = true;
                }
            }
            if !found_trigger {
                crate::messages::warning_maybe_if_in_local_crate(
                    warn_config,
                    &function.span,
                    &WarningAllow::BroadcastWithoutTrigger,
                    || "broadcast functions should have explicit `#[trigger]` or `#![trigger ...]`",
                    |msg| diags.push(VirErrAs::Warning(msg)),
                );
            }
        }
    }
    for function in krate.functions.iter() {
        if function.x.attrs.is_decrease_by
            && !decreases_by_proof_to_spec.contains_key(&function.x.name)
        {
            return Err(error(
                &function.span,
                "function cannot be marked `#[verifier::decreases_by]` or `#[verifier::recommends_by]` unless it is used in some `decreases_by`/`recommends_by`",
            ));
        }
    }
    Ok(())
}

fn check_reveal_groups(
    krate: &Krate,
    other_krates: &[Krate],
    all_funs: &HashMap<Fun, FunctionStub>,
) -> Result<HashSet<Fun>, VirErr> {
    let reveal_groups: HashSet<Fun> = krate
        .reveal_groups
        .iter()
        .chain(other_krates.iter().flat_map(|k| k.reveal_groups.iter()))
        .map(|g| g.x.name.clone())
        .collect();

    for module in krate.modules.iter() {
        if let Some(reveals) = &module.x.reveals {
            for reveal in reveals.x.iter() {
                if let Some(function) = all_funs.get(reveal) {
                    if !function.x.attrs.broadcast_forall {
                        return Err(error(
                            &reveals.span,
                            format!(
                                "{} is not a broadcast proof fn",
                                fun_as_friendly_rust_name(reveal)
                            ),
                        ));
                    }
                } else {
                    assert!(reveal_groups.contains(reveal));
                }
            }
        }
    }

    for reveal_group in krate.reveal_groups.iter() {
        for member in reveal_group.x.members.iter() {
            if let Some(function) = all_funs.get(member) {
                if !function.x.attrs.broadcast_forall {
                    return Err(error(
                        &reveal_group.span,
                        format!(
                            "{} is not a broadcast proof fn",
                            fun_as_friendly_rust_name(member)
                        ),
                    ));
                }
            }
        }
    }

    Ok(reveal_groups)
}

/// Return value:
/// (Ok | Err, non_blocking_errors, diagnostics)
/// Err means we should exit

fn check_all_but_functions(
    krate: &Krate,
    no_cheating: bool,
    funs: Arc<HashMap<Fun, FunctionStub>>,
    lookup: Arc<WfLookup>,
) -> (Result<InitialWfResults, WFErr>, Vec<VirErr>, Vec<VirErrAs>) {
    let mut emit = EmitErrorState {
        boundary_errors: IndexMap::new(),
        diags: vec![],
        func_failed_proof_notes: HashSet::new(),
        deferred_errors: vec![],
        dyn_compatability_checks: IndexMap::new(),
    };
    let ctxt = Ctxt { funs, lookup, krate, no_cheating };

    let mut errors = vec![];

    for dt in krate.datatypes.iter() {
        if let Err(e) = check_datatype(&ctxt, dt, &mut emit) {
            errors.push(e);
        }
    }
    for tr_impl in krate.trait_impls.iter() {
        for typ in tr_impl.x.trait_typ_args.iter() {
            if let Err(e) = check_typ(&ctxt, typ, &tr_impl.span, &mut emit) {
                errors.push(e);
            }
        }
    }
    for assoc_type_impl in krate.assoc_type_impls.iter() {
        for typ in assoc_type_impl.x.trait_typ_args.iter() {
            if let Err(e) = check_typ(&ctxt, typ, &assoc_type_impl.span, &mut emit) {
                errors.push(e);
            }
        }
        if let Err(e) = check_typ(&ctxt, &assoc_type_impl.x.typ, &assoc_type_impl.span, &mut emit) {
            errors.push(e);
        }
    }

    if emit.has_fatal_errors() || errors.len() > 0 {
        return (
            Err(WFErr {
                errors,
                boundary_errors: emit.boundary_errors.into_iter().collect(),
                func_failed_proof_notes: emit.func_failed_proof_notes,
            }),
            emit.deferred_errors,
            emit.diags,
        );
    }
    // These only get set during function traversals
    assert!(emit.func_failed_proof_notes.len() == 0);

    let res = InitialWfResults {
        lookup: ctxt.lookup,
        dyn_compatability_checks: Arc::new(emit.dyn_compatability_checks),
    };
    (Ok(res), emit.deferred_errors, emit.diags)
}

pub fn check_crate_initial(
    krate: &Krate,
    other_crates: &[Krate],
    funs: Arc<HashMap<Fun, FunctionStub>>,
    merged_traits: MergedTraits,
    no_cheating: bool,
) -> (Result<InitialWfResults, WFErr>, Vec<VirErr>, Vec<VirErrAs>) {
    let checks = || {
        check_broadcast_groups(krate)?;
        let dts = check_conflicts(krate, other_crates)?;
        let reveal_groups = check_reveal_groups(krate, other_crates, &funs)?;
        Ok((dts, reveal_groups))
    };
    let (dts, reveal_groups) = match checks() {
        Err(e) => {
            return (Err(to_wf(e)), vec![], vec![]);
        }
        Ok(x) => x,
    };

    let lookup = Arc::new(WfLookup { dts: Arc::new(dts), merged_traits, reveal_groups });
    check_all_but_functions(krate, no_cheating, funs, lookup)
}

/// Check that krate after all funnctions are computed.
/// This is the krate that gets exported.
pub fn check_crate_final(
    krate: &Krate,
    warning_ctx: &crate::context::WarningCtx,
) -> (Result<(), VirErr>, Vec<VirErrAs>) {
    let mut diags = vec![];
    let r = check_decreases_by_consistency(krate, &mut diags, warning_ctx);
    (r, diags)
}

/// Check the post-merge krate.
pub fn check_crate_merged(merged_krate: &Krate) -> Result<(), VirErr> {
    // Inherited method records are created after per-function checking.
    // Check their availability here for calls.
    let functions: HashSet<Fun> = merged_krate.functions.iter().map(|f| f.x.name.clone()).collect();
    let check_default = |fun: &Fun, span: &Span| -> Result<(), VirErr> {
        if !functions.contains(fun)
            && let Some(method) = crate::def::trait_inherit_default_method_name(fun)
        {
            return Err(default_method_specification_error(span, method));
        }
        Ok(())
    };
    for function in &merged_krate.functions {
        crate::ast_visitor::function_visitor_check(function, &mut |expr| -> Result<(), VirErr> {
            if let ExprX::Call { target: CallTarget::Fun(kind, fun, _, _, attrs), .. } = &expr.x
                && !(attrs.assume_external_allowed && !functions.contains(fun))
            {
                check_default(fun, &expr.span)?;
                if let CallTargetKind::DynamicResolved { resolved, .. } = kind {
                    check_default(resolved, &expr.span)?;
                }
            }
            Ok(())
        })?;
    }
    crate::recursive_types::check_recursive_types(merged_krate)
}
