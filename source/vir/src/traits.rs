use crate::ast::{
    CallTarget, CallTargetKind, CrateId, Datatype, Dt, Expr, ExprX, Fun, Function, FunctionKind,
    FunctionX, GenericBound, GenericBoundX, GenericBounds, Ident, Idents, ImplPath, ImplPaths,
    Krate, Mode, Path, Place, Sizedness, SpannedTyped, Trait, TraitId, TraitImpl, TraitImplX,
    TraitX, Typ, TypX, Typs, VirErr,
};
use crate::ast_util::{path_as_friendly_rust_name, typ_to_diagnostic_str};
use crate::ast_visitor::VisitorScopeMap;
use crate::context::Ctx;
use crate::def::Spanned;
use crate::messages::{Span, error};
use crate::sst_to_air::typ_to_ids;
use air::ast::{Command, CommandX, Commands, DeclX};
use air::ast_util::{ident_apply, ident_var, mk_bind_expr, mk_implies, mk_unnamed_axiom, str_typ};
use air::scope_map::ScopeMap;
use std::collections::{HashMap, HashSet};
use std::sync::Arc;

pub struct DemoteTraitLookup {
    traits: HashSet<Path>,
    internal_traits: HashSet<Path>,
    extension_traits: HashSet<Path>,
    impl_to_spec_traits: HashMap<Path, Path>,
    funs: HashSet<Fun>,
}

impl DemoteTraitLookup {
    pub fn new(
        krate: &Krate,
        other_krates: &[Krate],
        all_functions: &HashMap<Fun, crate::ast::FunctionStub>,
    ) -> Self {
        let traits_iter =
            || krate.traits.iter().chain(other_krates.iter().flat_map(|k| k.traits.iter()));
        let funs_iter = || all_functions.keys().map(|name| name.clone());

        let traits: HashSet<Path> = traits_iter().map(|t| t.x.name.clone()).collect();
        let internal_traits: HashSet<Path> =
            traits_iter().filter(|t| t.x.proxy.is_none()).map(|t| t.x.name.clone()).collect();
        let funs: HashSet<Fun> = funs_iter().collect();
        let mut extension_traits: HashSet<Path> = HashSet::new();
        let mut impl_to_spec_traits: HashMap<Path, Path> = HashMap::new();
        for t in traits_iter() {
            for (extension, imp) in t.x.external_trait_extension.iter() {
                extension_traits.insert(extension.clone());
                impl_to_spec_traits.insert(imp.clone(), extension.clone());
            }
        }
        DemoteTraitLookup { traits, internal_traits, extension_traits, impl_to_spec_traits, funs }
    }
}

fn get_trait(fun: &Fun) -> Path {
    fun.path.pop_segment()
}

fn demote_one_expr(lookup: &DemoteTraitLookup, expr: &Expr) -> Result<Expr, VirErr> {
    let DemoteTraitLookup { traits, internal_traits, extension_traits, impl_to_spec_traits, funs } =
        lookup;
    match &expr.x {
        ExprX::Call {
            target:
                CallTarget::Fun(
                    CallTargetKind::DynamicResolved {
                        resolved: resolved_fun,
                        typs: resolved_typs,
                        impl_paths,
                        is_trait_default: _,
                    },
                    fun,
                    _typs,
                    _impl_paths,
                    attrs,
                ),
            args,
            post_args,
            body,
        } if !traits.contains(&get_trait(fun)) || !funs.contains(fun) => {
            if let Some(spec_trait) = impl_to_spec_traits.get(&get_trait(fun)) {
                return Err(error(
                    &expr.span,
                    format!(
                        "cannot use trait `{}` directly; use `{}` instead",
                        path_as_friendly_rust_name(&get_trait(fun)),
                        path_as_friendly_rust_name(spec_trait),
                    ),
                ));
            }
            let ct = CallTarget::Fun(
                CallTargetKind::Static,
                resolved_fun.clone(),
                resolved_typs.clone(),
                impl_paths.clone(),
                attrs.clone(),
            );
            Ok(expr.new_x(ExprX::Call {
                target: ct,
                args: args.clone(),
                post_args: post_args.clone(),
                body: body.clone(),
            }))
        }
        ExprX::Call {
            target:
                CallTarget::Fun(
                    CallTargetKind::DynamicResolved {
                        resolved: resolved_fun,
                        typs: _,
                        impl_paths: _,
                        is_trait_default: true,
                    },
                    fun,
                    typs,
                    impl_paths,
                    attrs,
                ),
            args,
            post_args,
            body,
        } if traits.contains(&get_trait(fun))
            && !internal_traits.contains(&get_trait(fun))
            && funs.contains(fun)
            && !funs.contains(resolved_fun) =>
        {
            // Calls to external trait default functions are considered to be calls
            // to the trait declaration (since we have a spec for the declaration)
            let ct = CallTarget::Fun(
                CallTargetKind::ExternalTraitDefault,
                fun.clone(),
                typs.clone(),
                impl_paths.clone(),
                attrs.clone(),
            );
            Ok(expr.new_x(ExprX::Call {
                target: ct,
                args: args.clone(),
                post_args: post_args.clone(),
                body: body.clone(),
            }))
        }
        ExprX::Call {
            target:
                CallTarget::Fun(
                    CallTargetKind::DynamicResolved {
                        resolved: resolved_fun,
                        typs: _,
                        impl_paths: _,
                        is_trait_default: _,
                    },
                    fun,
                    typs,
                    impl_paths,
                    attrs,
                ),
            args,
            post_args,
            body,
        } if extension_traits.contains(&get_trait(fun)) && !funs.contains(resolved_fun) => {
            assert!(traits.contains(&get_trait(fun)));
            assert!(funs.contains(fun));
            // The call resolved to the external blanket impl for the extension trait
            // (rust_verify redirects calls to TSpecImpl impls when possible,
            // in which case resolved_fun is in funs and we keep the DynamicResolved);
            // calls to the blanket impl are always dynamic
            let ct = CallTarget::Fun(
                CallTargetKind::Dynamic,
                fun.clone(),
                typs.clone(),
                impl_paths.clone(),
                attrs.clone(),
            );
            Ok(expr.new_x(ExprX::Call {
                target: ct,
                args: args.clone(),
                post_args: post_args.clone(),
                body: body.clone(),
            }))
        }
        ExprX::Call {
            target:
                CallTarget::Fun(
                    CallTargetKind::DynamicResolved {
                        resolved: resolved_fun,
                        typs: _,
                        impl_paths: _,
                        is_trait_default: false,
                    },
                    fun,
                    typs,
                    impl_paths,
                    attrs,
                ),
            args,
            post_args,
            body,
        } if traits.contains(&get_trait(fun))
            && !internal_traits.contains(&get_trait(fun))
            && funs.contains(fun)
            && !funs.contains(resolved_fun) =>
        {
            // The trait method is declared via `external_trait_specification`,
            // but the concrete impl method `resolved_fun` is external and has no `assume_specification`
            // of its own.  Treat the call as a dynamic call to the trait declaration.
            let ct = CallTarget::Fun(
                CallTargetKind::Dynamic,
                fun.clone(),
                typs.clone(),
                impl_paths.clone(),
                attrs.clone(),
            );
            Ok(expr.new_x(ExprX::Call {
                target: ct,
                args: args.clone(),
                post_args: post_args.clone(),
                body: body.clone(),
            }))
        }
        _ => Ok(expr.clone()),
    }
}

/// Get the method name if this is a trait method that doesn't get demoted.
pub fn method_if_not_demoted(lookup: &DemoteTraitLookup, function: &Function) -> Option<Fun> {
    let DemoteTraitLookup { traits, funs, .. } = &lookup;
    match &function.x.kind {
        FunctionKind::TraitMethodImpl { method, trait_path, .. }
        | FunctionKind::ForeignTraitMethodImpl { method, trait_path, .. } => {
            let our_trait_method = traits.contains(trait_path) && funs.contains(method);
            if our_trait_method { Some(method.clone()) } else { None }
        }
        _ => None,
    }
}

fn is_copy_trait(trait_path: &Path) -> bool {
    *trait_path == crate::path!(CrateId::Core => "marker", "Copy")
}

// We consider methods for external traits to be static.
pub fn demote_external_traits(krate: &Krate, lookup: &DemoteTraitLookup) -> Result<Krate, VirErr> {
    check_unsafe_trait_impls(krate, lookup)?;

    let DemoteTraitLookup { traits, funs, .. } = &lookup;

    let mut kratex = (**krate).clone();
    for function in &mut kratex.functions {
        for bound in function.x.typ_bounds.iter() {
            let trait_path = match &**bound {
                GenericBoundX::Trait(TraitId::Path(path), _) => path,
                GenericBoundX::Trait(TraitId::Sizedness(_), _) => {
                    continue;
                }
                GenericBoundX::TypEquality(path, _, _, _) => path,
                GenericBoundX::ConstTyp(..) => continue,
            };
            let our_trait = traits.contains(trait_path);

            // `Copy` is declared in vstd, but checking it here allows it to work in --no-vstd
            if !our_trait && !is_copy_trait(trait_path) {
                return Err(error(
                    &function.span,
                    format!(
                        "cannot use external trait `{}` as a bound without declaring the trait",
                        path_as_friendly_rust_name(trait_path)
                    ),
                )
                .help("use `#[verifier::external_trait_specification]` to declare the trait"));
            }
        }

        if let FunctionKind::TraitMethodImpl { method, trait_path, .. } = &function.x.kind {
            let our_trait = traits.contains(trait_path);
            let our_trait_method = funs.contains(method);
            let mut functionx = function.x.clone();
            if !our_trait
                || (!our_trait_method && function.x.attrs.assume_compatibility_with_trait_spec)
            {
                check_modes(function, &function.span)?;
                functionx.kind = FunctionKind::Static;
            } else if !our_trait_method {
                return Err(
                    error(
                        &function.span,
                        format!(
                            "no specification for trait method `{:}` on trait `{:}` supplied to Verus",
                            method.path.last_segment(),
                            path_as_friendly_rust_name(trait_path)
                        ),
                    )
                    .help("if this trait is declared via `#[verifier::external_trait_specification]` consider adding a specification for the method there")
                    .help("alternatively, use `#[verifier::assume_compatibility_with_trait_spec]` on this method to declare an (unchecked) assumption that the implementation is compatible with the trait's specification")
                );
            }
            *function = Spanned::new(function.span.clone(), functionx);
        }

        if let FunctionKind::ForeignTraitMethodImpl {
            method,
            impl_path,
            trait_path,
            trait_typ_args,
        } = &function.x.kind
        {
            let our_trait_method = traits.contains(trait_path) && funs.contains(method);
            let mut functionx = function.x.clone();
            if our_trait_method {
                functionx.kind = FunctionKind::TraitMethodImpl {
                    method: method.clone(),
                    impl_path: impl_path.clone(),
                    trait_path: trait_path.clone(),
                    trait_typ_args: trait_typ_args.clone(),
                    inherit_body_from: None,
                };
            } else {
                check_modes(function, &function.x.proxy.as_ref().unwrap().span)?;
                functionx.kind = FunctionKind::Static;
            }
            *function = Spanned::new(function.span.clone(), functionx);
        }
    }
    Ok(Arc::new(kratex))
}

fn check_unsafe_trait_impls(krate: &Krate, lookup: &DemoteTraitLookup) -> Result<(), VirErr> {
    for trait_impl in krate.trait_impls.iter() {
        if trait_impl.x.is_unsafe && !lookup.traits.contains(&trait_impl.x.trait_path) {
            return Err(error(
                &trait_impl.span,
                format!("`unsafe impl` of trait `{:}` which is unknown to Verus (i.e., the trait is either declared outside the verus! macro or it is marked as `external`)", path_as_friendly_rust_name(&trait_impl.x.trait_path)),
            )
            .help("since the trait is unsafe, there may be obligations cannot check without a specification for the trait")
            .help("you may be able to give Verus a spec for this trait using `external_trait_specification`"));
        }
    }
    Ok(())
}

/// Walk all expressions in the function and demote all Calls to foreign trait functions
pub fn demote_external_traits_function_calls(
    lookup: &DemoteTraitLookup,
    function: &Function,
) -> Result<Function, VirErr> {
    let mut map: VisitorScopeMap = ScopeMap::new();
    crate::ast_visitor::map_function_visitor_env(
        &function,
        &mut map,
        &mut (),
        &|_state, _, expr| demote_one_expr(&lookup, expr),
        &|_state, _, stmt| Ok(vec![stmt.clone()]),
        &|_state, typ| Ok(typ.clone()),
        &|_state, _, place| Ok(place.clone()),
        &|_state, _, pattern| Ok(pattern.clone()),
    )
}

fn rewrite_path(from_path: &Path, to_path: &Path, path: &Path) -> Path {
    if path.matches_prefix(from_path) {
        let suffix = path.segments[from_path.segments.len()..].to_vec();
        to_path.push_segments(suffix)
    } else {
        path.clone()
    }
}

pub fn rewrite_fun(from_path: &Path, to_path: &Path, fun: &Fun) -> Fun {
    let path = rewrite_path(from_path, to_path, &fun.path);
    Arc::new(crate::ast::FunX { path })
}

pub fn rewrite_one_external_typ(from_path: &Path, to_path: &Path, typ: &Typ) -> Typ {
    match &**typ {
        TypX::FnDef(fun, typs, None) if fun.path.matches_prefix(from_path) => {
            let fun = rewrite_fun(from_path, to_path, fun);
            Arc::new(TypX::FnDef(fun, typs.clone(), None))
        }
        TypX::Projection { trait_typ_args, trait_path, name } if trait_path == from_path => {
            Arc::new(TypX::Projection {
                trait_typ_args: trait_typ_args.clone(),
                trait_path: to_path.clone(),
                name: name.clone(),
            })
        }
        _ => typ.clone(),
    }
}

pub fn rewrite_one_external_expr(
    from_path: &Path,
    to_path: &Path,
    to_spec_path: &Option<Path>,
    expr: &Expr,
) -> Expr {
    match (&expr.x, to_spec_path) {
        (ExprX::ExecFnByName(fun), _) if fun.path.matches_prefix(from_path) => {
            let fun = rewrite_fun(from_path, to_path, fun);
            expr.new_x(ExprX::ExecFnByName(fun))
        }
        (
            ExprX::Call {
                target: CallTarget::Fun(kind, fun, typs, impl_paths, attrs),
                args,
                post_args,
                body,
            },
            Some(to_spec),
        ) => {
            let fun = rewrite_fun(from_path, to_spec, fun);
            let kind = match kind {
                CallTargetKind::Static
                | CallTargetKind::ProofFn(..)
                | CallTargetKind::Dynamic
                | CallTargetKind::ExternalTraitDefault => kind.clone(),
                CallTargetKind::DynamicResolved {
                    resolved,
                    typs,
                    impl_paths,
                    is_trait_default,
                } => CallTargetKind::DynamicResolved {
                    resolved: rewrite_fun(from_path, to_spec, resolved),
                    typs: typs.clone(),
                    impl_paths: impl_paths.clone(),
                    is_trait_default: *is_trait_default,
                },
            };
            expr.new_x(ExprX::Call {
                target: CallTarget::Fun(kind, fun, typs.clone(), impl_paths.clone(), attrs.clone()),
                args: args.clone(),
                post_args: post_args.clone(),
                body: body.clone(),
            })
        }
        _ => expr.clone(),
    }
}

pub fn rewrite_external_bounds(
    from_path: &Path,
    to_path: &Path,
    bounds: &GenericBounds,
) -> GenericBounds {
    let mut bs: Vec<GenericBound> = Vec::new();
    for bound in bounds.iter() {
        let b = match &**bound {
            GenericBoundX::Trait(TraitId::Path(path), ts) if path == from_path => {
                Arc::new(GenericBoundX::Trait(TraitId::Path(to_path.clone()), ts.clone()))
            }
            GenericBoundX::TypEquality(path, ts, x, t) if path == from_path => Arc::new(
                GenericBoundX::TypEquality(to_path.clone(), ts.clone(), x.clone(), t.clone()),
            ),
            GenericBoundX::TypEquality(path, ts, x, t)
                if path == to_path
                    && (match &**t {
                        TypX::Projection { trait_typ_args, trait_path, name } => {
                            name == x
                                && crate::ast_util::n_types_equal(trait_typ_args, ts)
                                && trait_path == from_path
                        }
                        _ => false,
                    }) =>
            {
                // In order to aid Rust type checking of external trait specs,
                // allow external trait specs to match associated types with the real trait via:
                //   Self: T<X = <Self as ExT>::X>
                // which we ignore here
                continue;
            }
            _ => bound.clone(),
        };
        bs.push(b);
    }
    let ft = |_: &mut (), t: &Typ| Ok(rewrite_one_external_typ(from_path, to_path, t));
    crate::ast_visitor::map_generic_bounds_visitor(&Arc::new(bs), &mut (), &ft)
        .expect("rewrite_external_bounds")
}

pub fn rewrite_external_function(
    from_path: &Path,
    to_path: &Path,
    to_spec_path: &Option<Path>,
    function: &Function,
) -> Function {
    let mut map: VisitorScopeMap = ScopeMap::new();
    crate::ast_visitor::map_function_visitor_env(
        function,
        &mut map,
        &mut (),
        &|_, _, e| Ok(rewrite_one_external_expr(from_path, to_path, to_spec_path, e)),
        &|_, _, stmt| Ok(vec![stmt.clone()]),
        &|_, t: &Typ| Ok(rewrite_one_external_typ(from_path, to_path, t)),
        &|_, _, p: &Place| Ok(p.clone()),
        &|_, _, place| Ok(place.clone()),
    )
    .expect("rewrite_external_function")
}

// For T<A1, ..., An>, remove the Self: T<A1, ..., An> bound introduced by rustc
pub fn remove_self_is_itself_bound(
    typ_bounds: &mut GenericBounds,
    trait_path: &Path,
    generics_params: &crate::ast::TypPositives,
) {
    Arc::make_mut(typ_bounds).retain(|gb| {
        match &**gb {
            GenericBoundX::Trait(TraitId::Path(bnd), tp) => {
                if bnd == trait_path {
                    let gp: Vec<_> = Some(crate::def::trait_self_type_param())
                        .into_iter()
                        .chain(generics_params.iter().map(|(p, _)| p.clone()))
                        .map(|p| Some(p))
                        .collect();
                    let tp: Vec<_> = tp
                        .iter()
                        .map(|p| match &**p {
                            TypX::TypParam(p) => Some(p.clone()),
                            _ => None,
                        })
                        .collect();
                    assert_eq!(*tp, *gp);
                    return false;
                }
            }
            GenericBoundX::Trait(TraitId::Sizedness(_), _tp) => {}
            GenericBoundX::TypEquality(..) => {}
            GenericBoundX::ConstTyp(..) => {}
        }
        true
    });
}

/*
In Rust, traits can have default implementations of methods.  For example:
    trait T {
        fn f();
        fn g() { Self::f(); Self::g(); }
        fn h();
    }
The simplest way to handle termination checking would be to make a Node::Fun
for the default implementation, following rustc's internal approach, which:
- represents the default implementation as a function T::g
- represents g's calls Self::f() and Self::g() as dynamically dispatched through
  the Self parameter, via the "Self: T" bound.
- represents other calls to T::g as statically bound to T::g (assuming this isn't overridden
  by the impl that is being called through).
However, requiring the "Self: T" be available in T::g would make it hard for impls to use g:
    impl T for bool {
        fn f() {}
        fn h() { Self::g(); }
    }
In this simple encoding, the impl of h can't call it's own inherited copy of g,
because it doesn't yet satisfy the "bool: T" bound (this bound isn't satisfied until
after the impl's f and h are fully defined.)

Instead of using the simple approach described above,
we make termination checking more flexible by creating a Node::Fun for each
inherited copy of a default method, so that there are potentially many Node::Fun values
for a single default method.  In the example above, there is one Node::Fun for the
original T::g in T and one Node::Fun for the copy of T::g inherited by "impl T for bool".
As long as we check termination for all the copies, it is safe to make copies and
to dispatch calls to specific copy for the impl we are calling.
In the example above, h's call to Self::g() calls "impl T for bool"'s copy of g,
not the original g in T.
We treat the inherited copies of default methods just like ordinary methods implemented
in the impl, so that the inherited copy does not require a "Self: T" bound.
This means that the example above is checked as if all the method were implemented
from scratch inside the impl:
    impl T for bool {
        fn f() {}
        fn g() { Self::f(); Self::g(); } // this is our own *copy* of the method inherited from T
        fn h() { Self::g(); }
    }

The function inherit_default_bodies creates these copies of the default implementations.

The function redirect_calls_in_default_methods patches up termination checking for
calls made from the bodies of copied methods, since rustc's resolution of these calls
is in the context of the original trait method, not the context of the inherited copy.
(It might be cleaner to get rustc to make these copies and do its own resolution,
but this isn't so easy for us, since the default method might come from a separate crate,
and in this case rustc wouldn't have the HIR for the method.)

Finally, resolved calls to a default method are reresolved as calls to the appropriate
copy by fn_call_to_vir in the rust_verify crate.  For example:
- remove_self_trait_bound = Some((trait_id, &mut self_trait_impl_path));
- if let Some(vir::ast::ImplPath::TraitImplPath(impl_path)) = self_trait_impl_path {
    f = vir::def::trait_inherit_default_name(&f, &impl_path)
  }
*/
pub fn inherit_default_bodies(
    krate: &Krate,
    unpruned_krate: &Krate,
    warning_ctx: &mut crate::context::WarningCtx,
) -> Result<Krate, VirErr> {
    let mut kratex = (**krate).clone();

    let mut trait_map: HashMap<Path, &Trait> = HashMap::new();
    // map trait_path to all default methods in trait
    let mut default_methods: HashMap<Path, Vec<&Function>> = HashMap::new();
    // set of all impl methods (&impl_path, &trait_method_name)
    let mut method_impls: HashSet<(&Path, &Fun)> = HashSet::new();
    for tr in &krate.traits {
        if trait_map.contains_key(&tr.x.name) {
            return Err(crate::well_formed::trait_conflict_error(
                &trait_map[&tr.x.name],
                tr,
                "duplicate specification for",
            ));
        }
        trait_map.insert(tr.x.name.clone(), tr);
        assert!(!default_methods.contains_key(&tr.x.name));
        default_methods.insert(tr.x.name.clone(), Vec::new());
    }
    for f in &krate.functions {
        if let FunctionKind::TraitMethodDecl { trait_path, has_default: true } = &f.x.kind {
            default_methods.get_mut(trait_path).expect("trait_path").push(f);
        }
        if let FunctionKind::TraitMethodImpl { impl_path, method, .. } = &f.x.kind {
            let p = (impl_path, method);
            if method_impls.contains(&p) {
                return Err(error(
                    &f.span,
                    "duplicate specification for this trait method implementation",
                ));
            }
            method_impls.insert(p);
        }
    }

    // map TSpec to T for each external_trait_extension(TSpec via TSpecImpl) on T
    let mut extension_to_trait: HashMap<Path, Path> = HashMap::new();
    for tr in unpruned_krate.traits.iter() {
        for (extension, _) in tr.x.external_trait_extension.iter() {
            extension_to_trait.insert(extension.clone(), tr.x.name.clone());
        }
    }

    // Some extension spec functions (e.g. PartialEqSpec::obeys_eq_spec) have no default body
    // in vstd, but they get a default body of `false` for automatically derived impls.
    // Map each such extension trait TSpec to the declaration of its `obeys_*` function.
    let derived_obeys_false: [(Path, &str); 3] = [
        (crate::def::partial_eq_trait_path(), "obeys_eq_spec"),
        (crate::def::partial_ord_trait_path(), "obeys_partial_cmp_spec"),
        (crate::def::ord_trait_path(), "obeys_cmp_spec"),
    ];
    let mut derived_obeys_decls: HashMap<Path, &Function> = HashMap::new();
    for (extension, t) in extension_to_trait.iter() {
        let Some((_, obeys_name)) = derived_obeys_false.iter().find(|(p, _)| p == t) else {
            continue;
        };
        let decl = krate.functions.iter().find(|f| {
            matches!(&f.x.kind, FunctionKind::TraitMethodDecl { trait_path, has_default: false }
                if trait_path == extension)
                && f.x.name.path.last_segment().name().is_some_and(|x| &**x == *obeys_name)
        });
        if let Some(decl) = decl {
            derived_obeys_decls.insert(extension.clone(), decl);
        }
    }
    let synthesized_impls = synthesize_extension_impls(
        krate,
        unpruned_krate,
        &trait_map,
        &default_methods,
        &extension_to_trait,
        &derived_obeys_decls,
    );
    kratex.trait_impls.extend(synthesized_impls.iter().cloned());

    for trait_impl in krate.trait_impls.iter().chain(synthesized_impls.iter()) {
        if !trait_map.contains_key(&trait_impl.x.trait_path) {
            // skip external traits and marker traits
            continue;
        }
        if trait_impl.x.external_trait_blanket {
            // the blanket impl for an extension trait implements every method
            continue;
        }
        // Each method to inherit, along with an optional body that overrides
        // the default method's body
        let mut inherit_methods: Vec<(&Function, Option<Expr>)> =
            default_methods[&trait_impl.x.trait_path].iter().map(|f| (*f, None)).collect();
        if trait_impl.x.auto_derived {
            if let Some(decl) = derived_obeys_decls.get(&trait_impl.x.trait_path) {
                inherit_methods.push((decl, Some(crate::ast_util::mk_bool(&decl.span, false))));
            }
        }
        for (default_function, override_body) in inherit_methods {
            let impl_path = &trait_impl.x.impl_path;
            let method = &default_function.x.name;
            // A missing VIR method does not prove inheritance: external overrides
            // may have no specification. Check which defaults the impl inherits.
            // (An override body is synthesized by Verus, not inherited from Rust.)
            if override_body.is_none() && !trait_impl.x.inherited_default_methods.contains(method) {
                continue;
            }

            // When we verified this default's body, we assumed the impl's other
            // methods meet their specs. We never checked that for auto-imported
            // impls. They can inherit a trusted external default_ensures, or a
            // spec body from an extension trait, whose overrides are Verus code.
            let trusted_bodyless_contract = default_function.x.proxy.is_some();
            if trait_impl.x.auto_imported
                && !trusted_bodyless_contract
                && !extension_to_trait.contains_key(&trait_impl.x.trait_path)
            {
                continue;
            }
            if !method_impls.contains(&(impl_path, method)) {
                // Create a shell Function for trait_impl, with these purposes:
                // - used as a recursion::Node::Fun in the call graph
                // - for spec functions, used by sst_to_air_func to create a definition axiom
                let tr = trait_map[&trait_impl.x.trait_path];
                let name =
                    crate::def::trait_inherit_default_name(&default_function.x.name, &impl_path);
                let origin_trait = extension_to_trait.get(&trait_impl.x.trait_path);
                let inherit_function = trait_method_impl_shell(
                    trait_impl,
                    tr,
                    default_function,
                    name,
                    if override_body.is_some() {
                        None
                    } else {
                        Some(default_function.x.name.clone())
                    },
                    override_body,
                    origin_trait,
                    warning_ctx,
                );
                kratex.functions.push(inherit_function);
            }
        }
    }

    // For a derived impl of Ord that has no OrdSpecImpl, obeys_cmp_spec is false
    // (see above), but the axiom defining obeys_cmp_spec depends on the impl of PartialOrd.
    // For non-generic types, the derived PartialOrd::partial_cmp calls Ord::cmp,
    // so Ord::cmp is verified before the impl of PartialOrd, and the axiom is unusable there.
    // Therefore, we add `assume(obeys_cmp_spec() == false)` to the start of the derived cmp.
    let ord_path = crate::def::ord_trait_path();
    let ord_spec_path: Option<&Path> =
        extension_to_trait.iter().find(|(_, t)| **t == ord_path).map(|(extension, _)| extension);
    let obeys_cmp_spec_decl = ord_spec_path.and_then(|p| derived_obeys_decls.get(p));
    if let (Some(ord_spec_path), Some(obeys_decl)) = (ord_spec_path, obeys_cmp_spec_decl) {
        // map each impl of Ord that needs the assume to its synthesized impl of OrdSpec
        let mut ord_impl_to_synth: HashMap<&Path, &TraitImpl> = HashMap::new();
        for synth in synthesized_impls.iter() {
            if &synth.x.trait_path != ord_spec_path || !synth.x.auto_derived {
                continue;
            }
            // The synthesized impl's first trait_typ_arg_impl is the impl of Ord
            if let Some(ImplPath::TraitImplPath(ord_impl_path)) =
                synth.x.trait_typ_arg_impls.x.first()
            {
                ord_impl_to_synth.insert(ord_impl_path, synth);
            }
        }
        if !ord_impl_to_synth.is_empty() {
            for function in kratex.functions.iter_mut() {
                let FunctionKind::TraitMethodImpl { impl_path, trait_path, method, .. } =
                    &function.x.kind
                else {
                    continue;
                };
                if trait_path != &ord_path || !method.path.last_segment().is_name("cmp") {
                    continue;
                }
                let Some(synth) = ord_impl_to_synth.get(impl_path) else { continue };
                let Some(body) = &function.x.body else { continue };
                let span = &body.span;
                let call_target_attrs = crate::ast::CallTargetAttrs {
                    autospec: crate::ast::AutospecUsage::Final,
                    const_var: false,
                    assume_external_allowed: false,
                };
                let obeys = crate::ast::SpannedTyped::new(
                    span,
                    &crate::ast_util::bool_typ(),
                    ExprX::Call {
                        target: crate::ast::CallTarget::Fun(
                            crate::ast::CallTargetKind::Dynamic,
                            obeys_decl.x.name.clone(),
                            synth.x.trait_typ_args.clone(),
                            Arc::new(vec![]),
                            call_target_attrs,
                        ),
                        args: Arc::new(vec![]),
                        post_args: None,
                        body: None,
                    },
                );
                let eq_false =
                    crate::ast_util::mk_eq(span, &obeys, &crate::ast_util::mk_bool(span, false));
                let assume = crate::ast::SpannedTyped::new(
                    span,
                    &crate::ast_util::unit_typ(),
                    ExprX::Ghost {
                        alloc_wrapper: false,
                        tracked: false,
                        expr: crate::ast_util::mk_assume(span, &eq_false),
                    },
                );
                let stmt = crate::def::Spanned::new(span.clone(), crate::ast::StmtX::Expr(assume));
                let new_body = crate::ast_util::mk_block(span, vec![stmt], Some(body.clone()));
                let mut functionx = function.x.clone();
                functionx.body = Some(new_body);
                *function = function.new_x(functionx);
            }
        }
    }

    Ok(Arc::new(kratex))
}

/// Create a body-less implementation of trait method `method` (declared in trait `tr`)
/// for `trait_impl`, named `name`.
/// If inherit_body_from is Some, this is a shell for a default method that trait_impl inherits.
/// If inherit_body_from is None, this is an uninterpreted implementation.
/// If tr is an external_trait_extension TSpec of origin_trait T,
/// trait_impl may be an impl of either TSpec or T.
pub(crate) fn trait_method_impl_shell(
    trait_impl: &TraitImpl,
    tr: &Trait,
    method: &Function,
    name: Fun,
    inherit_body_from: Option<Fun>,
    override_body: Option<Expr>,
    origin_trait: Option<&Path>,
    warning_ctx: &mut crate::context::WarningCtx,
) -> Function {
    let impl_path = &trait_impl.x.impl_path;
    let kind = FunctionKind::TraitMethodImpl {
        method: method.x.name.clone(),
        impl_path: impl_path.clone(),
        trait_path: tr.x.name.clone(),
        trait_typ_args: trait_impl.x.trait_typ_args.clone(),
        inherit_body_from,
    };
    let mut subst_map: HashMap<Ident, Typ> = HashMap::new();
    assert!(trait_impl.x.trait_typ_args.len() == tr.x.typ_params.len() + 1);
    let tr_params = tr.x.typ_param_names_with_self();
    let n_outer = tr_params.len(); // Self + trait params
    for (x, t) in tr_params.iter().zip(trait_impl.x.trait_typ_args.iter()) {
        assert!(!subst_map.contains_key(x));
        subst_map.insert(x.clone(), t.clone());
    }
    // Note: Rust won't let tr_params conflict with f_typ_params.
    // However, trait_impl.x.typ_params could have the same names as f_typ_params.
    // So we have to rename f_typ_params.
    let rename_f_typ_param = |x: &Ident| -> Ident {
        let s = format!("{}{}", crate::def::PREFIX_DEFAULT_TYP_PARAM, x);
        Arc::new(s)
    };
    let f_typ_params: Vec<Ident> = method.x.typ_params.iter().skip(n_outer).cloned().collect();
    for x in &f_typ_params {
        let r = rename_f_typ_param(x);
        subst_map.insert(x.clone(), Arc::new(TypX::TypParam(r)));
    }
    let ft = |_: &mut (), t: &Typ| -> Result<Typ, VirErr> {
        match &**t {
            TypX::TypParam(x) => Ok(subst_map[x].clone()),
            _ => Ok(t.clone()),
        }
    };
    let params = crate::ast_visitor::map_params_visitor(&method.x.params, &mut (), &ft).unwrap();
    let outer_ret =
        crate::ast_visitor::map_param_visitor(&method.x.outer_ret, &mut (), &ft).unwrap();
    let inner_ret =
        crate::ast_visitor::map_param_visitor(&method.x.inner_ret, &mut (), &ft).unwrap();
    // An impl's copy of a trait method is visible wherever the trait method is.
    let visibility = method.x.visibility.clone();
    let f_typ_params = f_typ_params.iter().map(rename_f_typ_param);
    let typ_params: Vec<Ident> =
        trait_impl.x.typ_params.iter().cloned().chain(f_typ_params).collect();
    let mut f_typ_bounds = method.x.typ_bounds.clone();
    remove_self_is_itself_bound(&mut f_typ_bounds, &tr.x.name, &tr.x.typ_params);
    if let Some(origin_trait) = origin_trait {
        // For TSpec: T, also remove the Self: T bound,
        // since the impl of TSpec is merged with the impl of T
        // (just as for spec functions explicitly implemented in impls of TSpecImpl)
        remove_self_is_itself_bound(&mut f_typ_bounds, origin_trait, &tr.x.typ_params);
    }
    let f_typ_bounds = crate::ast_visitor::map_generic_bounds_visitor(&f_typ_bounds, &mut (), &ft)
        .expect("map_generic_bounds_visitor");
    let typ_bounds: Vec<GenericBound> =
        trait_impl.x.typ_bounds.iter().chain(f_typ_bounds.iter()).cloned().collect();
    let functionx = FunctionX {
        name,
        proxy: None,
        kind,
        visibility: visibility.clone(),
        body_visibility: if override_body.is_some() {
            // like an `open` spec fn
            crate::ast::BodyVisibility::Visibility(visibility.clone())
        } else {
            method.x.body_visibility.clone()
        },
        opaqueness: if override_body.is_some() {
            crate::ast::Opaqueness::Revealed { visibility: visibility.clone() }
        } else {
            method.x.opaqueness.clone()
        },
        owning_module: trait_impl.x.owning_module.clone(),
        mode: method.x.mode,
        typ_params: Arc::new(typ_params),
        typ_bounds: Arc::new(typ_bounds),
        params,
        outer_ret,
        inner_ret,
        require: Arc::new(vec![]),
        ensure: (Arc::new(vec![]), Arc::new(vec![])),
        returns: None,
        decrease: Arc::new(vec![]),
        decrease_when: None,
        decrease_by: None,
        fndef_axioms: None,
        atomic_update: None,
        mask_spec: None,
        unwind_spec: None,
        item_kind: method.x.item_kind,
        attrs: Arc::new(crate::ast::FunctionAttrsX::default()),
        body: override_body,
        return_opaque_type_eqs: Arc::new(vec![]),
        extra_dependencies: vec![],
        hidden: Arc::new(vec![]),
    };
    let warn_config = warning_ctx.fun_warn_configs[&method.x.name].clone();
    warning_ctx.fun_warn_configs.insert(functionx.name.clone(), warn_config);
    method.new_x(functionx)
}

/// For `#[verifier::external_trait_extension(TSpec via TSpecImpl)]` on a trait `T`,
/// an `impl T for ...` may be paired with an `impl TSpecImpl for ...`
/// (which Verus represents as an impl of `TSpec`).
/// If `TSpec` has spec functions with default bodies, then any impl of `T` that
/// is *not* paired with an impl of `TSpecImpl` still gets the default bodies from `TSpec`.
/// To support this, we synthesize an impl of `TSpec` for each such unpaired impl of `T`,
/// as if the user had written an empty impl of `TSpecImpl`.
/// inherit_default_bodies then fills in the synthesized impl with the default bodies.
///
/// As a special case, `PartialEqSpec::obeys_eq_spec` has no default body,
/// but automatically derived impls of `PartialEq` get the body `false`,
/// so we also synthesize an impl of `PartialEqSpec` for each unpaired derived impl of `PartialEq`.
/// (Likewise for `PartialOrdSpec::obeys_partial_cmp_spec` and `OrdSpec::obeys_cmp_spec`.)
///
/// Note: to decide whether an impl of `T` is paired, we look at the unpruned crate,
/// so that we never synthesize a default when a user-written `TSpecImpl` impl exists
/// (e.g. in another crate) but has been pruned away.
/// I'm not sure this is necessary - ideally prune.rs wouldn't prune anyway
/// _just_ the spec impl anyway - but I'm not sure what the current behavior is there,
/// so using the unpruned crate is more conservative.
fn synthesize_extension_impls(
    krate: &Krate,
    unpruned_krate: &Krate,
    trait_map: &HashMap<Path, &Trait>,
    default_methods: &HashMap<Path, Vec<&Function>>,
    extension_to_trait: &HashMap<Path, Path>,
    derived_obeys_decls: &HashMap<Path, &Function>,
) -> Vec<TraitImpl> {
    let has_default_methods =
        |extension: &Path| default_methods.get(extension).is_some_and(|ms| !ms.is_empty());
    // map T to TSpec, for each extension trait TSpec that has at least one default method
    // (or that gets a default `obeys_*` for automatically derived impls, e.g. PartialEqSpec)
    let mut trait_to_extension: HashMap<Path, Path> = HashMap::new();
    for (extension, t) in extension_to_trait.iter() {
        if trait_map.contains_key(extension)
            && (has_default_methods(extension) || derived_obeys_decls.contains_key(extension))
        {
            trait_to_extension.insert(t.clone(), extension.clone());
        }
    }
    if trait_to_extension.is_empty() {
        return vec![];
    }

    // Find all impls of T that are paired with an impl of TSpec
    let unpruned_impl_map: HashMap<Path, TraitImpl> =
        unpruned_krate.trait_impls.iter().map(|ti| (ti.x.impl_path.clone(), ti.clone())).collect();
    let mut paired: HashSet<Path> = HashSet::new();
    for ti in unpruned_krate.trait_impls.iter() {
        if ti.x.external_trait_blanket {
            continue;
        }
        let Some(t) = extension_to_trait.get(&ti.x.trait_path) else { continue };
        if !trait_to_extension.contains_key(t) {
            continue;
        }
        match find_trait_impl_from_extension(ti, &unpruned_impl_map, t) {
            Ok(origin) => {
                paired.insert(origin.x.impl_path.clone());
            }
            Err(_) => {
                // The error is reported elsewhere (see trait_extensions::eliminate_trait_extensions);
                // to be conservative, treat all possible candidates as paired.
                // (TODO: report that error here instead?)
                for imp in ti.x.trait_typ_arg_impls.x.iter() {
                    if let ImplPath::TraitImplPath(imp) = imp {
                        paired.insert(imp.clone());
                    }
                }
                continue;
            }
        }
    }

    let mut synthesized: Vec<TraitImpl> = Vec::new();
    for ti in krate.trait_impls.iter() {
        if ti.x.external_trait_blanket || paired.contains(&ti.x.impl_path) {
            continue;
        }
        let Some(extension) = trait_to_extension.get(&ti.x.trait_path) else { continue };
        if !has_default_methods(extension) && !ti.x.auto_derived {
            // Only automatically derived impls get a default (see inherit_default_bodies)
            continue;
        }
        // The bounds on TSpecImpl are the bounds on T plus T itself
        let mut trait_typ_arg_impls = vec![ImplPath::TraitImplPath(ti.x.impl_path.clone())];
        trait_typ_arg_impls.extend(ti.x.trait_typ_arg_impls.x.iter().cloned());
        let trait_implx = TraitImplX {
            impl_path: crate::def::synthesized_extension_impl_path(&ti.x.impl_path),
            typ_params: ti.x.typ_params.clone(),
            typ_bounds: ti.x.typ_bounds.clone(),
            trait_path: extension.clone(),
            trait_typ_args: ti.x.trait_typ_args.clone(),
            trait_typ_arg_impls: ti.x.trait_typ_arg_impls.new_x(Arc::new(trait_typ_arg_impls)),
            owning_module: ti.x.owning_module.clone(),
            auto_imported: ti.x.auto_imported,
            // This is an empty impl of the extension, so it inherits every default.
            inherited_default_methods: Arc::new(
                default_methods[extension].iter().map(|f| f.x.name.clone()).collect(),
            ),
            external_trait_blanket: false,
            is_external: ti.x.is_external,
            assume_external_impl: false,
            is_unsafe: false,
            auto_derived: ti.x.auto_derived,
            no_cheating_trusted: ti.x.no_cheating_trusted,
        };
        synthesized.push(ti.new_x(trait_implx));
    }
    synthesized
}

pub(crate) fn redirect_calls_in_default_methods(
    func_map: &HashMap<Fun, Function>,
    trait_map: &HashMap<Path, Trait>,
    trait_impl_map: &HashMap<(Fun, Path), Fun>,
    function: &Function,
    span: &Span,
    callee: Fun,
    ts: Typs,
    impl_paths: ImplPaths,
) -> Result<(Fun, ImplPaths), VirErr> {
    let f2 = &func_map[&callee];
    if let (
        FunctionKind::TraitMethodImpl {
            trait_path: caller_trait,
            impl_path: caller_impl,
            trait_typ_args: caller_trait_typ_args,
            inherit_body_from,
            ..
        },
        FunctionKind::TraitMethodDecl { trait_path: callee_trait, .. },
    ) = (&function.x.kind, &f2.x.kind)
    {
        if callee_trait == caller_trait {
            if let Some(f_trait) = inherit_body_from {
                let f_trait = &func_map[f_trait];
                match &f_trait.x.kind {
                    FunctionKind::TraitMethodDecl { trait_path, has_default: true } => {
                        assert!(trait_path == caller_trait);
                    }
                    _ => panic!("unexpected trait default method"),
                }
                let tr = &trait_map[caller_trait];
                let trait_typ_params = tr.x.typ_param_names_with_self();
                for i in 0..trait_typ_params.len() {
                    assert!(trait_typ_params[i] == f_trait.x.typ_params[i]);
                }
                let trait_typ_args: Vec<Typ> =
                    trait_typ_params.iter().map(|x| Arc::new(TypX::TypParam(x.clone()))).collect();
                assert!(ts.len() >= trait_typ_args.len());
                let ts: Vec<Typ> = ts.iter().take(trait_typ_args.len()).cloned().collect();
                if crate::ast_util::n_types_equal(&Arc::new(ts), &Arc::new(trait_typ_args)) {
                    // Since we don't have a copy of the default method body
                    // specialized to our impl, we need to do extra work to
                    // redirect calls from the inherited body back to our own impl.
                    // See comments above regarding trait_inherit_default_name.
                    // Turn T::f into impl::f, or into impl::default-f if impl inherits f.
                    // Note: we look up the method by its full name (callee)
                    // rather than computing trait_inherit_default_name(callee, caller_impl),
                    // since the latter uses only the last segment of callee's name,
                    // which is ambiguous when T has merged in an external_trait_extension TSpec
                    // that declares a method with the same name as one of T's methods
                    // (see trait_extensions::eliminate_trait_extensions).
                    let callee = trait_impl_map
                        .get(&(callee.clone(), caller_impl.clone()))
                        .cloned()
                        .ok_or_else(|| {
                            error(
                                span,
                                format!(
                                    "cannot analyze inherited default method `{}`: the implementation of `{}` for `{}` has no specification",
                                    path_as_friendly_rust_name(&f_trait.x.name.path),
                                    path_as_friendly_rust_name(&callee.path),
                                    typ_to_diagnostic_str(&caller_trait_typ_args[0]),
                                ),
                            )
                            .help("add an `assume_specification` for this method implementation")
                        })?;

                    // If we can directly resolve a call from f1 inside impl to f2 inside
                    // the same impl, then we don't try to pass a dictionary for impl from f1 to f2.
                    // This is a useful special case where we can avoid a spurious cyclic dependency
                    // error.
                    let filter = |p: &ImplPath| {
                        let f2 = &func_map[&callee];
                        if let (
                            FunctionKind::TraitMethodImpl { impl_path: caller_impl, .. },
                            FunctionKind::TraitMethodImpl { impl_path: callee_impl, .. },
                        ) = (&function.x.kind, &f2.x.kind)
                        {
                            &ImplPath::TraitImplPath(caller_impl.clone()) != p
                                || &ImplPath::TraitImplPath(callee_impl.clone()) != p
                        } else {
                            true
                        }
                    };
                    let impl_paths =
                        Arc::new(impl_paths.iter().filter(|p| filter(*p)).cloned().collect());

                    return Ok((callee, impl_paths));
                } else {
                    // In a normal body, we rely on impl_paths to detect cycles.
                    // Unfortunately, in an inherited body, we don't have impl_paths
                    // specialized to our impl, so we conservatively reject
                    // the call.
                    // (Note: it's not clear that this case is actually possible;
                    // we could consider this to be a panic rather than an Err.)
                    return Err(error(
                        span,
                        "call from provided method to same trait with different type arguments is not allowed",
                    ));
                }
            }
        }
    }
    Ok((callee, impl_paths))
}

fn check_modes(function: &Function, span: &Span) -> Result<(), VirErr> {
    if function.x.mode != Mode::Exec {
        return Err(error(span, "function for external trait must have mode `exec`"));
    }
    for param in function.x.params.iter() {
        if param.x.mode != Mode::Exec {
            return Err(error(
                span,
                "function for external trait must have all parameters have mode `exec`",
            ));
        }
    }
    if function.x.outer_ret.x.mode != Mode::Exec {
        return Err(error(
            span,
            "function for external trait must have all parameters have mode `exec`",
        ));
    }
    Ok(())
}

pub(crate) fn trait_bounds_to_ast(ctx: &Ctx, span: &Span, typ_bounds: &GenericBounds) -> Vec<Expr> {
    let mut bound_exprs: Vec<Expr> = Vec::new();
    for bound in typ_bounds.iter() {
        let exprx = match &**bound {
            GenericBoundX::Trait(trait_id, typ_args) => {
                let skip = match trait_id {
                    TraitId::Path(path) => !ctx.trait_map.contains_key(path),
                    TraitId::Sizedness(Sizedness::Sized) => false,
                    // we currently MetaSized and PointeeSized as equivalent (both representing
                    // size that's not known at compile time), so we don't emit a Sized bound
                    TraitId::Sizedness(_) => true,
                };
                if skip {
                    continue;
                }
                let op = crate::ast::NullaryOpr::TraitBound(trait_id.clone(), typ_args.clone());
                ExprX::NullaryOpr(op)
            }
            GenericBoundX::TypEquality(path, typ_args, name, typ) => {
                let op = crate::ast::NullaryOpr::TypEqualityBound(
                    path.clone(),
                    typ_args.clone(),
                    name.clone(),
                    typ.clone(),
                );
                ExprX::NullaryOpr(op)
            }
            GenericBoundX::ConstTyp(t1, t2) => {
                let op = crate::ast::NullaryOpr::ConstTypBound(t1.clone(), t2.clone());
                ExprX::NullaryOpr(op)
            }
        };
        bound_exprs.push(SpannedTyped::new(span, &Arc::new(TypX::Bool), exprx));
    }
    bound_exprs
}

pub(crate) fn trait_bound_to_air(
    ctx: &Ctx,
    trait_id: &TraitId,
    typ_args: &Typs,
) -> Option<air::ast::Expr> {
    if let TraitId::Path(path) = trait_id {
        if !ctx.trait_map.contains_key(path) {
            return None;
        }
    }
    let mut typ_exprs: Vec<air::ast::Expr> = Vec::new();
    for t in typ_args.iter() {
        typ_exprs.extend(typ_to_ids(ctx, t));
    }
    match trait_id {
        TraitId::Path(path) => Some(ident_apply(&ctx.name_ctxt.trait_bound(path), &typ_exprs)),
        // We treat both MetaSized and PointeeSized as unsized in AIR for now.
        // This may have to become more precise at some point in the future, but
        // collapsing the two should be sound since they don't lead to different
        // verification obligations.
        TraitId::Sizedness(Sizedness::MetaSized | Sizedness::PointeeSized) => None,
        TraitId::Sizedness(Sizedness::Sized) => {
            // sized bound only takes decorate param
            let typ_exprs = Arc::new(typ_exprs[0..1].to_vec());
            Some(ident_apply(&crate::def::sized_bound(), &typ_exprs))
        }
    }
}

pub(crate) fn typ_equality_bound_to_air(
    ctx: &Ctx,
    trait_path: &Path,
    typ_args: &Typs,
    name: &Ident,
    typ: &Typ,
) -> air::ast::Expr {
    let mut typ_exprs: Vec<air::ast::Expr> = Vec::new();
    for t in typ_args.iter() {
        typ_exprs.extend(typ_to_ids(ctx, t));
    }
    let ids = typ_to_ids(ctx, typ);
    assert!(ids.len() == 2);
    let idd = &ids[0];
    let idt = &ids[1];
    let pd = ident_apply(&ctx.name_ctxt.projection(true, trait_path, name), &typ_exprs);
    let pt = ident_apply(&ctx.name_ctxt.projection(false, trait_path, name), &typ_exprs);
    let eqd = air::ast_util::mk_eq(idd, &pd);
    let eqt = air::ast_util::mk_eq(idt, &pt);
    air::ast_util::mk_and(&vec![eqd, eqt])
}

pub(crate) fn const_typ_bound_to_air(ctx: &Ctx, c: &Typ, t: &Typ) -> air::ast::Expr {
    let t = if let TypX::Boxed(t) = &**t { t } else { t };
    let f = crate::ast_util::const_generic_to_primitive(t);
    let expr = air::ast_util::str_apply(f, &vec![crate::sst_to_air::typ_to_id(ctx, c)]);
    match crate::sst_to_air::typ_invariant(ctx, t, &expr) {
        Some(inv) => inv,
        _ => air::ast_util::mk_true(),
    }
}

pub(crate) fn trait_bounds_to_air(ctx: &Ctx, typ_bounds: &GenericBounds) -> Vec<air::ast::Expr> {
    let mut bound_exprs: Vec<air::ast::Expr> = Vec::new();
    for bound in typ_bounds.iter() {
        match &**bound {
            GenericBoundX::Trait(path, typ_args) => {
                if let Some(bound) = trait_bound_to_air(ctx, path, typ_args) {
                    bound_exprs.push(bound);
                }
            }
            GenericBoundX::TypEquality(path, typ_args, name, typ) => {
                bound_exprs.push(typ_equality_bound_to_air(ctx, path, typ_args, name, typ));
            }
            GenericBoundX::ConstTyp(c, t) => {
                bound_exprs.push(const_typ_bound_to_air(ctx, c, t));
            }
        }
    }
    bound_exprs
}

pub fn trait_decls_to_air(ctx: &Ctx, krate: &crate::sst::KrateSst) -> Commands {
    // Axioms about broadcast_forall and spec functions need justification
    // for any trait bounds.
    let mut commands: Vec<Command> = Vec::new();

    // Declare predicates for bounds
    //   (declare-fun tr_bound%T (... Dcr Type ...) Bool)
    // Also declare type id and to_dyn
    //   (declare-fun DYN%T (... Dcr Type ...) Type)
    //   (declare-fun to_dyn%T (... Dcr Type ... Poly) Poly)
    for tr in krate.traits.iter() {
        let mut tparams: Vec<air::ast::Typ> = Vec::new();
        let mut iparams: Vec<air::ast::Typ> = Vec::new();
        let mut dparams: Vec<air::ast::Typ> = Vec::new();
        tparams.extend(crate::def::types().iter().map(|s| str_typ(s))); // Self
        dparams.extend(crate::def::types().iter().map(|s| str_typ(s))); // Self
        for _ in tr.x.typ_params.iter() {
            tparams.extend(crate::def::types().iter().map(|s| str_typ(s)));
            iparams.extend(crate::def::types().iter().map(|s| str_typ(s)));
            dparams.extend(crate::def::types().iter().map(|s| str_typ(s)));
        }
        dparams.push(str_typ(crate::def::POLY));

        let decl_trait_bound = Arc::new(DeclX::Fun(
            ctx.name_ctxt.trait_bound(&tr.x.name),
            Arc::new(tparams),
            air::ast_util::bool_typ(),
        ));
        commands.push(Arc::new(CommandX::Global(decl_trait_bound)));

        if ctx.reached_dyn_traits.contains(&tr.x.name) {
            let decl_trait_id = Arc::new(DeclX::fun_or_const(
                ctx.name_ctxt.prefix_dyn_id(&tr.x.name),
                Arc::new(iparams),
                str_typ(crate::def::TYPE),
            ));
            let decl_to_dyn = Arc::new(DeclX::fun_or_const(
                ctx.name_ctxt.to_dyn(&tr.x.name),
                Arc::new(dparams),
                str_typ(crate::def::POLY),
            ));
            commands.push(Arc::new(CommandX::Global(decl_trait_id)));
            commands.push(Arc::new(CommandX::Global(decl_to_dyn)));

            // Typing axiom for to_dyn:
            //   forall Self, A1..Am, x. has_type(x, Self) ==>
            //     has_type(to_dyn%T(Self, A1..Am, x), DYN%T(A1..Am))
            use crate::ast_util::LowerUniqueVar;
            use air::ast::{BindX, Quant};
            use air::ast_util::{ident_binder, str_var};
            let typ_params = tr.x.typ_param_names_with_self();
            let typ_args: Vec<Typ> =
                typ_params.iter().map(|x| Arc::new(TypX::TypParam(x.clone()))).collect();
            let dyn_typ = Arc::new(TypX::Dyn(
                tr.x.name.clone(),
                Arc::new(typ_args[1..].to_vec()),
                Arc::new(vec![]),
            ));
            let x_name = "x!";
            let x = str_var(x_name);
            let mut to_dyn_args: Vec<air::ast::Expr> =
                typ_args.iter().flat_map(|t| typ_to_ids(ctx, t)).collect();
            to_dyn_args.push(x.clone());
            let to_dyn = ident_apply(&ctx.name_ctxt.to_dyn(&tr.x.name), &Arc::new(to_dyn_args));
            let hypothesis = crate::sst_to_air::expr_has_typ(ctx, &x, &typ_args[0]);
            let conclusion = crate::sst_to_air::expr_has_typ(ctx, &to_dyn, &dyn_typ);
            let mut binders: Vec<air::ast::Binder<air::ast::Typ>> = Vec::new();
            for typ_param in typ_params.iter() {
                for (x, t) in crate::def::suffix_typ_param_ids_types(typ_param) {
                    binders.push(ident_binder(&x.lower(), &str_typ(t)));
                }
            }
            binders.push(ident_binder(&Arc::new(x_name.to_string()), &str_typ(crate::def::POLY)));
            let qid = crate::def::new_internal_qid(
                ctx,
                format!("{}_has_type_to_dyn", path_as_friendly_rust_name(&tr.x.name)),
            );
            let bind = Arc::new(BindX::Quant(
                Quant::Forall,
                Arc::new(binders),
                Arc::new(vec![Arc::new(vec![to_dyn.clone()])]),
                qid,
            ));
            let forall = mk_bind_expr(&bind, &mk_implies(&hypothesis, &conclusion));
            commands.push(Arc::new(CommandX::Global(mk_unnamed_axiom(forall))));
        }
    }
    Arc::new(commands)
}

pub fn trait_bound_axioms(ctx: &Ctx, traits: &Vec<Trait>) -> Commands {
    // forall typ_params. #[trigger] tr_bound%T(typ_params) ==> typ_bounds
    // Example:
    //   trait T<A: U> where Self: Q<A> {}
    // -->
    //   forall Self, A. tr_bound%T(Self, A) ==> tr_bound%U(A) && tr_bound%Q(Self, A)
    let mut commands: Vec<Command> = Vec::new();
    for tr in traits {
        let typ_params = tr.x.typ_param_names_with_self();
        let typ_args: Vec<Typ> =
            typ_params.iter().map(|x| Arc::new(TypX::TypParam(x.clone()))).collect();
        if let Some(tr_bound) =
            trait_bound_to_air(ctx, &TraitId::Path(tr.x.name.clone()), &Arc::new(typ_args))
        {
            let all_bounds =
                tr.x.typ_bounds.iter().chain(tr.x.assoc_typs_bounds.iter()).cloned().collect();
            let typ_bounds = trait_bounds_to_air(ctx, &Arc::new(all_bounds));
            let qname = format!(
                "{}_{}",
                path_as_friendly_rust_name(&tr.x.name),
                crate::def::QID_TRAIT_TYPE_BOUNDS
            );
            let trigs = vec![tr_bound.clone()];
            let bind = crate::sst_to_air_func::func_bind_trig(
                ctx,
                qname,
                &Arc::new(typ_params),
                &Arc::new(vec![]),
                &trigs,
                None,
            );
            let imply = air::ast_util::mk_implies(&tr_bound, &air::ast_util::mk_and(&typ_bounds));
            let forall = mk_bind_expr(&bind, &imply);
            let axiom = Arc::new(DeclX::Axiom(air::ast::Axiom { named: None, expr: forall }));
            commands.push(Arc::new(CommandX::Global(axiom)));
        }
    }
    Arc::new(commands)
}

pub(crate) fn dyn_spec_fn_axiom(
    ctx: &Ctx,
    decl_commands: &mut Vec<Command>,
    trait_path: &Path,
    function: &crate::sst::FunctionSst,
) {
    // For spec functions, connect dyn T blanket impl to a specific impl of T:
    //   trait T<A1..Am> { spec fn f<C1..Cj>(self, x1..xk) }
    //   impl<B1..Bn> T<t1..tm> for t0
    // ==>
    //   (axiom (forall (B1..Bn C1..Cj (self! Poly) x1..xk) (!
    //      (=
    //       (T.f.? $dyn (DYN%T. t1..tm) t1..tm C1..Cj (to_dyn%T t0 t1..tm self!) x1..xk)
    //       (T.f.? $          t0        t1..tm C1..Cj                     self!  x1..xk)
    //      )
    //   )))
    // function.x.pars = self, x1...xk
    // function.x.typ_params = B1..Bn C1..Cj
    // trait_typ_args = t0 t1..tm
    // Note: we don't need anything for exec/proof functions,
    // because dyn T just uses T's requires/ensures.
    // Note: the receiver is what keeps the impls apart:
    // (to_dyn%T t0 t1..tm self!) remembers t0, so each impl only constrains f at dyn T
    // on values coerced from its own t0.
    // Without a receiver, the axiom would equate f at dyn T with f at every impl at once,
    // so we emit no axiom, and f at dyn T is uninterpreted.
    // (Rust requires `Self: Sized` for such an f in a dyn-compatible trait,
    // so only an external_trait_extension's f can be called on dyn T.)
    use crate::ast_util::LowerUniqueVar;
    let FunctionKind::TraitMethodImpl { method, trait_typ_args, .. } = &function.x.kind else {
        panic!("dyn_spec_fn_axiom expects TraitMethodImpl");
    };
    let trait_method = &ctx.func_map[method];
    if !trait_method.x.params.first().is_some_and(|p| p.x.name.0.as_str() == "self") {
        return;
    }
    let typ_args = trait_method_impl_typ_args(trait_method, trait_typ_args, &function.x.typ_params);
    let typ_ids: Vec<air::ast::Expr> =
        trait_typ_args.iter().flat_map(|targ| typ_to_ids(ctx, targ)).collect();
    let mut lhs_args: Vec<air::ast::Expr> = Vec::new();
    let mut rhs_args: Vec<air::ast::Expr> = Vec::new();
    for (n, targ) in typ_args.iter().enumerate() {
        rhs_args.extend(typ_to_ids(ctx, targ));
        if n == 0 {
            let typ_args_no_self = Arc::new(trait_typ_args.iter().skip(1).cloned().collect());
            let dyn_typ =
                Arc::new(TypX::Dyn(trait_path.clone(), typ_args_no_self, Arc::new(vec![])));
            lhs_args.extend(typ_to_ids(ctx, &dyn_typ));
        } else {
            lhs_args.extend(typ_to_ids(ctx, targ));
        }
    }
    for (n, param) in function.x.pars.iter().enumerate() {
        rhs_args.push(ident_var(&param.x.name.lower()));
        if n == 0 {
            let mut to_dyn_args = typ_ids.clone();
            to_dyn_args.push(ident_var(&param.x.name.lower()));
            lhs_args.push(ident_apply(&ctx.name_ctxt.to_dyn(trait_path), &to_dyn_args));
        } else {
            lhs_args.push(ident_var(&param.x.name.lower()));
        }
    }
    let name =
        crate::def::suffix_global_id(&crate::sst_to_air::fun_to_air_ident(&ctx.name_ctxt, &method));
    let lhs = ident_apply(&name, &Arc::new(lhs_args));
    let rhs = ident_apply(&name, &Arc::new(rhs_args));
    let f_eq = Arc::new(air::ast::ExprX::Binary(air::ast::BinaryOp::Eq, lhs.clone(), rhs));
    let qid = format!("{name}_to_dyn");
    let e_forall = mk_bind_expr(
        &crate::sst_to_air_func::func_bind(
            ctx,
            qid,
            &function.x.typ_params,
            &function.x.pars,
            &lhs,
            None,
        ),
        &f_eq,
    );
    let def_axiom = mk_unnamed_axiom(e_forall);
    decl_commands.push(Arc::new(CommandX::Global(def_axiom)));
}

pub(crate) fn dyn_auto_trait_spec_fn_axioms(
    ctx: &Ctx,
    decl_commands: &mut Vec<Command>,
    dyn_trait_path: &Path,
    function: &crate::sst::FunctionSst,
) {
    // The auto-trait bounds of a trait object do not change its spec methods:
    // a `dyn T + Send` value is a `dyn T` value with the same vtable, and Rust rejects
    // user impls of T (or of a supertrait of T) for `dyn T + ...` (E0371),
    // so the spec methods of T agree on `dyn T` with and without auto-trait decorations
    // (see TypDecoration::AutoTrait):
    //   trait T<A1..Am> { spec fn f<C1..Cj>(self, x1..xk) }
    // ==>
    //   for each auto trait X:
    //   (axiom (forall (d A1..Am C1..Cj (self! Poly) x1..xk) (!
    //      (=
    //       (T.f.? (AUTO_X d) (DYN%T. A1..Am) A1..Am C1..Cj self! x1..xk)
    //       (T.f.? d          (DYN%T. A1..Am) A1..Am C1..Cj self! x1..xk)
    //      )
    //   )))
    // The dyn types are (d, DYN%T. A1..Am) with d = $dyn decorated by sorted auto traits,
    // and these are the only types that Verus encodes with a decoration of the form (AUTO_X d).
    // Other types with DYN%T. A1..Am (such as &dyn T) do not have the form (AUTO_X d),
    // so the axiom says nothing about their impls (which may be user impls).
    // Note: we don't need anything for exec/proof functions,
    // because dyn T just uses T's requires/ensures.
    use crate::ast::AutoTrait;
    use crate::ast_util::LowerUniqueVar;
    use air::ast::{BindX, Quant};
    use air::ast_util::{ident_binder, str_apply};
    if !crate::context::DECORATE {
        return;
    }
    let FunctionKind::TraitMethodDecl { trait_path, .. } = &function.x.kind else {
        panic!("dyn_auto_trait_spec_fn_axioms expects TraitMethodDecl");
    };
    let Some(tr) = ctx.trait_map.get(trait_path) else { return };
    // function.x.typ_params = Self A1..Am C1..Cj
    let n_trait = tr.x.typ_params.len();
    let typ_params = &function.x.typ_params;
    assert!(typ_params.len() > n_trait);
    let typ_args: Vec<Typ> =
        typ_params.iter().map(|x| Arc::new(TypX::TypParam(x.clone()))).collect();
    let dyn_typ = Arc::new(TypX::Dyn(
        dyn_trait_path.clone(),
        Arc::new(typ_args[1..1 + n_trait].to_vec()),
        Arc::new(vec![]),
    ));
    let dyn_ids = typ_to_ids(ctx, &dyn_typ);
    assert!(dyn_ids.len() == 2);

    let self_ids = crate::def::suffix_typ_param_ids_types(&typ_params[0]);
    let (d_name, d_typ) = &self_ids[0];
    let d = ident_var(&d_name.lower());
    let mut binders: Vec<air::ast::Binder<air::ast::Typ>> = Vec::new();
    binders.push(ident_binder(&d_name.lower(), &str_typ(d_typ)));
    for typ_param in typ_params.iter().skip(1) {
        for (x, t) in crate::def::suffix_typ_param_ids_types(typ_param) {
            binders.push(ident_binder(&x.lower(), &str_typ(t)));
        }
    }
    for param in function.x.pars.iter() {
        let typ = crate::sst_to_air::typ_to_air(ctx, &param.x.typ);
        binders.push(ident_binder(&param.x.name.lower(), &typ));
    }
    let binders = Arc::new(binders);
    let mut other_args: Vec<air::ast::Expr> =
        typ_args[1..].iter().flat_map(|t| typ_to_ids(ctx, t)).collect();
    other_args.extend(function.x.pars.iter().map(|p| ident_var(&p.x.name.lower())));
    let name = crate::def::suffix_global_id(&crate::sst_to_air::fun_to_air_ident(
        &ctx.name_ctxt,
        &function.x.name,
    ));
    let app = |dcr: air::ast::Expr| {
        let mut args = vec![dcr, dyn_ids[1].clone()];
        args.extend(other_args.iter().cloned());
        ident_apply(&name, &Arc::new(args))
    };
    use AutoTrait::*;
    for a in [Send, Sync, Unpin, UnwindSafe, RefUnwindSafe] {
        let dx = str_apply(crate::def::decorate_auto_trait(a), &vec![d.clone()]);
        let lhs = app(dx);
        let rhs = app(d.clone());
        let f_eq = Arc::new(air::ast::ExprX::Binary(air::ast::BinaryOp::Eq, lhs.clone(), rhs));
        let qid = crate::def::new_internal_qid(
            ctx,
            format!("{name}_dyn_{}", crate::def::decorate_auto_trait(a)),
        );
        let bind = Arc::new(BindX::Quant(
            Quant::Forall,
            binders.clone(),
            Arc::new(vec![Arc::new(vec![lhs])]),
            qid,
        ));
        let e_forall = mk_bind_expr(&bind, &f_eq);
        decl_commands.push(Arc::new(CommandX::Global(mk_unnamed_axiom(e_forall))));
    }
}

// For a trait method impl, return the type arguments that instantiate the trait method:
// trait_typ_args (Self and the trait generics) followed by the impl method's own generics.
// The trait method declares [Self, trait generics..., method generics...],
// while the impl method declares [impl generics..., method generics...].
// We use the impl's names for the method generics, since inherited defaults rename them.
pub(crate) fn trait_method_impl_typ_args(
    trait_method: &Function,
    trait_typ_args: &Typs,
    impl_typ_params: &Idents,
) -> Typs {
    // Count the method's own generics.
    let trait_method_own_generic_param_count =
        trait_method.x.typ_params.len() - trait_typ_args.len();
    // The index where the method's own generics begin, after the impl generics.
    let impl_method_generic_params_start =
        impl_typ_params.len() - trait_method_own_generic_param_count;
    let mut typ_args = (**trait_typ_args).clone();
    for x in &impl_typ_params[impl_method_generic_params_start..] {
        typ_args.push(Arc::new(TypX::TypParam(x.clone())));
    }
    Arc::new(typ_args)
}

// Consider a trait impl like:
//   impl<A, B: T> U<A, B, B::X> for S { ... }
// This is an impl for U<S, A, B, B::X>.
// Naively, we might generate axioms triggered on U<S, A, B, B::X>.
// However, such a trigger could fail to match U<t0, t1, t2, t3>
// if t3 didn't have exactly the form B::X.
// So it's better to use a trigger that hides the B::X behind a fresh "hole" type parameter H0:
//   U<S, A, B, H0>
// with a restriction inside the axiom that H0 = B::X.
// This function returns a new type with projections replace by holes,
// along with a vector of H = typ equations.
pub(crate) fn hide_projections(typs: &Typs) -> (Typs, Vec<(Ident, Typ)>) {
    use crate::ast_visitor::{AstVisitor, NoScoper, Rewrite};
    struct ProjVisitor {
        holes: Vec<(Ident, Typ)>,
    }
    impl AstVisitor<Rewrite, (), NoScoper> for ProjVisitor {
        fn visit_typ(&mut self, typ: &Typ) -> Result<Typ, ()> {
            match &**typ {
                TypX::Projection { .. } => {
                    let x = crate::def::proj_param(self.holes.len());
                    self.holes.push((x.clone(), typ.clone()));
                    Ok(Arc::new(TypX::TypParam(x)))
                }
                _ => self.visit_typ_rec(typ),
            }
        }
    }
    let mut visitor = ProjVisitor { holes: Vec::new() };
    let typs = visitor.visit_typs(typs).expect("hide_projections");
    (Arc::new(typs), visitor.holes)
}

// Example: impl<A, B: T<X = A>> U<B> for u8
// Example: impl<A, B: T<X = S<A>>> U<B> for u8
// In these, A is unconstrained by "U<B> for u8".
// We need to either add terms to the trigger or remove A from the typ_params.
// Return value: ((substitutions A := t), extra trigger terms)
pub(crate) fn fix_missing_trigger_params(
    typ_params: &mut Idents,
    typ_bounds: &mut GenericBounds,
    trait_typ_args: &Typs,
) -> (Vec<(Ident, Typ)>, Vec<Typ>) {
    let mut substitutions: Vec<(Ident, Typ)> = Vec::new();
    let mut extra_trigger_terms: Vec<Typ> = Vec::new();
    let mut already_in_trigger = crate::sst_util::free_vars_typs(trait_typ_args);
    if typ_params.iter().all(|p| already_in_trigger.contains(p)) {
        // By far the common case is that no fixups are needed:
        return (substitutions, extra_trigger_terms);
    }

    // First, look for variables A that can be eliminated from typ_params via substitution
    // (this is the good case where we can strictly improve the triggering)
    loop {
        // Collect all candidates A for which an equality bound T(args)::X == A
        // Compute free vars of args of all candidates
        let mut candidates: Vec<(usize, Ident, (Path, Typs, Ident))> = Vec::new();
        let mut candidate_free_vars: HashSet<Ident> = HashSet::new();
        for (i, bound) in typ_bounds.iter().enumerate() {
            if let GenericBoundX::TypEquality(path, args, assoc, typ) = &**bound {
                if let TypX::TypParam(a) = &**typ {
                    if typ_params.contains(a) && !already_in_trigger.contains(a) {
                        let candidate = (i, a.clone(), (path.clone(), args.clone(), assoc.clone()));
                        candidates.push(candidate);
                        for t in args.iter() {
                            crate::sst_util::free_vars_typ_insert(t, &mut candidate_free_vars);
                        }
                    }
                }
            }
        }
        // Pick an A that does not appear in candidate_free_vars
        if let Some((i, a, g)) =
            candidates.iter().find(|(_, a, _)| !candidate_free_vars.contains(a))
        {
            let (trait_path, trait_typ_args, name) = g.clone();
            let a_typ = Arc::new(TypX::Projection { trait_typ_args, trait_path, name });

            // Substitute to eliminate A
            Arc::make_mut(typ_params).retain(|p| p != a);
            Arc::make_mut(typ_bounds).remove(*i);
            let mut typ_substs: HashMap<Ident, Typ> = HashMap::new();
            typ_substs.insert(a.clone(), a_typ.clone());
            for (_, t) in substitutions.iter_mut() {
                *t = crate::sst_util::subst_typ(&typ_substs, t);
            }
            for bound in Arc::make_mut(typ_bounds).iter_mut() {
                *bound = crate::sst_util::subst_typ_in_bound(&typ_substs, bound);
            }
            substitutions.push((a.clone(), a_typ));
            // Repeat to find next round candidates in revised typ_bounds
            continue;
        }
        break;
    }

    // Second, for any remaining variables A, arbitrarily pick terms containing A for the trigger,
    // preferring right hand sides of equalities (like S<A> in the example above)
    // (this is the bad case where we might choose triggers that are too restrictive)
    let mut candidate_terms1: Vec<Typ> = Vec::new();
    let mut candidate_terms2: Vec<Typ> = Vec::new();
    for bound in typ_bounds.iter() {
        match &**bound {
            GenericBoundX::Trait(_, typs) => {
                candidate_terms2.extend(typs.iter().cloned());
            }
            GenericBoundX::TypEquality(_, typs, _, typ) => {
                candidate_terms1.push(typ.clone());
                candidate_terms2.extend(typs.iter().cloned());
            }
            GenericBoundX::ConstTyp(t1, t2) => {
                candidate_terms2.push(t1.clone());
                candidate_terms2.push(t2.clone());
            }
        }
    }
    candidate_terms1.append(&mut candidate_terms2);
    'next: for p in typ_params.iter() {
        if already_in_trigger.contains(p) {
            continue;
        }
        for t in &candidate_terms1 {
            if crate::sst_util::free_vars_typ(t).contains(p) {
                extra_trigger_terms.push(t.clone());
                crate::sst_util::free_vars_typ_insert(t, &mut already_in_trigger);
                continue 'next;
            }
        }
    }

    (substitutions, extra_trigger_terms)
}

pub(crate) fn fix_missing_trigger_params_fn(
    ctx: &Ctx,
    impl_path: &Path,
    fn_typ_params: &mut Idents,
    typ_bounds: &mut GenericBounds,
    trait_typ_args: &Typs,
) -> (Option<air::ast::Bind>, Vec<Typ>) {
    // FunctionX typ_params contains both the trait impl type params and the inner function params
    // REVIEW: maybe these should be kept separate in FunctionX;
    // it's inconvenient here to have to split them up and put them back together.
    let trait_impl = &ctx.impl_map[impl_path];
    assert!(*trait_impl.x.typ_params == fn_typ_params[0..trait_impl.x.typ_params.len()]);
    let mut typ_params = trait_impl.x.typ_params.clone();
    let (substitutions, extra_trigger_terms) =
        fix_missing_trigger_params(&mut typ_params, typ_bounds, trait_typ_args);
    Arc::make_mut(&mut typ_params)
        .extend(fn_typ_params[trait_impl.x.typ_params.len()..].iter().cloned());
    *fn_typ_params = typ_params;
    let substs = if substitutions.len() == 0 {
        None
    } else {
        use crate::ast_util::LowerUniqueVar;
        use crate::def::suffix_typ_param_ids;
        use air::ast::{BindX, Binder};
        use air::ast_util::ident_binder;
        let mut binders: Vec<Binder<air::ast::Expr>> = Vec::new();
        for (x, typ) in substitutions.iter() {
            let typ_ids = typ_to_ids(ctx, &typ);
            let xs: Vec<Ident> = suffix_typ_param_ids(x).iter().map(|x| x.lower()).collect();
            binders.push(ident_binder(&xs[0], &typ_ids[0]));
            if crate::context::DECORATE {
                binders.push(ident_binder(&xs[1], &typ_ids[1]));
            }
        }
        Some(Arc::new(BindX::Let(Arc::new(binders))))
    };
    (substs, extra_trigger_terms)
}

pub fn trait_impl_to_air(ctx: &Ctx, imp: &TraitImpl) -> Commands {
    // Axiom for bounds predicates (based on trait impls)
    // forall typ_params. typ_bounds ==> tr_bound%T(...typ_args...)
    // Example:
    //   trait T1 {}
    //   trait T2<A> {}
    //   impl<A: T1> T2<Set<A>> for S<Seq<A>>
    // -->
    //   forall A. tr_bound%T1(A) ==> tr_bound%T2(S<Seq<A>>, Set<A>)
    let mut typ_params = imp.x.typ_params.clone();
    let mut typ_bounds = imp.x.typ_bounds.clone();
    let (_, extra_trigger_terms) =
        fix_missing_trigger_params(&mut typ_params, &mut typ_bounds, &imp.x.trait_typ_args);
    let (trait_typ_args, holes) = hide_projections(&imp.x.trait_typ_args);
    let (typ_params, eqs) = crate::sst_to_air_func::hide_projections_air(ctx, &typ_params, holes);
    let tr_bound =
        match trait_bound_to_air(ctx, &TraitId::Path(imp.x.trait_path.clone()), &trait_typ_args) {
            Some(tr_bound) => tr_bound,
            _ => {
                return Arc::new(vec![]);
            }
        };
    let name =
        format!("{}_{}", path_as_friendly_rust_name(&imp.x.impl_path), crate::def::QID_TRAIT_IMPL);
    let mut trigs = vec![tr_bound.clone()];
    for extra_trigger_term in extra_trigger_terms.iter() {
        trigs.push(crate::sst_to_air::typ_to_id(ctx, extra_trigger_term));
    }
    let bind = crate::sst_to_air_func::func_bind_trig(
        ctx,
        name,
        &typ_params,
        &Arc::new(vec![]),
        &trigs,
        None,
    );
    let mut req_bounds = trait_bounds_to_air(ctx, &typ_bounds);
    req_bounds.extend(eqs);
    let imply = mk_implies(&air::ast_util::mk_and(&req_bounds), &tr_bound);
    let forall = mk_bind_expr(&bind, &imply);
    let axiom = mk_unnamed_axiom(forall);
    Arc::new(vec![Arc::new(CommandX::Global(axiom))])
}

pub type MergedTraits = Arc<MergedTraitsX>;
pub struct MergedTraitsX {
    pub traits: Vec<Trait>,
    pub trait_impls: Vec<TraitImpl>,

    pub trait_map: HashMap<Path, Trait>,
}

// Allow multiple external_trait_specification to specify different members of the same trait,
// so that we don't have to specify all of the default members of a trait at once (e.g. Iterator).
// We merge partial specifications together here.
pub fn merge_external_traits(
    krate: &Krate,
    other_crates: &[Krate],
) -> Result<MergedTraits, VirErr> {
    use crate::ast_util::generic_bounds_equal;
    use crate::well_formed::trait_conflict_error;
    let mut traits: Vec<Trait> = Vec::new();
    let mut prev_trait_index: HashMap<Path, usize> = HashMap::new();
    for t in other_crates.iter().flat_map(|k| k.traits.iter()).chain(krate.traits.iter()) {
        if t.x.proxy.is_some() {
            if let Some(index) = prev_trait_index.get(&t.x.name) {
                let prev = &traits[*index];
                // merge t into prev
                let TraitX {
                    name,
                    proxy,
                    visibility,
                    typ_params,
                    typ_bounds,
                    assoc_typs,
                    assoc_typs_bounds,
                    mut methods,
                    is_unsafe,
                    dyn_compatible,
                    mut external_trait_extension,
                } = prev.x.clone();
                assert!(name == t.x.name);
                if visibility != t.x.visibility {
                    return Err(trait_conflict_error(prev, t, "mismatched visibilities"));
                }
                if typ_params != t.x.typ_params {
                    return Err(trait_conflict_error(prev, t, "mismatched type parameters"));
                }
                let mut assoc_typs = (*assoc_typs).clone();
                for assoc_typ in t.x.assoc_typs.iter() {
                    if !assoc_typs.contains(assoc_typ) {
                        assoc_typs.push(assoc_typ.clone());
                    }
                }
                let assoc_typs = Arc::new(assoc_typs);
                let mut typ_bounds = (*typ_bounds).clone();
                for b in t.x.typ_bounds.iter() {
                    if !typ_bounds.iter().any(|b2| generic_bounds_equal(b, b2)) {
                        typ_bounds.push(b.clone());
                    }
                }
                let typ_bounds = Arc::new(typ_bounds);
                let mut assoc_typs_bounds = (*assoc_typs_bounds).clone();
                for b in t.x.assoc_typs_bounds.iter() {
                    if !assoc_typs_bounds.iter().any(|b2| generic_bounds_equal(b, b2)) {
                        assoc_typs_bounds.push(b.clone());
                    }
                }
                let assoc_typs_bounds = Arc::new(assoc_typs_bounds);
                for m in t.x.methods.iter() {
                    if methods.iter().any(|m2| m == m2) {
                        return Err(trait_conflict_error(
                            prev,
                            t,
                            &format!(
                                "duplicate method {}",
                                crate::ast_util::fun_as_friendly_rust_name(m)
                            ),
                        ));
                    }
                }
                methods = Arc::new(methods.iter().chain(t.x.methods.iter()).cloned().collect());
                for ext in t.x.external_trait_extension.iter() {
                    if !external_trait_extension.contains(ext) {
                        external_trait_extension.push(ext.clone());
                    }
                }
                let prevx = TraitX {
                    name,
                    proxy,
                    visibility,
                    typ_params,
                    typ_bounds,
                    assoc_typs,
                    assoc_typs_bounds,
                    methods,
                    is_unsafe,
                    dyn_compatible: dyn_compatible.clone(),
                    external_trait_extension,
                };
                traits[*index] = prev.new_x(prevx);
            } else {
                prev_trait_index.insert(t.x.name.clone(), traits.len());
                traits.push(t.clone());
            }
        } else {
            traits.push(t.clone());
        }
    }

    // If there are multiple external_trait_extensions for the same trait,
    // they are all merged into the trait (see trait_extensions::eliminate_trait_extensions),
    // so their methods must have distinct names
    let trait_index: HashMap<Path, usize> =
        traits.iter().enumerate().map(|(i, t)| (t.x.name.clone(), i)).collect();
    for t in traits.iter() {
        let mut names: HashMap<crate::ast::Segment, &Trait> = HashMap::new();
        for (extension, _) in t.x.external_trait_extension.iter() {
            let Some(i) = trait_index.get(extension) else { continue };
            let ext = &traits[*i];
            for m in ext.x.methods.iter() {
                let name = m.path.last_segment();
                if let Some(prev_ext) = names.get(&name) {
                    return Err(error(
                        &ext.span,
                        format!(
                            "spec function `{}` is declared by more than one `external_trait_extension` for trait `{}`",
                            name,
                            path_as_friendly_rust_name(&t.x.name),
                        ),
                    )
                    .secondary_span(&prev_ext.span));
                }
                names.insert(name, ext);
            }
        }
    }

    // Also remove any duplicate auto-imported trait impls:
    let mut trait_impls: Vec<TraitImpl> = Vec::new();
    let mut trait_impl_set: HashSet<Path> = HashSet::new();
    for ti in other_crates.iter().flat_map(|k| k.trait_impls.iter()).chain(krate.trait_impls.iter())
    {
        if ti.x.auto_imported && trait_impl_set.contains(&ti.x.impl_path) {
            continue;
        }
        trait_impls.push(ti.clone());
        trait_impl_set.insert(ti.x.impl_path.clone());
    }

    let mt = Arc::new(MergedTraitsX {
        trait_map: traits.iter().map(|t| (t.x.name.clone(), t.clone())).collect(),
        traits: traits,
        trait_impls: trait_impls,
    });
    Ok(mt)
}

pub(crate) fn find_trait_impl_from_extension(
    extension: &TraitImpl,
    trait_impl_map: &HashMap<Path, TraitImpl>,
    origin_trait_path: &Path,
) -> Result<TraitImpl, VirErr> {
    let mut candidates: Vec<TraitImpl> = Vec::new();
    for imp in extension.x.trait_typ_arg_impls.x.iter() {
        if let ImplPath::TraitImplPath(imp) = imp {
            if let Some(candidate) = trait_impl_map.get(imp) {
                if &candidate.x.trait_path == origin_trait_path
                    && !candidate.x.external_trait_blanket
                {
                    candidates.push(candidate.clone());
                }
            }
        }
    }
    for candidate in candidates.iter() {
        if candidate.x.typ_params == extension.x.typ_params
            && crate::ast_util::n_types_equal(
                &candidate.x.trait_typ_args,
                &extension.x.trait_typ_args,
            )
        {
            return Ok(candidate.clone());
        }
    }
    let mut err = error(
        &extension.span,
        format!(
            "impl for {} must have a matching impl for {}, with the same type parameter names and trait arguments",
            path_as_friendly_rust_name(&extension.x.trait_path),
            path_as_friendly_rust_name(&origin_trait_path),
        ),
    );
    for candidate in candidates.iter() {
        err = err.secondary_span(&candidate.span)
    }
    return Err(err);
}

/// An impl of TSpecImpl attaches specifications (via TSpec) to the matching impl of T.
/// If the impl of T is not verified (e.g. it is written outside verus!, marked external,
/// or only declared via assume_specification),
/// nothing checks the impl of T against these specifications,
/// so the impl of TSpecImpl is an assumption and must be marked as such
/// with #[verifier::assume_external_impl].
///
/// Only check impls written in the current crate. Imported impls were checked when
/// their defining crate was verified, which may have been exempt as vstd or --is-core.
/// The caller skips this check when verifying vstd itself, including with --is-core.
pub fn check_assume_external_impls(krate: &Krate, current_crate: &CrateId) -> Result<(), VirErr> {
    let mut extension_to_trait: HashMap<Path, Path> = HashMap::new();
    for t in krate.traits.iter() {
        for (extension, _) in t.x.external_trait_extension.iter() {
            extension_to_trait.insert(extension.clone(), t.x.name.clone());
        }
    }
    let trait_impl_map: HashMap<Path, TraitImpl> =
        krate.trait_impls.iter().map(|ti| (ti.x.impl_path.clone(), ti.clone())).collect();
    for trait_impl in krate.trait_impls.iter() {
        if &trait_impl.x.impl_path.krate != current_crate || trait_impl.x.external_trait_blanket {
            continue;
        }
        let Some(t) = extension_to_trait.get(&trait_impl.x.trait_path) else { continue };
        // (if there is no matching impl, the error is reported elsewhere;
        // see trait_extensions::eliminate_trait_extensions)
        if let Ok(origin) = find_trait_impl_from_extension(trait_impl, &trait_impl_map, t) {
            check_assume_external_impl(trait_impl, &origin, t)?;
        }
    }
    Ok(())
}

fn check_assume_external_impl(
    extension: &TraitImpl,
    origin: &TraitImpl,
    origin_trait_path: &Path,
) -> Result<(), VirErr> {
    if extension.x.auto_imported
        || extension.x.impl_path == crate::def::synthesized_extension_impl_path(&origin.x.impl_path)
    {
        // Not written by the user in Verus code,
        // so it only inherits the default specifications from TSpec
        return Ok(());
    }
    match (origin.x.is_external, extension.x.assume_external_impl) {
        (true, false) => Err(error(
            &extension.span,
            format!(
                "the matching impl for `{}` is not verified, \
                so the specifications in this impl are unverified assumptions about it",
                path_as_friendly_rust_name(origin_trait_path),
            ),
        )
        .secondary_label(&origin.span, "unverified impl")
        .help(
            "mark this impl with `#[verifier::assume_external_impl]` to accept these assumptions",
        )),
        (false, true) => Err(error(
            &extension.span,
            format!(
                "`#[verifier::assume_external_impl]` is unnecessary, \
                because the matching impl for `{}` is verified",
                path_as_friendly_rust_name(origin_trait_path),
            ),
        )
        .secondary_span(&origin.span)),
        _ => Ok(()),
    }
}

/// Can a value of type `typ` hold a value whose datatype has a `#[verifier::type_invariant]`
/// (also inside the fields of its datatype, or in its type arguments)? Verified code may assume
/// the invariant of such a value, since `use_type_invariant` is available for it. The type
/// parameters and projections that `generic` does not resolve count as holding one.
fn typ_may_hold_invariant(
    datatypes: &HashMap<&Dt, &Datatype>,
    visiting: &mut HashSet<Dt>,
    generic: &dyn Fn(&Typ) -> Option<bool>,
    typ: &Typ,
) -> bool {
    let rec = |visiting: &mut HashSet<Dt>, t: &Typ| {
        typ_may_hold_invariant(datatypes, visiting, generic, t)
    };
    match &**typ {
        TypX::Bool
        | TypX::Int(_)
        | TypX::Real
        | TypX::Float(_)
        | TypX::TypeId
        | TypX::ConstInt(_)
        | TypX::ConstBool(_)
        | TypX::Air(_) => false,
        TypX::SpecFn(ts, t) | TypX::AnonymousClosure(ts, t, _, _) => {
            ts.iter().any(|t| rec(visiting, t)) || rec(visiting, t)
        }
        TypX::FnDef(_, ts, _) | TypX::Primitive(_, ts) => ts.iter().any(|t| rec(visiting, t)),
        TypX::Decorate(_, _, t) | TypX::Boxed(t) | TypX::MutRef(t) => rec(visiting, t),
        TypX::Datatype(dt, ts, _) => {
            if ts.iter().any(|t| rec(visiting, t)) {
                return true;
            }
            if let Dt::Tuple(_) = dt {
                return false;
            }
            let Some(d) = datatypes.get(dt) else { return true };
            if d.x.user_defined_invariant_fn.is_some() {
                return true;
            }
            if !visiting.insert(dt.clone()) {
                return false;
            }
            // The datatype's own type parameters are covered by its arguments above
            let field_generic = |t: &Typ| match &**t {
                TypX::TypParam(_) => Some(false),
                _ => None,
            };
            let holds = d.x.variants.iter().any(|v| {
                v.fields
                    .iter()
                    .any(|f| typ_may_hold_invariant(datatypes, visiting, &field_generic, &f.a.0))
            });
            visiting.remove(dt);
            holds
        }
        TypX::TypParam(_) | TypX::Projection { .. } => generic(typ).unwrap_or(true),
        TypX::Dyn(..) | TypX::Opaque { .. } | TypX::PointeeMetadata(_) => true,
    }
}

/// Does a caller of the trait method `f` assume something about the impl that a call through
/// the trait reaches? That is its `ensures`, its `returns`, for exec methods its `no_unwind`
/// and `opens_invariants` restrictions, and for exec and proof methods the type invariants of
/// the values that it returns or leaves behind in a `&mut` parameter (`holds_invariant` decides
/// this for a type). `requires` is the caller's obligation, not an assumption.
fn trait_method_spec_is_assumed(f: &Function, holds_invariant: &dyn Fn(&Typ) -> bool) -> bool {
    use crate::ast::{MaskSpec, UnwindSpec};
    // (the trait-default ensures `ensure.1` hold only for the default body)
    if !f.x.ensure.0.is_empty() || f.x.returns.is_some() {
        return true;
    }
    if f.x.mode == Mode::Spec {
        return false;
    }
    let mut_param = |typ: &Typ| match &**typ {
        TypX::MutRef(t) => holds_invariant(t),
        TypX::Decorate(_, _, t) => matches!(&**t, TypX::MutRef(t) if holds_invariant(t)),
        _ => false,
    };
    if holds_invariant(&f.x.outer_ret.x.typ) || f.x.params.iter().any(|p| mut_param(&p.x.typ)) {
        return true;
    }
    if f.x.mode != Mode::Exec {
        return false;
    }
    let unwind =
        matches!(f.x.unwind_spec, Some(UnwindSpec::NoUnwind | UnwindSpec::NoUnwindWhen(_)));
    let mask = match &f.x.mask_spec {
        // exec functions may open any invariant by default
        None => false,
        Some(MaskSpec::InvariantOpensExcept(_, except)) => !except.is_empty(),
        Some(MaskSpec::InvariantOpens(..) | MaskSpec::InvariantOpensSet(..)) => true,
    };
    unwind || mask
}

/// An impl of a trait known to Verus that rustc has but that no crate's VIR has: the filters
/// for external impls dropped it (where clauses or associated types that Verus does not
/// support), or it is in a crate that Verus did not process
pub struct UnknownTraitImpl {
    pub impl_path: Path,
    pub trait_path: Path,
    pub span: Span,
}

/// With `--no-cheating`: Verus takes an impl that it does not verify (written outside
/// `verus!`, or `#[verifier::external]`) to meet its trait's specification. A generic
/// function `f<T: Tr>` is verified under `Tr`'s `ensures`, so a call `f::<X>()` (or a coercion
/// of an `X` to `dyn Tr`) assumes them of `X`'s impl; for a proof method, no call is even needed,
/// since a broadcast lemma over `T: Tr` is instantiated for `X` by the solver. These are
/// assumptions, so `--no-cheating` rejects
/// - uses of such an impl of a trait with an exec or proof method whose specification is assumed
///   (and that the impl does not inherit from the trait's verified default): calls and `dyn`
///   coercions in this crate's untrusted functions, and the opaque return types of the untrusted
///   functions that this crate has, also through the impls that satisfy the bounds of a used
///   impl's associated types and trait arguments, and
/// - such impls of traits with proof methods whose specification is assumed (see
///   `trait_method_spec_is_assumed`).
/// Impls that rustc has but the VIR does not (`unknown_impls`) count as such impls for their
/// uses. Not rejected: impls the user trusts (`#[verus::trusted]`), the output of the standard
/// library's derive macros, and impls in `trusted_crates`.
pub fn check_no_cheating_unverified_impls(
    krate: &Krate,
    imported: &[Krate],
    unknown_impls: &[UnknownTraitImpl],
    current_crate: &CrateId,
    trusted_crates: &[CrateId],
) -> Result<(), VirErr> {
    // `krate` is pruned, so it may lack the traits and trait methods of imported crates
    let funs: HashMap<&Fun, &Function> = imported
        .iter()
        .flat_map(|k| k.functions.iter())
        .chain(krate.functions.iter())
        .map(|f| (&f.x.name, f))
        .collect();
    let traits: HashMap<&Path, &Trait> = imported
        .iter()
        .flat_map(|k| k.traits.iter())
        .chain(krate.traits.iter())
        .map(|t| (&t.x.name, t))
        .collect();
    let trusted_crate = |k: &CrateId| matches!(k, CrateId::Internal) || trusted_crates.contains(k);
    let datatypes: HashMap<&Dt, &Datatype> = imported
        .iter()
        .flat_map(|k| k.datatypes.iter())
        .chain(krate.datatypes.iter())
        .map(|d| (&d.x.name, d))
        .collect();
    let assoc_typ_impls: HashMap<(&Path, &Ident), &Typ> = imported
        .iter()
        .flat_map(|k| k.assoc_type_impls.iter())
        .chain(krate.assoc_type_impls.iter())
        .map(|a| ((&a.x.impl_path, &a.x.name), &a.x.typ))
        .collect();
    // The trait's methods whose specification a caller assumes, except those in `inherited`.
    // A method that cannot be found counts as assumed. `impl_path` and `trait_typ_args` are
    // those of the impl, if known; they give the types of `Self`, the other trait arguments
    // and the associated types, for the methods' type invariant assumptions.
    let assumed_methods =
        |tr: &Trait, inherited: &[Fun], ti: Option<(&Path, &Typs)>| -> Vec<(Fun, Option<Mode>)> {
            let may_hold = |t: &Typ, generic: &dyn Fn(&Typ) -> Option<bool>| {
                typ_may_hold_invariant(&datatypes, &mut HashSet::new(), generic, t)
            };
            // type parameters of the impl, and of the method, may be anything
            let impl_generic = |_: &Typ| None;
            let method_generic = |t: &Typ| -> Option<bool> {
                let (impl_path, trait_typ_args) = ti?;
                match &**t {
                    TypX::TypParam(x) if *x == crate::def::trait_self_type_param() => {
                        Some(may_hold(trait_typ_args.get(0)?, &impl_generic))
                    }
                    TypX::TypParam(x) => {
                        let i = tr.x.typ_params.iter().position(|(p, _)| p == x)?;
                        Some(may_hold(trait_typ_args.get(i + 1)?, &impl_generic))
                    }
                    TypX::Projection { trait_path, name, .. } if *trait_path == tr.x.name => {
                        let typ = assoc_typ_impls.get(&(impl_path, name))?;
                        Some(may_hold(typ, &impl_generic))
                    }
                    _ => None,
                }
            };
            let holds_invariant = |t: &Typ| may_hold(t, &method_generic);
            let mut assumed = Vec::new();
            for m in tr.x.methods.iter() {
                if inherited.contains(m) {
                    continue;
                }
                match funs.get(m) {
                    Some(f) if !trait_method_spec_is_assumed(f, &holds_invariant) => {}
                    Some(f) => assumed.push((m.clone(), Some(f.x.mode))),
                    None => assumed.push((m.clone(), None)),
                }
            }
            assumed
        };
    let impl_help = |impl_path: &Path| {
        if &impl_path.krate == current_crate {
            "write the impl inside `verus!`, or mark it `#[verus::trusted]`"
        } else {
            "the impl is in a dependency: write it inside `verus!` there, or mark it \
            `#[verus::trusted]` there"
        }
    };
    // impl path -> (span of the impl, trait path, method whose specification is assumed)
    let mut unverified: HashMap<Path, (Span, Path, Fun)> = HashMap::new();
    for ti in krate.trait_impls.iter() {
        if !ti.x.is_external
            || ti.x.no_cheating_trusted
            || ti.x.external_trait_blanket
            || trusted_crate(&ti.x.impl_path.krate)
        {
            continue;
        }
        let Some(tr) = traits.get(&ti.x.trait_path) else { continue };
        let assumed = assumed_methods(
            tr,
            &ti.x.inherited_default_methods,
            Some((&ti.x.impl_path, &ti.x.trait_typ_args)),
        );
        for (m, mode) in assumed.iter() {
            if *mode != Some(Mode::Exec) {
                let in_crate = if &ti.x.impl_path.krate == current_crate {
                    "".to_string()
                } else {
                    format!(" (in a dependency, `{}`)", path_as_friendly_rust_name(&ti.x.impl_path))
                };
                let kind = if *mode == Some(Mode::Proof) { "proof function" } else { "method" };
                return Err(error(
                    &ti.span,
                    format!(
                        "this impl of `{}` is not verified, but Verus assumes that its {} `{}` meets the trait's specification{}: not allowed with `--no-cheating`",
                        path_as_friendly_rust_name(&ti.x.trait_path),
                        kind,
                        crate::ast_util::fun_as_friendly_rust_name(m),
                        in_crate,
                    ),
                )
                .help(impl_help(&ti.x.impl_path)));
            }
        }
        if let Some((m, _)) = assumed.first() {
            unverified.insert(
                ti.x.impl_path.clone(),
                (ti.span.clone(), ti.x.trait_path.clone(), m.clone()),
            );
        }
    }
    for u in unknown_impls.iter() {
        if trusted_crate(&u.impl_path.krate) {
            continue;
        }
        let Some(tr) = traits.get(&u.trait_path) else { continue };
        // which default methods the impl inherits is not known here
        if let Some((m, _)) = assumed_methods(tr, &[], None).first() {
            unverified
                .entry(u.impl_path.clone())
                .or_insert_with(|| (u.span.clone(), u.trait_path.clone(), m.clone()));
        }
    }
    if unverified.is_empty() {
        return Ok(());
    }
    // A used impl also uses the impls that satisfy the bounds of its associated types
    // (`impl Tr for X { type O = O; }` with `trait Tr { type O: Oracle; }` uses `O`'s `Oracle`
    // impl) and of its trait's type arguments.
    let mut impl_deps: HashMap<&Path, Vec<&ImplPath>> = HashMap::new();
    for k in imported.iter().chain(std::iter::once(krate)) {
        for ati in k.assoc_type_impls.iter() {
            impl_deps.entry(&ati.x.impl_path).or_default().extend(ati.x.impl_paths.iter());
        }
        for ti in k.trait_impls.iter() {
            impl_deps.entry(&ti.x.impl_path).or_default().extend(ti.x.trait_typ_arg_impls.x.iter());
        }
    }
    let check_uses = |span: &Span, impl_paths: &ImplPaths| -> Result<(), VirErr> {
        let mut seen: HashSet<&Path> = HashSet::new();
        let mut todo: Vec<&ImplPath> = impl_paths.iter().collect();
        while let Some(impl_path) = todo.pop() {
            let ImplPath::TraitImplPath(p) = impl_path else { continue };
            if !seen.insert(p) {
                continue;
            }
            if let Some((impl_span, trait_path, m)) = unverified.get(p) {
                return Err(error(
                    span,
                    format!(
                        "this uses an impl of `{}` that Verus does not verify, and assumes that its `{}` meets the trait's specification: not allowed with `--no-cheating`",
                        path_as_friendly_rust_name(trait_path),
                        crate::ast_util::fun_as_friendly_rust_name(m),
                    ),
                )
                .secondary_label(impl_span, "unverified impl")
                .help(impl_help(p)));
            }
            if let Some(deps) = impl_deps.get(p) {
                todo.extend(deps.iter().copied());
            }
        }
        Ok(())
    };
    for function in krate.functions.iter() {
        if function.x.attrs.no_cheating_trusted
            || crate::def::trait_inherit_default_method_name(&function.x.name).is_some()
        {
            continue;
        }
        // A caller sees an opaque return type only through its bounds, which the impls of
        // the hidden type satisfy; this holds for the functions of dependencies too, which
        // `krate` has if this crate uses them.
        for eq in function.x.return_opaque_type_eqs.iter() {
            check_uses(&function.span, &eq.impl_paths)?;
        }
        if &function.x.name.path.krate != current_crate {
            continue;
        }
        crate::ast_visitor::function_visitor_check(function, &mut |expr| -> Result<(), VirErr> {
            match &expr.x {
                ExprX::Call { target: CallTarget::Fun(kind, _, _, impl_paths, _), .. } => {
                    check_uses(&expr.span, impl_paths)?;
                    if let CallTargetKind::DynamicResolved { impl_paths, .. } = kind {
                        check_uses(&expr.span, impl_paths)?;
                    }
                }
                ExprX::Call { target: CallTarget::BuiltinSpecFun(_, _, impl_paths), .. } => {
                    check_uses(&expr.span, impl_paths)?;
                }
                ExprX::UnaryOpr(crate::ast::UnaryOpr::ToDyn(_, impl_paths), _) => {
                    check_uses(&expr.span, impl_paths)?;
                }
                _ => {}
            }
            Ok(())
        })?;
    }
    Ok(())
}

// Is an impl of the form impl<A: ?Sized + ...> T<...> for A
fn is_unsized_blanket_impl(ti: &TraitImpl) -> bool {
    // trait_typ_args[0] is the Self argument
    if let TypX::TypParam(slf) = &*ti.x.trait_typ_args[0] {
        // Self type is just a TypParam, so we have a blanket impl
        for bound in ti.x.typ_bounds.iter() {
            if let GenericBoundX::Trait(TraitId::Sizedness(Sizedness::Sized), targs) = &**bound {
                if targs.len() == 1 {
                    if let TypX::TypParam(p) = &*targs[0] {
                        if p == slf {
                            // we do have a Sized bound; we're not unsized
                            return false;
                        }
                    }
                }
            }
        }
        // If we don't have a Sized bound on slf, we consider it unsized
        true
    } else {
        false
    }
}

// TODO: delete this when https://github.com/rust-lang/rust/issues/57893 is fixed
pub fn get_dyn_traits(krate: &Krate) -> HashSet<Path> {
    use crate::ast_visitor::{AstVisitor, WalkTypVisitorEnv};
    let mut dyn_traits: HashSet<Path> = HashSet::new();
    let ft = &|dyn_traits: &mut HashSet<Path>, typ: &Typ| {
        if let TypX::Dyn(trait_path, _, _) = &**typ {
            dyn_traits.insert(trait_path.clone());
        }
        Ok(())
    };
    let mut visitor = WalkTypVisitorEnv { env: &mut dyn_traits, ft };
    visitor.visit_krate(krate).unwrap();
    dyn_traits
}

// A contract proved for each concrete Self need not hold after substituting dyn T:
// for example, a quantifier over &Self then ranges over all implementations.
// Permit receiver reads and the dispatch Self argument of receiver calls;
// conservatively reject other uses in logical and operational contracts.
fn check_dyn_spec(f: &Function) -> Result<(), ()> {
    use crate::ast::{PlaceX, UnaryOp, VarIdent};
    use crate::ast_visitor::{AstVisitor, NoScoper, Walk};

    struct Visitor<'a> {
        receiver: Option<&'a VarIdent>,
    }

    impl Visitor<'_> {
        fn is_receiver_place(&self, place: &Place) -> bool {
            match &place.x {
                PlaceX::Local(v) => self.receiver == Some(v),
                PlaceX::DerefMut(p) => self.is_receiver_place(p),
                PlaceX::Temporary(e) => self.is_receiver_expr(e),
                _ => false,
            }
        }

        fn is_receiver_expr(&self, expr: &Expr) -> bool {
            match &expr.x {
                ExprX::Var(v) | ExprX::VarAt(v, _) => self.receiver == Some(v),
                ExprX::ReadPlace(p, _) | ExprX::ImplicitReborrowOrSpecRead(p, _, _) => {
                    self.is_receiver_place(p)
                }
                ExprX::Old(e)
                | ExprX::Unary(UnaryOp::MutRefCurrent | UnaryOp::MutRefFuture(_), e) => {
                    self.is_receiver_expr(e)
                }
                _ => false,
            }
        }
    }

    impl AstVisitor<Walk, (), NoScoper> for Visitor<'_> {
        fn visit_typ(&mut self, typ: &Typ) -> Result<(), ()> {
            match &**typ {
                TypX::TypParam(p) if *p == crate::def::trait_self_type_param() => Err(()),
                _ => self.visit_typ_rec(typ),
            }
        }

        fn visit_expr(&mut self, expr: &Expr) -> Result<(), ()> {
            if self.is_receiver_expr(expr) {
                return Ok(());
            }
            if let ExprX::Call {
                target: CallTarget::Fun(CallTargetKind::Dynamic, _, typs, _, _),
                args,
                post_args,
                body,
            } = &expr.x
            {
                if args.first().is_some_and(|a| self.is_receiver_expr(a))
                    && typs.first().is_some_and(
                        |t| matches!(&**t, TypX::TypParam(p) if *p == crate::def::trait_self_type_param()),
                    )
                {
                    self.visit_typ(&expr.typ)?;
                    // The first type argument selects the receiver's implementation.
                    // Other type arguments can introduce independent uses of Self.
                    for typ in typs.iter().skip(1) {
                        self.visit_typ(typ)?;
                    }
                    self.visit_exprs(args)?;
                    self.visit_opt_expr(post_args)?;
                    return self.visit_opt_expr(body);
                }
            }
            self.visit_expr_rec(expr)
        }

        fn visit_stmt(&mut self, stmt: &crate::ast::Stmt) -> Result<(), ()> {
            self.visit_stmt_rec(stmt)
        }

        fn visit_pattern(&mut self, pattern: &crate::ast::Pattern) -> Result<(), ()> {
            self.visit_pattern_rec(pattern)
        }

        fn visit_place(&mut self, place: &Place) -> Result<(), ()> {
            if self.is_receiver_place(place) { Ok(()) } else { self.visit_place_rec(place) }
        }
    }

    let FunctionX {
        name: _,
        proxy: _,
        kind: _,
        visibility: _,
        body_visibility: _,
        opaqueness: _,
        owning_module: _,
        mode: _,
        typ_params: _,
        typ_bounds: _,
        params,
        outer_ret: _,
        inner_ret: _,
        require,
        ensure: (ensure0, ensure1),
        returns,
        decrease,
        decrease_when,
        decrease_by: _,
        fndef_axioms,
        mask_spec,
        atomic_update,
        unwind_spec,
        item_kind: _,
        attrs: _,
        body: _,
        return_opaque_type_eqs: _,
        extra_dependencies: _,
        hidden: _,
    } = &f.x;
    let receiver = params.first().filter(|p| p.x.name.0.as_str() == "self");
    let mut visitor = Visitor { receiver: receiver.map(|p| &p.x.name) };
    visitor.visit_exprs(require)?;
    visitor.visit_exprs(ensure0)?;
    visitor.visit_exprs(ensure1)?;
    visitor.visit_opt_expr(returns)?;
    visitor.visit_exprs(decrease)?;
    visitor.visit_opt_expr(decrease_when)?;
    visitor.visit_opt_exprs(fndef_axioms)?;
    if let Some(mask_spec) = mask_spec {
        visitor.visit_mask_spec(mask_spec)?;
    }
    visitor.visit_opt_expr(atomic_update)?;
    if let Some(unwind_spec) = unwind_spec {
        visitor.visit_unwind_spec(unwind_spec)?;
    }
    Ok(())
}

// This extends the trait dyn compatibility rules from
// https://doc.rust-lang.org/reference/items/traits.html .
// See https://github.com/verus-lang/verus/discussions/1047 .
fn compute_dyn_compatibility(
    tr_map: &HashMap<Path, Trait>,
    unsized_blanketed_traits: &HashSet<Path>,
    fun_map: &HashMap<Fun, Function>,
    dyn_map: &mut HashMap<Path, Arc<crate::ast::DynCompatible>>,
    tr_path: &Path,
) -> Arc<crate::ast::DynCompatible> {
    use crate::ast::DynCompatible;
    if !tr_map.contains_key(tr_path) {
        panic!("compute_dyn_compatibility: missing trait {:?}", tr_path);
    }
    let tr = &tr_map[tr_path];
    let mut unsized_blanket_super = None;
    for bound in tr.x.typ_bounds.iter() {
        if let GenericBoundX::Trait(TraitId::Path(super_tr), targs) = &**bound {
            if targs.len() >= 1 {
                if let TypX::TypParam(p) = &*targs[0] {
                    if *p == crate::def::trait_self_type_param() {
                        let d = get_dyn_compatibility(
                            tr_map,
                            unsized_blanketed_traits,
                            fun_map,
                            dyn_map,
                            super_tr,
                        );
                        match &*d {
                            DynCompatible::Accept => {}
                            DynCompatible::Reject { reason } => {
                                let reason = format!(
                                    "supertrait {} is not verus-dyn-compatible: {}",
                                    path_as_friendly_rust_name(super_tr),
                                    reason,
                                );
                                return Arc::new(DynCompatible::Reject { reason });
                            }
                            DynCompatible::RejectUnsizedBlanketImpl { .. } => {
                                unsized_blanket_super = Some(d.clone());
                            }
                        }
                    }
                }
            }
        }
    }
    'method: for fun in tr.x.methods.iter() {
        if !fun_map.contains_key(fun) {
            panic!("compute_dyn_compatibility: missing function {:?}", fun);
        }
        let f = &fun_map[fun];
        for bound in f.x.typ_bounds.iter() {
            if let GenericBoundX::Trait(TraitId::Sizedness(Sizedness::Sized), targs) = &**bound {
                if targs.len() == 1 {
                    if let TypX::TypParam(p) = &*targs[0] {
                        if *p == crate::def::trait_self_type_param() {
                            // Self: Sized means an explicitly non-dispatchable function
                            // that can't be called through dyn (because dyn isn't Sized).
                            // So this function has no dyn requirements.
                            continue 'method;
                        }
                    }
                }
            }
        }
        // If we reach here, f must be dispatchable to allow dyn
        // Key property: "self" must be tracked or exec to allow ensures
        // (a "spec" self can be forged, which would would allow unfounded ensures)
        let f_name = path_as_friendly_rust_name(&fun.path);
        if f.x.mode == Mode::Spec {
            // No ensures clauses allowed for spec functions
            if f.x.ensure.0.len() + f.x.ensure.1.len() > 0 {
                let reason = format!("spec fn {f_name} cannot have `ensures`");
                return Arc::new(DynCompatible::Reject { reason });
            }
        } else {
            if f.x.params.len() == 0 {
                // Rust should already check that there is a self parameter
                let reason = format!("Verus internal error: {f_name} has no self parameter");
                return Arc::new(DynCompatible::Reject { reason });
            }
            let self_param = &f.x.params[0];
            if self_param.x.mode != f.x.mode {
                // self argument must have a mode equal to the function mode
                let m = if f.x.mode == Mode::Exec { "exec" } else { "tracked" };
                let reason = format!("self parameter of function {f_name} must be {m}");
                return Arc::new(DynCompatible::Reject { reason });
            }
        }
        if check_dyn_spec(f).is_err() {
            let reason =
                format!("specification of function {f_name} uses Self outside of the receiver");
            return Arc::new(DynCompatible::Reject { reason });
        }
    }
    if let Some(d) = unsized_blanket_super {
        d
    } else if unsized_blanketed_traits.contains(tr_path) {
        Arc::new(DynCompatible::RejectUnsizedBlanketImpl { trait_path: tr_path.clone() })
    } else {
        Arc::new(DynCompatible::Accept)
    }
}

fn get_dyn_compatibility(
    tr_map: &HashMap<Path, Trait>,
    unsized_blanketed_traits: &HashSet<Path>,
    fun_map: &HashMap<Fun, Function>,
    dyn_map: &mut HashMap<Path, Arc<crate::ast::DynCompatible>>,
    tr_path: &Path,
) -> Arc<crate::ast::DynCompatible> {
    if dyn_map.contains_key(tr_path) {
        return dyn_map[tr_path].clone();
    } else {
        let d =
            compute_dyn_compatibility(tr_map, unsized_blanketed_traits, fun_map, dyn_map, tr_path);
        assert!(!dyn_map.contains_key(tr_path));
        dyn_map.insert(tr_path.clone(), d.clone());
        d
    }
}

/// Compute dyn_compatible for each trait declared in krate.
///
/// A trait may be specified piecewise across several crates
/// (via multiple external_trait_specification declarations).
/// For such traits, dyn compatibility is computed on the merged trait,
/// since a downstream specification can add methods/specs that make the trait
/// no longer verus-dyn-compatible.
/// If an upstream crate has already treated such a trait as verus-dyn-compatible
/// (and so may have exported facts relying on dyn T: T),
/// but the merged trait is not verus-dyn-compatible, the merge is rejected.
pub fn set_krate_dyn_compatibility(
    imported: &Vec<Krate>,
    merged_traits: &MergedTraits,
    krate: &mut crate::ast::KrateX,
) -> Result<(), VirErr> {
    use crate::ast::DynCompatible;
    let tr_map: &HashMap<Path, Trait> = &merged_traits.trait_map;
    let mut fun_map: HashMap<Fun, Function> = HashMap::new();
    for f in imported.iter().flat_map(|k| k.functions.iter()).chain(krate.functions.iter()) {
        fun_map.insert(f.x.name.clone(), f.clone());
    }
    let mut unsized_blanketed_traits: HashSet<Path> = HashSet::new();
    for ti in merged_traits.trait_impls.iter() {
        if is_unsized_blanket_impl(ti) {
            unsized_blanketed_traits.insert(ti.x.trait_path.clone());
        }
    }
    let local_traits: HashSet<Path> = krate.traits.iter().map(|t| t.x.name.clone()).collect();
    // For each trait, the verdicts computed by the imported crates that declare it
    let mut imported_verdicts: HashMap<Path, Vec<(Trait, Arc<DynCompatible>)>> = HashMap::new();
    for k in imported {
        for tr in &k.traits {
            let d = tr.x.dyn_compatible.as_ref().expect("imported dyn_compatible").clone();
            imported_verdicts.entry(tr.x.name.clone()).or_default().push((tr.clone(), d));
        }
    }
    // Reuse an imported verdict only if the trait is declared by exactly one crate;
    // otherwise, recompute the verdict on the merged trait.
    let mut dyn_map: HashMap<Path, Arc<DynCompatible>> = HashMap::new();
    for (path, verdicts) in imported_verdicts.iter() {
        if verdicts.len() == 1 && !local_traits.contains(path) {
            dyn_map.insert(path.clone(), verdicts[0].1.clone());
        }
    }
    for tr in merged_traits.traits.iter() {
        let path = &tr.x.name;
        let Some(verdicts) = imported_verdicts.get(path) else { continue };
        if verdicts.len() == 1 && !local_traits.contains(path) {
            continue;
        }
        let d =
            get_dyn_compatibility(tr_map, &unsized_blanketed_traits, &fun_map, &mut dyn_map, path);
        if matches!(&*d, DynCompatible::Accept) {
            continue;
        }
        if let Some((upstream, _)) =
            verdicts.iter().find(|(_, v)| matches!(&**v, DynCompatible::Accept))
        {
            let reason = match &*d {
                DynCompatible::Accept => unreachable!(),
                DynCompatible::Reject { reason } => reason.clone(),
                DynCompatible::RejectUnsizedBlanketImpl { .. } => {
                    "it has an unsized blanket impl".to_string()
                }
            };
            // The crate that declared a particular copy of the trait
            // (via external_trait_specification, or the trait itself)
            let spec_crate = |t: &Trait| match &t.x.proxy {
                Some(proxy) => proxy.x.krate.to_string(),
                None => t.x.name.krate.to_string(),
            };
            let name = path_as_friendly_rust_name(path);
            let local = krate.traits.iter().find(|t| &t.x.name == path);
            // Blame the first imported copy that is itself not dyn-compatible;
            // otherwise blame the local copy;
            // otherwise, the combination of the imported copies is to blame.
            let culprit = verdicts.iter().find(|(_, v)| !matches!(&**v, DynCompatible::Accept));
            let (span, culprit_desc) = match (culprit, local) {
                (Some((t, _)), _) => (&t.span, format!("crate `{}`", spec_crate(t))),
                (None, Some(t)) => (&t.span, format!("crate `{}`", spec_crate(t))),
                (None, None) => {
                    let mut crates: Vec<String> =
                        verdicts.iter().map(|(t, _)| format!("`{}`", spec_crate(t))).collect();
                    crates.dedup();
                    (
                        &tr.span,
                        format!("the combined specifications from crates {}", crates.join(", ")),
                    )
                }
            };
            let upstream_crate = spec_crate(upstream);
            return Err(crate::messages::error(
                span,
                format!(
                    "{culprit_desc} makes trait `{name}` not Verus dyn-compatible ({reason}), \
                    but crate `{upstream_crate}` already treats `{name}` as Verus dyn-compatible"
                ),
            )
            .secondary_label(
                &upstream.span,
                format!("crate `{upstream_crate}` specifies `{name}` here"),
            ));
        }
    }
    for tr in &mut krate.traits {
        assert!(tr.x.dyn_compatible.is_none());
        let d = get_dyn_compatibility(
            tr_map,
            &unsized_blanketed_traits,
            &fun_map,
            &mut dyn_map,
            &tr.x.name,
        );
        Arc::make_mut(tr).x.dyn_compatible = Some(d);
    }
    Ok(())
}
