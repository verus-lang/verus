use crate::attributes::get_verifier_attrs;
use crate::context::{BodyCtxt, Context};
use crate::resolve_traits::{ResolutionResult, ResolvedItem};
use crate::rust_to_vir_impl::ExternalInfo;
use crate::rust_to_vir_path::def_id_to_vir_path;
use crate::util::err_span;
use crate::verus_items::{self, BuiltinTypeItem, RustItem, VerusItem};
use crate::{internal_err, unsupported_err, unsupported_err_unless};
use rustc_ast::{BindingMode, ByRef, Mutability};
use rustc_hir::{GenericParam, GenericParamKind, Generics, HirId, LifetimeParamKind, QPath, Ty};
use rustc_infer::infer::TyCtxtInferExt;
use rustc_middle::ty::{
    AdtDef, AliasTyKind, BoundVarIndexKind, BoundVarReplacerDelegate, Clause, ClauseKind,
    ConstKind, GenericArg, GenericArgKind, GenericParamDefKind, IsRigid, TermKind, TyCtxt, TyKind,
    TypeFoldable, TypeFolder, TypeSuperFoldable, TypeVisitableExt, TypingMode, ValTreeKind, Value,
    Visibility,
};
use rustc_middle::ty::{TraitClause, TypingEnv};
use rustc_span::Span;
use rustc_span::def_id::DefId;
use rustc_span::symbol::{Ident, kw};
use rustc_trait_selection::infer::InferCtxtExt;
use rustc_trait_selection::solve::BuiltinImplSource;
use std::collections::HashMap;
use std::ops::DerefMut;
use std::sync::Arc;
use vir::ast::{
    Dt, GenericBoundX, Idents, ImplPath, IntRange, IntegerTypeBitwidth, Mode, OpaqueType,
    OpaqueTypeX, OpaqueTypes, Path, Primitive, Sizedness, TraitId, Typ, TypDecorationArg, TypX,
    Typs, VarIdent, VirErr, VirErrAs,
};
use vir::ast_util::{str_unique_var, types_equal, undecorate_typ};

pub(crate) fn def_id_to_datatype<'tcx, 'hir>(
    tcx: TyCtxt<'tcx>,
    verus_items: &crate::verus_items::VerusItems,
    path_def_id_map: Option<impl DerefMut<Target = HashMap<Path, DefId>>>,
    def_id: DefId,
    typ_args: Typs,
    impl_paths: vir::ast::ImplPaths,
) -> TypX {
    TypX::Datatype(
        Dt::Path(def_id_to_vir_path(tcx, verus_items, def_id, path_def_id_map)),
        typ_args,
        impl_paths,
    )
}

pub(crate) fn no_body_param_to_var<'tcx>(ident: &Ident, index: usize) -> VarIdent {
    let name = if ident.name == kw::Underscore {
        format!("%param{index}")
    } else {
        ident.as_str().to_string()
    };
    str_unique_var(&name, vir::ast::VarIdentDisambiguate::NoBodyParam)
}

pub(crate) fn local_to_var<'tcx>(ident: &Ident, local_id: rustc_hir::ItemLocalId) -> VarIdent {
    let dis = vir::ast::VarIdentDisambiguate::RustcId(local_id.index());
    str_unique_var(&ident.to_string(), dis)
}

pub(crate) fn qpath_to_ident<'tcx>(
    tcx: TyCtxt<'tcx>,
    qpath: &QPath<'tcx>,
) -> Option<vir::ast::VarIdent> {
    use rustc_hir::def::Res;
    use rustc_hir::{Node, Pat, PatKind};
    if let QPath::Resolved(None, rustc_hir::Path { res: Res::Local(id), .. }) = qpath {
        if let Node::Pat(Pat {
            kind: PatKind::Binding(BindingMode(ByRef::No, Mutability::Not), hir_id, x, None),
            ..
        }) = tcx.hir_node(*id)
        {
            Some(local_to_var(x, hir_id.local_id))
        } else {
            None
        }
    } else {
        None
    }
}

pub(crate) fn clean_all_escaping_bound_vars<
    'tcx,
    T: rustc_middle::ty::TypeFoldable<TyCtxt<'tcx>>,
>(
    tcx: TyCtxt<'tcx>,
    value: T,
    param_env_src: DefId,
) -> T {
    let mut regions = HashMap::new();
    let delegate = rustc_middle::ty::FnMutDelegate {
        regions: &mut |br| {
            *regions.entry(br).or_insert(rustc_middle::ty::Region::new_late_param(
                tcx,
                param_env_src,
                rustc_middle::ty::LateParamRegionKind::from_bound(br.var, br.kind),
            ))
        },
        types: &mut |b| panic!("unexpected bound ty in binder: {:?}", b),
        consts: &mut |b| panic!("unexpected bound ct in binder: {:?}", b),
    };

    replace_all_escaping_bound_vars_uncached(tcx, value, delegate)
}

// This implementation is based off of of the impl of
// replace_escaping_bound_vars with a minor change
// https://doc.rust-lang.org/1.73.0/nightly-rustc/src/rustc_middle/ty/fold.rs.html#296
//
// The reason we need to modify it is this:
// when we move into a binder (via 'skip_binder') we need to
// replace all the vars in the binder. 'replace_escaping_bound_vars_uncached' is meant
// to do this, but it only replaces the vars at one level, the level currently being
// stripped off. However, when we're ready to call this, we might have already
// called skip_binder multiple times before ever even calling get_impl_paths.
//
// This modified version of replace_escaping_bound_vars_uncached will replace ALL
// escaped bound vars, including the ones at higher binding levels.
fn replace_all_escaping_bound_vars_uncached<
    'tcx,
    T: rustc_middle::ty::TypeFoldable<TyCtxt<'tcx>>,
>(
    tcx: TyCtxt<'tcx>,
    value: T,
    delegate: impl BoundVarReplacerDelegate<'tcx>,
) -> T {
    if !value.has_escaping_bound_vars() {
        value
    } else {
        let mut replacer = BoundVarReplacer::new(tcx, delegate);
        value.fold_with(&mut replacer)
    }
}

struct BoundVarReplacer<'tcx, D> {
    tcx: TyCtxt<'tcx>,
    current_index: rustc_middle::ty::DebruijnIndex,
    delegate: D,
}

impl<'tcx, D: BoundVarReplacerDelegate<'tcx>> BoundVarReplacer<'tcx, D> {
    fn new(tcx: TyCtxt<'tcx>, delegate: D) -> Self {
        BoundVarReplacer { tcx, current_index: rustc_middle::ty::INNERMOST, delegate }
    }
}

impl<'tcx, D> TypeFolder<TyCtxt<'tcx>> for BoundVarReplacer<'tcx, D>
where
    D: BoundVarReplacerDelegate<'tcx>,
{
    fn cx(&self) -> TyCtxt<'tcx> {
        self.tcx
    }

    fn fold_binder<T: TypeFoldable<TyCtxt<'tcx>>>(
        &mut self,
        t: rustc_middle::ty::Binder<'tcx, T>,
    ) -> rustc_middle::ty::Binder<'tcx, T> {
        self.current_index.shift_in(1);
        let t = t.super_fold_with(self);
        self.current_index.shift_out(1);
        t
    }

    fn fold_ty(&mut self, t: rustc_middle::ty::Ty<'tcx>) -> rustc_middle::ty::Ty<'tcx> {
        match *t.kind() {
            rustc_middle::ty::Bound(BoundVarIndexKind::Bound(debruijn), bound_ty)
                if debruijn == self.current_index =>
            {
                let ty = self.delegate.replace_ty(bound_ty);
                debug_assert!(!ty.has_vars_bound_above(rustc_middle::ty::INNERMOST));
                rustc_middle::ty::shift_vars(self.tcx, ty, self.current_index.as_u32())
            }
            _ if t.has_vars_bound_at_or_above(self.current_index) => t.super_fold_with(self),
            _ => t,
        }
    }

    fn fold_region(&mut self, r: rustc_middle::ty::Region<'tcx>) -> rustc_middle::ty::Region<'tcx> {
        match r.kind() {
            // NOTE(verus): This is the one change, we replace == with >=
            rustc_middle::ty::ReBound(BoundVarIndexKind::Bound(debruijn), br)
                if debruijn >= self.current_index =>
            {
                let region = self.delegate.replace_region(br);
                if let rustc_middle::ty::ReBound(BoundVarIndexKind::Bound(debruijn1), br) =
                    region.kind()
                {
                    assert_eq!(debruijn1, rustc_middle::ty::INNERMOST);
                    rustc_middle::ty::Region::new_bound(self.tcx, debruijn, br)
                } else {
                    region
                }
            }
            _ => r,
        }
    }

    fn fold_const(&mut self, ct: rustc_middle::ty::Const<'tcx>) -> rustc_middle::ty::Const<'tcx> {
        match ct.kind() {
            ConstKind::Bound(BoundVarIndexKind::Bound(debruijn), bound_const)
                if debruijn == self.current_index =>
            {
                let ct = self.delegate.replace_const(bound_const);
                debug_assert!(!ct.has_vars_bound_above(rustc_middle::ty::INNERMOST));
                rustc_middle::ty::shift_vars(self.tcx, ct, self.current_index.as_u32())
            }
            _ => ct.super_fold_with(self),
        }
    }

    fn fold_predicate<P: rustc_type_ir::PredicateProxy<TyCtxt<'tcx>>>(&mut self, p: P) -> P {
        if p.has_vars_bound_at_or_above(self.current_index) { p.super_fold_with(self) } else { p }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct ClauseFrom<'tcx> {
    clause: Clause<'tcx>,
    is_self_trait_bound: bool,
    source_id: DefId,
    span: Span,
}

// rustc 1.99 does not reference the binder's vars from the args, but this will fail loudly if that changes
pub(crate) fn fn_def_args<'tcx>(
    args: rustc_middle::ty::Binder<'tcx, rustc_middle::ty::GenericArgsRef<'tcx>>,
    span: Span,
) -> Result<rustc_middle::ty::GenericArgsRef<'tcx>, VirErr> {
    match args.no_bound_vars() {
        Some(args) => Ok(args),
        None => {
            unsupported_err!(span, "function item type whose generic arguments use bound variables")
        }
    }
}

fn instantiate_pred_clauses<'tcx>(
    tcx: TyCtxt<'tcx>,
    mut def_id: DefId,
    args: rustc_middle::ty::GenericArgsRef<'tcx>,
) -> Vec<(Option<ClauseFrom<'tcx>>, Clause<'tcx>)> {
    // We could get the information directly like this:
    let direct_clauses: Vec<Clause<'tcx>> = tcx
        .clauses_of(def_id)
        .instantiate(tcx, args)
        .clauses
        .into_iter()
        .map(|c| c.skip_norm_wip())
        .collect();
    // but we need a little more information, so we manually reimplement some of instantiate here:
    let mut ancestors: Vec<DefId> = Vec::new();
    loop {
        ancestors.push(def_id);
        let preds = tcx.clauses_of(def_id);
        if let Some(id) = preds.parent {
            def_id = id;
        } else {
            break;
        }
    }
    let mut clauses: Vec<(Option<ClauseFrom<'tcx>>, Clause<'tcx>)> = Vec::new();
    for def_id in ancestors.iter().rev() {
        let preds = tcx.clauses_of(*def_id);
        for (clause, span) in preds.clauses {
            // This is based on GenericClauses.instantiate_into, which is close to what
            // we need but doesn't track the relation between the uninstantiated and
            // instantiated clauses.
            let inst = rustc_middle::ty::EarlyBinder::bind(tcx, *clause)
                .instantiate(tcx, args)
                .skip_norm_wip();
            let is_self_trait_bound = *span == rustc_span::DUMMY_SP;
            if is_self_trait_bound {
                if let ClauseKind::Trait(TraitClause { trait_ref, .. }) =
                    clause.kind().skip_binder()
                {
                    assert!(trait_ref.def_id == *def_id);
                    assert!(args.len() > 0);
                    match trait_ref.args.types().collect::<Vec<_>>()[0].kind() {
                        TyKind::Param(param) if param.name == kw::SelfUpper => (),
                        _ => panic!("expected Self: Trait bound to have args[0] = Self"),
                    }
                } else {
                    panic!("expected Self: Trait bound to be TraitClause");
                }
            }
            let clause_from = ClauseFrom {
                clause: *clause,
                is_self_trait_bound,
                source_id: *def_id,
                span: *span,
            };
            clauses.push((Some(clause_from), inst));
        }
    }
    // just in case, check that the results mach the direct version of instantiate:
    assert!(direct_clauses == clauses.iter().map(|(_, c)| *c).collect::<Vec<_>>());
    clauses
}

pub(crate) fn get_impl_paths<'tcx>(
    tcx: TyCtxt<'tcx>,
    verus_items: &crate::verus_items::VerusItems,
    param_env_src: DefId,
    target_id: DefId,
    node_substs: &'tcx rustc_middle::ty::List<rustc_middle::ty::GenericArg<'tcx>>,
    remove_self_trait_bound: Option<(DefId, &mut Option<vir::ast::ImplPath>)>,
    span: Span,
) -> Result<vir::ast::ImplPaths, VirErr> {
    let clauses = instantiate_pred_clauses(tcx, target_id, node_substs);
    get_impl_paths_for_clauses(
        tcx,
        verus_items,
        param_env_src,
        clauses,
        remove_self_trait_bound,
        span,
    )
}

pub(crate) fn get_impl_paths_for_clauses<'tcx>(
    tcx: TyCtxt<'tcx>,
    verus_items: &crate::verus_items::VerusItems,
    param_env_src: DefId,
    clauses: Vec<(Option<ClauseFrom<'tcx>>, Clause<'tcx>)>,
    remove_self_trait_bound: Option<(DefId, &mut Option<vir::ast::ImplPath>)>,
    span: Span,
) -> Result<vir::ast::ImplPaths, VirErr> {
    impl_paths_for_clauses(
        tcx,
        verus_items,
        param_env_src,
        clauses,
        remove_self_trait_bound,
        span,
        false,
    )
}

/// `value` with each opaque type replaced by its hidden type, recursively, and with projections
/// normalized where they can be (a projection may normalize to an opaque type, e.g.,
/// `<fn item as FnOnce<()>>::Output`), for the bounds that a hidden type meets: a value of
/// another function's opaque type in it carries that function's hidden type's impls, also when
/// the function is generic, of another crate, or not in VIR, or when the body that uses the
/// function is not in VIR (see hidden_type_impl_paths). A local opaque type's hidden type is the
/// one rustc's typeck fixes, as in opaque_def_to_vir (rustc's `type_of` would run mir_borrowck,
/// which needs Verus's erasure); another crate's comes from its metadata.
fn reveal_opaque_types<'tcx, T: TypeFoldable<TyCtxt<'tcx>>>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    value: T,
    span: Span,
) -> Result<T, VirErr> {
    struct Reveal<'tcx> {
        tcx: TyCtxt<'tcx>,
        typing_env: TypingEnv<'tcx>,
        depth: usize,
    }
    impl<'tcx> rustc_middle::ty::FallibleTypeFolder<TyCtxt<'tcx>> for Reveal<'tcx> {
        type Error = ();
        fn cx(&self) -> TyCtxt<'tcx> {
            self.tcx
        }
        fn try_fold_ty(
            &mut self,
            ty: rustc_middle::ty::Ty<'tcx>,
        ) -> Result<rustc_middle::ty::Ty<'tcx>, ()> {
            let ty = ty.try_super_fold_with(self)?;
            let TyKind::Alias(_, al) = ty.kind() else { return Ok(ty) };
            let revealed = match al.kind {
                AliasTyKind::Opaque { def_id } => {
                    let hidden_ty = match def_id.as_local() {
                        Some(local_id) => self.tcx.type_of_opaque_hir_typeck(local_id),
                        None => self.tcx.type_of(def_id),
                    };
                    let hidden_ty = hidden_ty.instantiate(self.tcx, al.args).skip_norm_wip();
                    self.tcx.erase_and_anonymize_regions(hidden_ty)
                }
                _ if ty.has_escaping_bound_vars() => return Ok(ty),
                _ => match self.tcx.try_normalize_erasing_regions(
                    self.typing_env,
                    rustc_middle::ty::Unnormalized::new_wip(ty),
                ) {
                    Ok(normalized) if normalized != ty => normalized,
                    _ => return Ok(ty),
                },
            };
            // rustc rejects an opaque type whose hidden type contains it (E0720), but not one
            // that reaches itself through a projection
            if self.depth >= 64 {
                return Err(());
            }
            self.depth += 1;
            let revealed = revealed.try_fold_with(self);
            self.depth -= 1;
            revealed
        }
    }
    value.try_fold_with(&mut Reveal { tcx, typing_env, depth: 0 }).map_err(|()| {
        crate::util::err_span_bare(
            span,
            "Verus cannot expand the hidden type of this `impl Trait`: it does not terminate",
        )
    })
}

/// get_impl_paths_for_clauses, also for the bounds that a hidden type meets (`hidden_type`, see
/// hidden_type_impl_paths), where opaque types are revealed (reveal_opaque_types), auto-trait
/// bounds are skipped, the builtin Clone impls of closures, function items and function pointers
/// and the builtin Future impls of async fns' futures are accepted too, and a bound whose impl
/// cannot be selected is an error
fn impl_paths_for_clauses<'tcx>(
    tcx: TyCtxt<'tcx>,
    verus_items: &crate::verus_items::VerusItems,
    param_env_src: DefId,
    clauses: Vec<(Option<ClauseFrom<'tcx>>, Clause<'tcx>)>,
    mut remove_self_trait_bound: Option<(DefId, &mut Option<vir::ast::ImplPath>)>,
    span: Span,
    hidden_type: bool,
) -> Result<vir::ast::ImplPaths, VirErr> {
    let mut impl_paths = Vec::new();
    let typing_env = TypingEnv::non_body_analysis(tcx, param_env_src);

    // REVIEW: do we need this?
    // let normalized_substs = tcx.normalize_erasing_regions(param_env, node_substs);

    // We traverse all trait bounds that need to be instantiated, and the trait bounds
    // needed to satisfy those trait bounds, and so on. We traverse breadth-first.
    // Our goal is to just to collect all the impl paths, but a generic trait impl
    // might get reached multiple times for different instantiations. We need to process
    // each of these instantiations independently, since each one might lead to different
    // impl instantiatons. Thus, the worklist is over predicates (i.e., specific trait bounds)
    // not impls.

    let mut predicate_worklist: Vec<(Option<ClauseFrom<'tcx>>, Clause<'tcx>)> = clauses;

    let mut idx = 0;
    while idx < predicate_worklist.len() {
        if idx == 100000 {
            panic!("get_impl_paths nesting depth exceeds 100000");
        }

        let (inst_bound, inst_pred) = &predicate_worklist[idx];
        idx += 1;

        if let ClauseKind::Trait(_) = inst_pred.kind().skip_binder() {
            let inst_pred_kind = inst_pred.kind().skip_binder();
            let inst_pred_kind = clean_all_escaping_bound_vars(tcx, inst_pred_kind, param_env_src);
            let inst_pred_kind = if hidden_type {
                reveal_opaque_types(tcx, typing_env, inst_pred_kind, span)?
            } else {
                inst_pred_kind
            };

            let trait_refs = if let ClauseKind::Trait(tp) = &inst_pred_kind {
                tp.trait_ref
            } else {
                unreachable!()
            };

            if hidden_type && tcx.trait_is_auto(trait_refs.def_id) {
                // Auto traits have no items, so no code is reached through their impls (or
                // through the impls that those impls' own bounds need). Selecting an auto-trait
                // impl for a type that contains a coroutine (an async fn's future) would also
                // need the coroutine's MIR, which needs Verus's erasure information.
                continue;
            }

            let candidate_query_input = typing_env.as_query_input(trait_refs);
            let candidate = tcx.codegen_select_candidate(candidate_query_input);
            let candidate = candidate.or_else(|_| {
                let trait_refs = tcx.normalize_erasing_regions(
                    typing_env,
                    rustc_middle::ty::Unnormalized::new_wip(trait_refs),
                );
                let candidate_query_input = typing_env.as_query_input(trait_refs);
                tcx.codegen_select_candidate(candidate_query_input)
            });
            match candidate {
                Ok(rustc_middle::traits::ImplSource::UserDefined(u)) => {
                    err_for_builtin_tracked_ghost_deref(tcx, verus_items, u.impl_def_id, span)?;

                    let impl_path = def_id_to_vir_path(
                        tcx,
                        verus_items,
                        u.impl_def_id,
                        None::<&mut HashMap<_, _>>,
                    );
                    let impl_path = ImplPath::TraitImplPath(impl_path);
                    match (&mut remove_self_trait_bound, inst_bound) {
                        (Some((expected_id, self_trait_impl_path)), Some(b))
                            if *expected_id == b.source_id && b.is_self_trait_bound =>
                        {
                            assert!(self_trait_impl_path.is_none());
                            **self_trait_impl_path = Some(impl_path);
                        }
                        _ => {
                            impl_paths.push(impl_path);
                        }
                    }

                    let clauses = instantiate_pred_clauses(tcx, u.impl_def_id, u.args);
                    for p in clauses {
                        if !predicate_worklist.contains(&p) {
                            predicate_worklist.push(p);
                        }
                    }
                }
                Ok(rustc_middle::traits::ImplSource::Param(_)) => {}
                Ok(rustc_middle::traits::ImplSource::Builtin(BuiltinImplSource::Object(_), _)) => {
                    // builtin impl for dyn Trait : Trait
                }
                Ok(rustc_middle::traits::ImplSource::Builtin(_, _)) => {
                    match inst_pred_kind {
                        ClauseKind::Trait(TraitClause {
                            trait_ref:
                                rustc_middle::ty::TraitRef {
                                    def_id: trait_def_id,
                                    args: trait_args,
                                    ..
                                },
                            polarity: rustc_middle::ty::ClausePolarity::Positive,
                        }) => {
                            if Some(trait_def_id) == tcx.lang_items().fn_trait()
                                || Some(trait_def_id) == tcx.lang_items().fn_mut_trait()
                                || Some(trait_def_id) == tcx.lang_items().fn_once_trait()
                            {
                                // Handle the trait bound is `FnDef(f) : FnOnce(...)`
                                match trait_args.into_type_list(tcx)[0].kind() {
                                    TyKind::FnDef(fn_def_id, fn_node_substs) => {
                                        let fn_path = def_id_to_vir_path(
                                            tcx,
                                            verus_items,
                                            *fn_def_id,
                                            None::<&mut HashMap<_, _>>,
                                        );
                                        let fn_fun = Arc::new(vir::ast::FunX { path: fn_path });
                                        impl_paths.push(ImplPath::FnDefImplPath(fn_fun));

                                        let clauses = instantiate_pred_clauses(
                                            tcx,
                                            *fn_def_id,
                                            fn_def_args(*fn_node_substs, span)?,
                                        );
                                        for p in clauses {
                                            if !predicate_worklist.contains(&p) {
                                                predicate_worklist.push(p);
                                            }
                                        }
                                    }
                                    _ => {}
                                }
                            } else if Some(trait_def_id) == tcx.lang_items().sized_trait()
                                || Some(trait_def_id) == tcx.lang_items().unpin_trait()
                                || Some(trait_def_id) == tcx.lang_items().meta_sized_trait()
                                || Some(trait_def_id) == tcx.lang_items().copy_trait()
                                || Some(trait_def_id) == tcx.lang_items().tuple_trait()
                                || Some(trait_def_id) == tcx.lang_items().pointee_trait()
                                || Some(trait_def_id) == tcx.lang_items().sync_trait()
                                || Some(trait_def_id) == tcx.lang_items().unpin_trait()
                                || Some(trait_def_id) == tcx.lang_items().destruct_trait()
                                || matches!(
                                    verus_items::get_rust_item(tcx, trait_def_id),
                                    Some(RustItem::Send | RustItem::Thin | RustItem::Any)
                                )
                            {
                                // Sized, MetaSized, Tuple, Pointee, Thin are all ok to do nothing.
                                // There can't be user impls of these traits, they can only be built-in.
                            } else if hidden_type
                                && Some(trait_def_id) == tcx.lang_items().future_trait()
                                && matches!(
                                    trait_args.into_type_list(tcx)[0].kind(),
                                    TyKind::Coroutine(def_id, _)
                                        if matches!(
                                            tcx.coroutine_kind(*def_id),
                                            Some(rustc_hir::CoroutineKind::Desugared(
                                                rustc_hir::CoroutineDesugaring::Async,
                                                _
                                            ))
                                        )
                                )
                            {
                                // In a hidden type, an async fn's future: its builtin Future
                                // impl runs the async fn's body, which is the async fn's own
                                // in the call graph (as a closure's body, for the builtin Fn
                                // impls of closures above, is the enclosing function's)
                            } else if Some(trait_def_id) == tcx.lang_items().clone_trait() {
                                // tuple: Clone and closure: Clone are special cases
                                // because they require handling (unlike the do-nothings above) but
                                // they are not user defined like tuple: PartialEq or tuple: Hash.
                                // In a hidden type, a closure's builtin impl, which clones each
                                // value it captures, as the one for the tuple of their types
                                // does, and the impls of function items and function pointers,
                                // which copy them, are accepted too: there, the impls only give
                                // the call graph its edges.
                                let self_ty = match trait_args.into_type_list(tcx)[0].kind() {
                                    TyKind::Closure(_, args) if hidden_type => {
                                        args.as_closure().tupled_upvars_ty()
                                    }
                                    _ => trait_args.into_type_list(tcx)[0],
                                };
                                match self_ty.kind() {
                                    TyKind::FnDef(..) | TyKind::FnPtr(..) if hidden_type => {}
                                    TyKind::Tuple(ts) => {
                                        // Turn (t1, ..., tn): Clone
                                        // into t1: Clone, ..., tn: Clone
                                        for ty in ts.iter() {
                                            use crate::rustc_type_ir::Upcast;
                                            use rustc_middle::ty::Binder;
                                            let polarity =
                                                rustc_middle::ty::ClausePolarity::Positive;
                                            let clause =
                                                Binder::dummy(ClauseKind::Trait(TraitClause {
                                                    trait_ref: rustc_middle::ty::TraitRef::new(
                                                        tcx,
                                                        trait_def_id,
                                                        [GenericArg::from(ty)],
                                                    ),
                                                    polarity,
                                                }))
                                                .upcast(tcx);
                                            predicate_worklist.push((None, clause));
                                        }
                                    }
                                    _ => {
                                        return err_span(
                                            span,
                                            format!(
                                                "Verus does not recognize this trait bound: {:?}",
                                                trait_refs
                                            ),
                                        );
                                    }
                                }
                            } else {
                                // If we don't recognize the trait bound, we don't know whether
                                // we need to recurse further.
                                return err_span(
                                    span,
                                    format!(
                                        "Verus does not recognize this trait bound: {:?}",
                                        trait_refs
                                    ),
                                );
                            }
                        }
                        _ => {
                            return err_span(
                                span,
                                format!(
                                    "Verus does not recognize this trait bound: {:?}",
                                    trait_refs
                                ),
                            );
                        }
                    }
                }
                Err(_) if hidden_type => {
                    // The impls of a hidden type give the call graph its edges, which must not
                    // be lost
                    return err_span(
                        span,
                        format!(
                            "Verus cannot find the trait implementation by which the hidden type of this `impl Trait` meets the bound {:?}",
                            trait_refs
                        ),
                    );
                }
                Err(_) => {
                    // TODO this happens sometimes - why?
                }
            }
        }
    }
    Ok(Arc::new(impl_paths))
}

/// Err if the given impl is the builtin impl for (Tracked<T>/Ghost<T>) : Deref(Mut)
fn err_for_builtin_tracked_ghost_deref<'tcx>(
    tcx: TyCtxt<'tcx>,
    verus_items: &crate::verus_items::VerusItems,
    impl_def_id: DefId,
    span: Span,
) -> Result<(), VirErr> {
    let trait_polarity = tcx.impl_polarity(impl_def_id);
    if trait_polarity == rustc_middle::ty::ImplPolarity::Negative {
        return Ok(());
    }

    let trait_ref = tcx.impl_trait_ref(impl_def_id).skip_binder();
    let trait_name = if Some(trait_ref.def_id) == tcx.lang_items().deref_trait() {
        "Deref"
    } else if Some(trait_ref.def_id) == tcx.lang_items().deref_mut_trait() {
        "DerefMut"
    } else {
        return Ok(());
    };

    let ty = trait_ref.args[0].as_type().unwrap();
    let ty_name = match ty.kind() {
        TyKind::Adt(AdtDef(adt_def_data), _args) => {
            let did = adt_def_data.did;
            match verus_items.id_to_name.get(&did) {
                Some(VerusItem::BuiltinType(BuiltinTypeItem::Ghost)) => "Ghost",
                Some(VerusItem::BuiltinType(BuiltinTypeItem::Tracked)) => "Tracked",
                _ => {
                    return Ok(());
                }
            }
        }
        _ => {
            return Ok(());
        }
    };

    Err(crate::util::err_span_bare(span, format!("reliance on trait bound `{ty}: core::ops::{trait_name}`"))
        .help(format!("the trait bound `{ty_name}<_>: {trait_name}` is treated specially by Verus, and it is not meant to be used generically")))
}

pub(crate) fn is_tracked_or_ghost_ty<'tcx>(
    verus_items: &crate::verus_items::VerusItems,
    ty: rustc_middle::ty::Ty<'tcx>,
) -> Option<(rustc_middle::ty::Ty<'tcx>, bool)> {
    match ty.kind() {
        TyKind::Adt(AdtDef(adt_def_data), args) => {
            let did = adt_def_data.did;
            match verus_items.id_to_name.get(&did) {
                Some(VerusItem::BuiltinType(BuiltinTypeItem::Ghost)) => {
                    Some((args[0].as_type().unwrap(), false))
                }
                Some(VerusItem::BuiltinType(BuiltinTypeItem::Tracked)) => {
                    Some((args[0].as_type().unwrap(), true))
                }
                _ => None,
            }
        }
        _ => None,
    }
}

impl<'tcx> BodyCtxt<'tcx> {
    /// It's not, in general, safe to move an exec value into a proof context;
    /// since the move will be erased, rust will insert a drop in the compilation pass.
    ///
    /// Example:
    ///
    /// ```
    /// fn test() {
    ///     {
    ///         let x = ...;
    ///         proof {
    ///             save_in_invariant(x); // tracked move of x
    ///         }
    ///     } // Rust drops `x` here, may call drop constructor
    ///
    ///     // Do something contradictory with the saved `x` here
    /// }
    /// ```
    ///
    /// We can, however, allow this in special cases where we know the drop operation is trivial.
    /// The cases we allow are:
    ///  - References
    ///  - Tracked types
    ///  - All `Copy` types (as these can never have drop glue)
    ///  - Tuples thereof
    pub(crate) fn is_proof_to_exec_move_okay(
        &self,
        ty: rustc_middle::ty::Ty<'tcx>,
    ) -> vir::ast::MoveExecToProofOkay {
        if self.b_is_proof_to_exec_move_okay(ty) {
            vir::ast::MoveExecToProofOkay::Yes
        } else {
            vir::ast::MoveExecToProofOkay::No
        }
    }

    pub(crate) fn b_is_proof_to_exec_move_okay(&self, ty: rustc_middle::ty::Ty<'tcx>) -> bool {
        match ty.kind() {
            TyKind::Tuple(tys) => tys.iter().all(|t| self.b_is_proof_to_exec_move_okay(t)),
            TyKind::Ref(_, _, _) => true,
            _ => is_tracked_or_ghost_ty(&self.ctxt.verus_items, ty).is_some() || self.is_copy(ty),
        }
    }
}

pub(crate) fn mk_visibility<'tcx>(ctxt: &Context<'tcx>, def_id: DefId) -> vir::ast::Visibility {
    mk_visibility_from_vis(ctxt, ctxt.tcx.visibility(def_id))
}

pub(crate) fn mk_visibility_from_vis<'tcx>(
    ctxt: &Context<'tcx>,
    visibility: rustc_middle::ty::Visibility<rustc_span::def_id::ModId>,
) -> vir::ast::Visibility {
    let restricted_to = match visibility {
        Visibility::Public => None,
        Visibility::Restricted(id) => Some(ctxt.def_id_to_vir_path(id.to_def_id())),
    };
    vir::ast::Visibility { restricted_to }
}

pub(crate) fn get_range(typ: &Typ) -> IntRange {
    match &*undecorate_typ(typ) {
        TypX::Int(range) => *range,
        _ => panic!("get_range {:?}", typ),
    }
}

pub(crate) fn bitwidth_and_signedness_of_integer_type<'tcx>(
    verus_items: &crate::verus_items::VerusItems,
    ty: rustc_middle::ty::Ty<'tcx>,
) -> (Option<IntegerTypeBitwidth>, bool) {
    match mk_range(verus_items, &ty) {
        IntRange::U(w) => (Some(IntegerTypeBitwidth::Width(w)), false),
        IntRange::I(w) => (Some(IntegerTypeBitwidth::Width(w)), true),
        IntRange::USize => (Some(IntegerTypeBitwidth::ArchWordSize), false),
        IntRange::ISize => (Some(IntegerTypeBitwidth::ArchWordSize), true),
        IntRange::Nat => (None, false),
        IntRange::Int => (None, true),
        IntRange::Char => panic!("bitwidth_and_signedness_of_integer_type did not expect char"),
    }
}

pub(crate) fn mk_range<'tcx>(
    verus_items: &crate::verus_items::VerusItems,
    ty: &rustc_middle::ty::Ty<'tcx>,
) -> IntRange {
    match ty.kind() {
        TyKind::Adt(AdtDef(adt_def_data), _) => {
            let did = adt_def_data.did;
            let verus_item = verus_items.id_to_name.get(&did);
            match verus_item {
                Some(VerusItem::BuiltinType(BuiltinTypeItem::Int)) => IntRange::Int,
                Some(VerusItem::BuiltinType(BuiltinTypeItem::Nat)) => IntRange::Nat,
                _ => panic!("mk_range {:?}", ty),
            }
        }
        TyKind::Uint(rustc_middle::ty::UintTy::U8) => IntRange::U(8),
        TyKind::Uint(rustc_middle::ty::UintTy::U16) => IntRange::U(16),
        TyKind::Uint(rustc_middle::ty::UintTy::U32) => IntRange::U(32),
        TyKind::Uint(rustc_middle::ty::UintTy::U64) => IntRange::U(64),
        TyKind::Uint(rustc_middle::ty::UintTy::U128) => IntRange::U(128),
        TyKind::Uint(rustc_middle::ty::UintTy::Usize) => IntRange::USize,
        TyKind::Int(rustc_middle::ty::IntTy::I8) => IntRange::I(8),
        TyKind::Int(rustc_middle::ty::IntTy::I16) => IntRange::I(16),
        TyKind::Int(rustc_middle::ty::IntTy::I32) => IntRange::I(32),
        TyKind::Int(rustc_middle::ty::IntTy::I64) => IntRange::I(64),
        TyKind::Int(rustc_middle::ty::IntTy::I128) => IntRange::I(128),
        TyKind::Int(rustc_middle::ty::IntTy::Isize) => IntRange::ISize,
        _ => panic!("mk_range {:?}", ty),
    }
}

pub(crate) fn is_integer_ty<'tcx>(
    verus_items: &crate::verus_items::VerusItems,
    ty: &rustc_middle::ty::Ty<'tcx>,
) -> bool {
    match ty.kind() {
        TyKind::Adt(AdtDef(adt_def_data), _) => {
            let did = adt_def_data.did;
            let verus_item = verus_items.id_to_name.get(&did);
            match verus_item {
                Some(VerusItem::BuiltinType(BuiltinTypeItem::Int)) => true,
                Some(VerusItem::BuiltinType(BuiltinTypeItem::Nat)) => true,
                _ => false,
            }
        }
        TyKind::Uint(_) => true,
        TyKind::Int(_) => true,
        _ => false,
    }
}

pub(crate) fn mid_ty_simplify<'tcx>(
    tcx: TyCtxt<'tcx>,
    verus_items: &crate::verus_items::VerusItems,
    ty: &rustc_middle::ty::Ty<'tcx>,
) -> rustc_middle::ty::Ty<'tcx> {
    match ty.kind() {
        TyKind::Adt(AdtDef(adt_def_data), args) => {
            let did = adt_def_data.did;
            let is_ghost_or_tracked = matches!(
                verus_items.id_to_name.get(&did),
                Some(VerusItem::BuiltinType(BuiltinTypeItem::Ghost | BuiltinTypeItem::Tracked))
            );
            let rust_item = verus_items::get_rust_item(tcx, did);
            let is_box = rust_item == Some(verus_items::RustItem::Box);
            let is_smart_ptr =
                (matches!(rust_item, Some(verus_items::RustItem::Rc | verus_items::RustItem::Arc))
                    || is_ghost_or_tracked)
                    && args.len() == 1;
            if is_box || is_smart_ptr {
                if let Some(t) = args[0].as_type() {
                    mid_ty_simplify(tcx, verus_items, &t)
                } else {
                    panic!("unexpected type argument")
                }
            } else {
                ty.to_owned()
            }
        }
        _ => ty.to_owned(),
    }
}

// Return true if we support the type and therefore can use a trait impl that mentions it
// (This is meant to be a quick prefilter; if it incorrectly returns true, we may end up
// dropping the results of trait_impl_to_vir, which is ok.)
pub(crate) fn mid_ty_filter_for_external_impls<'tcx>(
    ctxt: &Context<'tcx>,
    ty: &rustc_middle::ty::Ty<'tcx>,
    external_info: &mut ExternalInfo,
) -> bool {
    match ty.kind() {
        TyKind::Bool => true,
        TyKind::Uint(_) | TyKind::Int(_) => true,
        TyKind::Char => true,
        TyKind::Float(_) => true,
        TyKind::Ref(_, _, _) => true,
        TyKind::Param(_) => true,
        TyKind::Tuple(_) => true,
        TyKind::Slice(_) => true,
        TyKind::RawPtr(_, _) => true,
        TyKind::Array(..) => true,
        TyKind::Closure(..) => true,
        TyKind::FnDef(..) => true,
        TyKind::Str => true,

        TyKind::Never => true,
        TyKind::Alias(_, t) => match t.kind {
            AliasTyKind::Opaque { .. } | AliasTyKind::Free { .. } => false,
            AliasTyKind::Projection { def_id } | AliasTyKind::Inherent { def_id } => {
                let trait_def = ctxt.tcx.generics_of(def_id).parent;
                let t_args: Vec<_> = t.args.iter().filter(|x| x.as_region().is_none()).collect();
                t_args.iter().find(|x| x.as_type().is_none()).is_none()
                    && trait_def.is_some()
                    && t_args.len() >= 1
            }
        },
        TyKind::Foreign(..) => false,
        TyKind::Dynamic(..) => false,
        TyKind::FnPtr(..) => false,
        TyKind::Coroutine(..) => false,
        TyKind::CoroutineWitness(..) => false,
        TyKind::Bound(..) => false,
        TyKind::Placeholder(..) => false,
        TyKind::Infer(..) => false,
        TyKind::Error(..) => false,

        TyKind::Adt(rustc_middle::ty::AdtDef(adt_def_data), _) => {
            let verus_item = ctxt.verus_items.id_to_name.get(&adt_def_data.did);
            let is_verus_type = matches!(verus_item, Some(VerusItem::BuiltinType(_)));
            let is_rust_type = match verus_items::get_rust_item(ctxt.tcx, adt_def_data.did) {
                Some(RustItem::Box | RustItem::Rc | RustItem::Arc) => true,
                _ => false,
            };
            let is_declared_to_verus = external_info.has_type_id(ctxt, adt_def_data.did).is_some();
            is_verus_type || is_rust_type || is_declared_to_verus
        }

        TyKind::CoroutineClosure(_, _) => false,
        TyKind::Pat(_, _) => false,
        TyKind::UnsafeBinder(_) => false,
    }
}

pub(crate) fn mid_arg_filter_for_external_impls<'tcx>(
    ctxt: &Context<'tcx>,
    type_walker: rustc_middle::ty::walk::TypeWalker<TyCtxt<'tcx>>,
    external_info: &mut ExternalInfo,
) -> bool {
    let mut all_types_supported = true;
    for arg in type_walker {
        if let Some(t) = arg.as_type() {
            let supported = mid_ty_filter_for_external_impls(ctxt, &t, external_info);
            all_types_supported = all_types_supported && supported;
        }
    }
    all_types_supported
}

// Return true if we support the generics and therefore can use a trait impl that mentions it
// (This is meant to be a quick prefilter; if it incorrectly returns true, we may end up
// dropping the results of trait_impl_to_vir, which is ok.)
pub(crate) fn mid_generics_filter_for_external_impls<'tcx>(
    ctxt: &Context<'tcx>,
    def_id: DefId,
    external_info: &mut ExternalInfo,
) -> bool {
    let tcx = ctxt.tcx;
    let generics = tcx.generics_of(def_id);
    for (i, param) in generics.own_params.iter().enumerate() {
        if i == 0 && param.name == kw::SelfUpper {
            continue;
        }
        match &param.kind {
            GenericParamDefKind::Lifetime { .. } => continue,
            GenericParamDefKind::Type { has_default: _, synthetic: _ } => {}
            GenericParamDefKind::Const { .. } => {}
        }
        if param.pure_wrt_drop {
            return false;
        }
    }
    let predicates = tcx.clauses_of(def_id);
    for (predicate, _span) in predicates.clauses.iter() {
        match predicate.kind().skip_binder() {
            ClauseKind::RegionOutlives(_) | ClauseKind::TypeOutlives(_) => {}
            ClauseKind::Trait(TraitClause {
                trait_ref,
                polarity: rustc_middle::ty::ClausePolarity::Positive,
            }) => {
                let trait_def_id = trait_ref.def_id;
                // Outside of const contexts, every type implements `Destruct`,
                // so we don't require it to be declared to Verus.
                // (Since Rust 1.100, e.g., `impl Iterator for Range<A>` requires `A: [const] Destruct`)
                if Some(trait_def_id) != tcx.lang_items().destruct_trait()
                    && !external_info.trait_id_set.contains(&trait_def_id)
                {
                    return false;
                }
                for arg in trait_ref.args.types() {
                    if !mid_arg_filter_for_external_impls(ctxt, arg.walk(), external_info) {
                        return false;
                    }
                }
            }
            ClauseKind::Projection(pred) => {
                let Some(_ty) = pred.term.as_type() else {
                    return false;
                };
                let trait_def_id = pred.projection_term.trait_def_id(tcx);
                if !external_info.trait_id_set.contains(&trait_def_id) {
                    return false;
                }
                for arg in pred.projection_term.args.types() {
                    if !mid_arg_filter_for_external_impls(ctxt, arg.walk(), external_info) {
                        return false;
                    }
                }
            }
            ClauseKind::ConstArgHasType(..) => {}
            _ => {
                return false;
            }
        }
    }
    true
}

/// The auto trait (of the standard library) that `def_id` is, if it is one
fn auto_trait_of<'tcx>(tcx: TyCtxt<'tcx>, def_id: DefId) -> Option<vir::ast::AutoTrait> {
    use vir::ast::AutoTrait;
    let is = |d: Option<DefId>| d == Some(def_id);
    if is(tcx.get_diagnostic_item(rustc_span::sym::Send)) {
        Some(AutoTrait::Send)
    } else if is(tcx.lang_items().sync_trait()) {
        Some(AutoTrait::Sync)
    } else if is(tcx.lang_items().unpin_trait()) {
        Some(AutoTrait::Unpin)
    } else if is(tcx.get_diagnostic_item(rustc_span::sym::unwind_safe_trait)) {
        Some(AutoTrait::UnwindSafe)
    } else if is(tcx.get_diagnostic_item(rustc_span::sym::ref_unwind_safe_trait)) {
        Some(AutoTrait::RefUnwindSafe)
    } else {
        None
    }
}

// returns VIR Typ and whether Ghost/Tracked was erased from around the outside of the VIR Typ
pub(crate) fn mid_ty_to_vir_ghost<'tcx>(
    tcx: TyCtxt<'tcx>,
    verus_items: &crate::verus_items::VerusItems,
    path_def_id_map: Option<impl DerefMut<Target = HashMap<Path, DefId>>>,
    param_env_src: DefId,
    span: Span,
    ty: &rustc_middle::ty::Ty<'tcx>,
    assume_specification_opaque_type_map: Option<&HashMap<Path, Path>>,
) -> Result<(Typ, bool), VirErr> {
    use rustc_middle::ty::GenericArgs;
    use vir::ast::TypDecoration;
    let t_rec = |t: &rustc_middle::ty::Ty<'tcx>| {
        mid_ty_to_vir_ghost(
            tcx,
            verus_items,
            None::<&mut HashMap<_, _>>,
            param_env_src,
            span,
            t,
            assume_specification_opaque_type_map,
        )
    };
    let t_rec_flags = |t: &rustc_middle::ty::Ty<'tcx>| {
        mid_ty_to_vir_ghost(
            tcx,
            verus_items,
            None::<&mut HashMap<_, _>>,
            param_env_src,
            span,
            t,
            assume_specification_opaque_type_map,
        )
    };
    let mk_typ_args = |args: &GenericArgs<'tcx>| -> Result<Vec<(Typ, bool)>, VirErr> {
        let mut typ_args: Vec<(Typ, bool)> = Vec::new();
        for arg in args.iter() {
            match arg.kind() {
                rustc_middle::ty::GenericArgKind::Type(t) => {
                    typ_args.push(t_rec(&t)?);
                }
                rustc_middle::ty::GenericArgKind::Lifetime(_) => {}
                rustc_middle::ty::GenericArgKind::Const(cnst) => {
                    typ_args.push((mid_ty_const_to_vir(tcx, Some(span), &cnst)?, false));
                }
            }
        }
        Ok(typ_args)
    };
    let t = match ty.kind() {
        TyKind::Bool => (Arc::new(TypX::Bool), false),
        TyKind::Uint(_) | TyKind::Int(_) => (Arc::new(TypX::Int(mk_range(verus_items, ty))), false),
        TyKind::Char => (Arc::new(TypX::Int(IntRange::Char)), false),
        TyKind::Float(f) => match f {
            rustc_middle::ty::FloatTy::F16 => (Arc::new(TypX::Float(16)), false),
            rustc_middle::ty::FloatTy::F32 => (Arc::new(TypX::Float(32)), false),
            rustc_middle::ty::FloatTy::F64 => (Arc::new(TypX::Float(64)), false),
            rustc_middle::ty::FloatTy::F128 => (Arc::new(TypX::Float(128)), false),
        },
        TyKind::Ref(_, tys, rustc_ast::Mutability::Not) => {
            let (t0, ghost) = t_rec(tys)?;
            (Arc::new(TypX::Decorate(TypDecoration::Ref, None, t0.clone())), ghost)
        }
        TyKind::Ref(_, tys, rustc_ast::Mutability::Mut) => {
            let (t0, ghost) = t_rec(tys)?;
            (Arc::new(TypX::MutRef(t0.clone())), ghost)
        }
        TyKind::Param(param) if param.name == kw::SelfUpper => {
            (Arc::new(TypX::TypParam(vir::def::trait_self_type_param())), false)
        }
        TyKind::Param(param) => {
            (Arc::new(TypX::TypParam(Arc::new(param_ty_to_vir_name(param)))), false)
        }
        TyKind::Never => {
            // All types are inhabited in SMT; we pick an arbitrary inhabited type for Never
            let tuple0 = vir::ast_util::unit_typ();
            (Arc::new(TypX::Decorate(TypDecoration::Never, None, tuple0)), false)
        }
        TyKind::Tuple(_) => {
            let mut typs: Vec<Typ> = Vec::new();
            for t in ty.tuple_fields().iter() {
                typs.push(t_rec(&t)?.0);
            }
            (vir::ast_util::mk_tuple_typ(&Arc::new(typs)), false)
        }
        TyKind::Slice(ty) => {
            let typ = t_rec(ty)?.0;
            let typs = Arc::new(vec![typ]);
            (Arc::new(TypX::Primitive(Primitive::Slice, typs)), false)
        }
        TyKind::Str => (Arc::new(TypX::Primitive(Primitive::StrSlice, Arc::new(vec![]))), false),
        TyKind::RawPtr(ty, mutbl) => {
            let typ = t_rec(ty)?.0;
            let typs = Arc::new(vec![typ]);

            let typ = Arc::new(TypX::Primitive(Primitive::Ptr, typs));
            let dec_typ = match mutbl {
                Mutability::Not => Arc::new(TypX::Decorate(TypDecoration::ConstPtr, None, typ)),
                Mutability::Mut => typ,
            };
            (dec_typ, false)
        }
        TyKind::Array(ty, const_len) => {
            let typ = mid_ty_to_vir_ghost(
                tcx,
                verus_items,
                None::<&mut HashMap<_, _>>,
                param_env_src,
                span,
                ty,
                assume_specification_opaque_type_map,
            )?
            .0;
            let len = mid_ty_const_to_vir(tcx, Some(span), const_len)?;
            let typs = Arc::new(vec![typ, len]);
            (Arc::new(TypX::Primitive(Primitive::Array, typs)), false)
        }
        TyKind::Adt(AdtDef(adt_def_data), args) => {
            let did = adt_def_data.did;
            let verus_item = verus_items.id_to_name.get(&did);
            if let Some(VerusItem::BuiltinType(BuiltinTypeItem::Int)) = verus_item {
                (Arc::new(TypX::Int(IntRange::Int)), false)
            } else if let Some(VerusItem::BuiltinType(BuiltinTypeItem::Nat)) = verus_item {
                (Arc::new(TypX::Int(IntRange::Nat)), false)
            } else if let Some(VerusItem::BuiltinType(BuiltinTypeItem::Real)) = verus_item {
                (Arc::new(TypX::Real), false)
            } else {
                let rust_item = verus_items::get_rust_item(tcx, did);

                let typ_args = mk_typ_args(&args)?;
                if Some(did) == tcx.lang_items().owned_box() && typ_args.len() == 2 {
                    let (t0, ghost) = &typ_args[0];
                    let alloc_dec = Some(TypDecorationArg { allocator_typ: typ_args[1].0.clone() });
                    return Ok((
                        Arc::new(TypX::Decorate(TypDecoration::Box, alloc_dec, t0.clone())),
                        *ghost,
                    ));
                }
                if typ_args.len() >= 1 {
                    let (t0, ghost) = &typ_args[0];
                    let decorate = |d: TypDecoration, darg, ghost: bool| {
                        Ok((Arc::new(TypX::Decorate(d, darg, t0.clone())), ghost))
                    };
                    let verus_item = verus_items.id_to_name.get(&did);
                    match (verus_item, rust_item) {
                        (Some(VerusItem::BuiltinType(BuiltinTypeItem::Ghost)), _) => {
                            assert!(typ_args.len() == 1);
                            return decorate(TypDecoration::Ghost, None, true);
                        }
                        (Some(VerusItem::BuiltinType(BuiltinTypeItem::Tracked)), _) => {
                            assert!(typ_args.len() == 1);
                            return decorate(TypDecoration::Tracked, None, true);
                        }
                        (_, Some(RustItem::Rc)) => {
                            assert!(typ_args.len() == 2);
                            let alloc_dec =
                                Some(TypDecorationArg { allocator_typ: typ_args[1].0.clone() });
                            return decorate(TypDecoration::Rc, alloc_dec, *ghost);
                        }
                        (_, Some(RustItem::Arc)) => {
                            assert!(typ_args.len() == 2);
                            let alloc_dec =
                                Some(TypDecorationArg { allocator_typ: typ_args[1].0.clone() });
                            return decorate(TypDecoration::Arc, alloc_dec, *ghost);
                        }
                        _ => {}
                    }
                }
                if let Some(VerusItem::BuiltinType(BuiltinTypeItem::FnSpec)) =
                    verus_items.id_to_name.get(&did)
                {
                    assert!(typ_args.len() == 2);
                    let typ_arg_tuple = typ_args[0].0.clone();
                    let ret_typ = typ_args[1].0.clone();
                    let param_typs = match &*typ_arg_tuple {
                        TypX::Datatype(Dt::Tuple(_), typs, _) => typs.clone(),
                        _ => {
                            internal_err!(
                                span,
                                "expected first type argument of `spec_fn` to be a tuple"
                            );
                        }
                    };
                    return Ok((Arc::new(TypX::SpecFn(param_typs, ret_typ)), false));
                }
                let typ_args = typ_args.into_iter().map(|(t, _)| t).collect();
                let impl_paths =
                    get_impl_paths(tcx, verus_items, param_env_src, did, args, None, span)?;
                let datatypex = def_id_to_datatype(
                    tcx,
                    verus_items,
                    path_def_id_map,
                    did,
                    Arc::new(typ_args),
                    impl_paths,
                );
                (Arc::new(datatypex), false)
            }
        }
        TyKind::Closure(def, substs) => {
            let sig = substs.as_closure().sig();
            let mut args: Vec<Typ> = Vec::new();
            for t in sig.inputs().skip_binder().iter() {
                args.push(t_rec(t)?.0);
            }
            assert!(args.len() == 1);
            let args = match &*args[0] {
                TypX::Datatype(Dt::Tuple(_), typs, _) => typs.clone(),
                _ => panic!("expected tuple type"),
            };

            let ret = t_rec(&sig.output().skip_binder())?.0;
            let id = def.as_local().unwrap().local_def_index.index();

            let kind = substs.as_closure().kind();
            let kind = match kind {
                rustc_middle::ty::ClosureKind::Fn => vir::ast::ClosureKind::Fn,
                rustc_middle::ty::ClosureKind::FnOnce => vir::ast::ClosureKind::FnOnce,
                rustc_middle::ty::ClosureKind::FnMut => vir::ast::ClosureKind::FnMut,
            };

            (Arc::new(TypX::AnonymousClosure(args, ret, kind, id)), false)
        }
        TyKind::Alias(_, al_ty) => {
            match al_ty.kind {
                rustc_middle::ty::AliasTyKind::Projection { def_id }
                | rustc_middle::ty::AliasTyKind::Inherent { def_id } => {
                    // First, try to normalize to a non-projection type.
                    // This can enable concrete operations on the type (e.g.
                    // arithmetic if the normalized type is int) that
                    // wouldn't be allowed if the type were left in an unnormalized form.
                    use crate::rustc_trait_selection::traits::NormalizeExt;
                    let param_env = tcx.param_env(param_env_src);
                    let infcx = tcx.infer_ctxt().ignoring_regions().build(
                        rustc_type_ir::TypingMode::Typeck {
                            defining_opaque_types_and_generators: Default::default(),
                        },
                    );
                    let cause = rustc_infer::traits::ObligationCause::dummy();
                    let at = infcx.at(&cause, param_env);
                    let ty = &clean_all_escaping_bound_vars(tcx, *ty, param_env_src);
                    let norm = at.normalize(rustc_middle::ty::Unnormalized::new_wip(*ty));
                    // Normalization can succeed and still leave an inference
                    // variable: an associated type fixed only by a
                    // where-clause bound normalizes to a bare `?0`. Resolve
                    // what we can; if anything is still unresolved, fall
                    // through to the projection representation below.
                    let norm_value = infcx.deeply_resolve_ignoring_regions(norm.value);
                    let has_infer = norm_value.walk().into_iter().any(|arg| {
                        if let Some(t) = arg.as_type() {
                            matches!(t.kind(), TyKind::Infer(..))
                        } else {
                            false
                        }
                    });
                    if norm_value != *ty && !has_infer {
                        return t_rec(&norm_value);
                    }
                    // If normalization isn't possible, return a projection type:
                    let assoc_item = tcx.associated_item(def_id);
                    let name = assoc_item_name(&assoc_item, span)?;
                    // Note: this looks like it would work, but trait_item_def_id is sometimes None:
                    //   use crate::rustc_middle::ty::DefIdTree;
                    //   let trait_def = tcx.parent(assoc_item.trait_item_def_id.expect("..."));
                    let trait_def = tcx.generics_of(def_id).parent;
                    let t_args: Vec<_> =
                        al_ty.args.iter().filter(|x| x.as_region().is_none()).collect();
                    match trait_def {
                        Some(trait_def) if t_args.len() >= 1 => {
                            let trait_path = def_id_to_vir_path(
                                tcx,
                                verus_items,
                                trait_def,
                                None::<&mut HashMap<_, _>>,
                            );
                            // In rustc, see create_substs_for_ast_path and create_substs_for_generic_args
                            let mut trait_typ_args = Vec::new();

                            for arg in t_args.iter() {
                                match arg.kind() {
                                    rustc_middle::ty::GenericArgKind::Type(t) => {
                                        trait_typ_args.push(t_rec_flags(&t)?.0);
                                    }
                                    rustc_middle::ty::GenericArgKind::Lifetime(_) => {
                                        panic!("already filtered out lifetimes");
                                    }
                                    rustc_middle::ty::GenericArgKind::Const(cnst) => {
                                        trait_typ_args.push(mid_ty_const_to_vir(
                                            tcx,
                                            Some(span),
                                            &cnst,
                                        )?);
                                    }
                                }
                            }

                            if Some(trait_def) == tcx.lang_items().pointee_trait()
                                && name.as_str() == "Metadata"
                            {
                                assert!(trait_typ_args.len() == 1);
                                let proj = TypX::PointeeMetadata(trait_typ_args[0].clone());
                                return Ok((Arc::new(proj), false));
                            } else {
                                let trait_typ_args = Arc::new(trait_typ_args);
                                let proj = TypX::Projection { trait_typ_args, trait_path, name };
                                return Ok((Arc::new(proj), false));
                            }
                        }
                        _ => {
                            unsupported_err!(span, "projection type")
                        }
                    }
                }
                rustc_middle::ty::AliasTyKind::Opaque { def_id } => {
                    let mut args = Vec::new();
                    for arg in al_ty.args {
                        match arg.kind() {
                            rustc_type_ir::GenericArgKind::Lifetime(_) => {}
                            rustc_type_ir::GenericArgKind::Type(ty) => {
                                args.push(mid_ty_to_vir(
                                    tcx,
                                    verus_items,
                                    None::<&mut HashMap<_, _>>,
                                    param_env_src,
                                    span,
                                    &ty,
                                    assume_specification_opaque_type_map,
                                )?);
                            }
                            rustc_type_ir::GenericArgKind::Const(cnst) => {
                                args.push(crate::rust_to_vir_base::mid_ty_const_to_vir(
                                    tcx,
                                    Some(span),
                                    &cnst,
                                )?);
                            }
                        }
                    }
                    let def_path = if let Some(assume_specification_opaque_type_map) =
                        assume_specification_opaque_type_map
                    {
                        let def_path = def_id_to_vir_path(
                            tcx,
                            verus_items,
                            def_id,
                            None::<&mut HashMap<_, _>>,
                        );
                        if assume_specification_opaque_type_map.contains_key(&def_path) {
                            assume_specification_opaque_type_map[&def_path].clone()
                        } else {
                            def_path
                        }
                    } else {
                        def_id_to_vir_path(tcx, verus_items, def_id, None::<&mut HashMap<_, _>>)
                    };
                    (Arc::new(TypX::Opaque { def_path: def_path, args: Arc::new(args) }), false)
                }
                rustc_middle::ty::AliasTyKind::Free { def_id: _ } => {
                    unsupported_err!(span, "lazy type aliases")
                }
            }
        }
        TyKind::FnDef(def_id, args) => {
            let args = fn_def_args(*args, span)?;
            let resolved = if tcx.trait_of_assoc(*def_id).is_none() {
                None
            } else {
                let typing_env = TypingEnv::post_analysis(tcx, param_env_src);
                let resolution_result = crate::resolve_traits::resolve_trait_item(
                    span, tcx, typing_env, *def_id, args,
                )?;
                match resolution_result {
                    ResolutionResult::Unresolved => None,
                    ResolutionResult::Resolved {
                        resolved_item: ResolvedItem::FromImpl(did, _args),
                        ..
                    } => {
                        let path =
                            def_id_to_vir_path(tcx, verus_items, did, None::<&mut HashMap<_, _>>);
                        let fun = Arc::new(vir::ast::FunX { path });
                        Some(fun)
                    }
                    ResolutionResult::Resolved {
                        resolved_item: ResolvedItem::FromTrait(..),
                        ..
                    } => None,
                    ResolutionResult::Builtin(b) => {
                        unsupported_err!(span, format!("this built-in instance: {:?}", b));
                    }
                }
            };

            let typ_args = mk_typ_args(&args)?;
            let typ_args = typ_args.into_iter().map(|(t, _)| t).collect();
            let path = def_id_to_vir_path(tcx, verus_items, *def_id, None::<&mut HashMap<_, _>>);
            let fun = Arc::new(vir::ast::FunX { path });

            let typx = TypX::FnDef(fun, Arc::new(typ_args), resolved);
            (Arc::new(typx), false)
        }
        TyKind::Dynamic(preds, _) => {
            use rustc_middle::ty::ExistentialPredicate;
            // Auto-trait bounds are part of the type: `dyn Trait + Send` is `dyn Trait` with
            // the decoration `AutoTrait(Send)` (see `TypDecoration::AutoTrait`), so the two
            // have different type ids, as they are different types in Rust. Verus does not
            // otherwise reason about auto traits (as for the auto-trait bounds of generics,
            // which `check_generic_bound` drops).
            let mut auto_traits: Vec<vir::ast::AutoTrait> = Vec::new();
            let mut non_auto = Vec::new();
            for pred in preds.iter() {
                match pred.skip_binder() {
                    ExistentialPredicate::AutoTrait(def_id) => match auto_trait_of(tcx, def_id) {
                        Some(a) => auto_traits.push(a),
                        None => unsupported_err!(span, "dyn with this auto trait"),
                    },
                    _ => non_auto.push(pred),
                }
            }
            if non_auto.is_empty() {
                unsupported_err!(span, "dyn without a principal trait");
            }
            if non_auto.len() != 1 {
                unsupported_err!(span, "dyn with more than one trait");
            }
            let dyn_typ = match non_auto[0].skip_binder() {
                ExistentialPredicate::Trait(trait_ref) => {
                    let trait_did = trait_ref.def_id;
                    let args = trait_ref.args;
                    let trait_path =
                        def_id_to_vir_path(tcx, verus_items, trait_did, None::<&mut HashMap<_, _>>);
                    let self_arg = GenericArg::from(*ty);
                    let mut ty_args_with_self = vec![self_arg];
                    ty_args_with_self.extend(args.into_iter());
                    let args_with_self = tcx.mk_args(&ty_args_with_self);
                    let typ_args = mk_typ_args(&args)?;
                    let typ_args = typ_args.into_iter().map(|(t, _)| t).collect();
                    let impl_paths = get_impl_paths(
                        tcx,
                        verus_items,
                        param_env_src,
                        trait_did,
                        args_with_self,
                        None,
                        span,
                    )?;
                    Arc::new(TypX::Dyn(trait_path, Arc::new(typ_args), impl_paths))
                }
                ExistentialPredicate::Projection(_) => {
                    unsupported_err!(span, "dyn with projections");
                }
                ExistentialPredicate::AutoTrait(_) => unreachable!(),
            };
            // in the order of `AutoTrait`, so that the order in the source does not matter
            auto_traits.sort();
            auto_traits.dedup();
            let mut typ = dyn_typ;
            for a in auto_traits {
                typ = Arc::new(TypX::Decorate(TypDecoration::AutoTrait(a), None, typ));
            }
            (typ, false)
        }
        TyKind::Foreign(..) => unsupported_err!(span, "foreign types"),
        TyKind::FnPtr(..) => unsupported_err!(span, "function pointer types"),
        TyKind::Coroutine(..) => unsupported_err!(span, "coroutine types"),
        TyKind::CoroutineWitness(..) => unsupported_err!(span, "coroutine witness types"),
        TyKind::Bound(..) => {
            unsupported_err!(span, "bound type variables from higher-ranked (`for<...>`) binders")
        }
        TyKind::Placeholder(..) => unsupported_err!(span, "placeholder types"),
        TyKind::Infer(..) => unsupported_err!(span, "uninferred types"),
        TyKind::Error(..) => {
            return err_span(span, "type-checking error");
        }
        TyKind::CoroutineClosure(_, _) => unsupported_err!(span, "coroutine closure types"),
        TyKind::Pat(_, _) => unsupported_err!(span, "pattern types"),
        TyKind::UnsafeBinder(_) => unsupported_err!(span, "unsafe binder types"),
    };
    Ok(t)
}

pub(crate) fn mid_ty_to_vir<'tcx>(
    tcx: TyCtxt<'tcx>,
    verus_items: &crate::verus_items::VerusItems,
    path_def_id_map: Option<impl DerefMut<Target = HashMap<Path, DefId>>>,
    param_env_src: DefId,
    span: Span,
    ty: &rustc_middle::ty::Ty<'tcx>,
    assume_specification_opaque_type_map: Option<&HashMap<Path, Path>>,
) -> Result<Typ, VirErr> {
    Ok(mid_ty_to_vir_ghost(
        tcx,
        verus_items,
        path_def_id_map,
        param_env_src,
        span,
        ty,
        assume_specification_opaque_type_map,
    )?
    .0)
}

/// The `DefId` of the item an alias constant refers to
/// (replacement for `AliasConstKind::opt_def_id`, which was removed in rustc 1.100).
pub(crate) fn alias_const_def_id<'tcx>(kind: rustc_middle::ty::AliasConstKind<'tcx>) -> DefId {
    use rustc_middle::ty::AliasConstKind;
    match kind {
        AliasConstKind::Projection { def_id }
        | AliasConstKind::InherentSelf { def_id }
        | AliasConstKind::InherentImpl { def_id }
        | AliasConstKind::Free { def_id }
        | AliasConstKind::Anon { def_id } => def_id,
    }
}

pub(crate) fn mid_ty_const_to_vir<'tcx>(
    tcx: TyCtxt<'tcx>,
    span: Option<Span>,
    cnst: &rustc_middle::ty::Const<'tcx>,
) -> Result<Typ, VirErr> {
    let normalized;
    let cnst = match cnst.kind() {
        ConstKind::Alias(IsRigid::No, alias) => {
            let def_id = alias_const_def_id(alias.kind);
            let typing_env = TypingEnv::post_analysis(tcx, def_id);
            normalized = tcx.normalize_erasing_regions(
                typing_env,
                rustc_middle::ty::Unnormalized::new_wip(*cnst),
            );
            &normalized
        }
        _ => cnst,
    };

    match cnst.kind() {
        ConstKind::Param(param) => Ok(Arc::new(TypX::TypParam(Arc::new(param.name.to_string())))),
        ConstKind::Value(Value { ty, valtree }) => {
            let ValTreeKind::Leaf(i) = *valtree else {
                unsupported_err!(
                    span.expect("span"),
                    format!("this const generic argument ({:?})", cnst)
                );
            };
            match ty.kind() {
                TyKind::Uint(_) => {
                    let c = num_bigint::BigInt::from(i.to_uint(i.size()));
                    Ok(Arc::new(TypX::ConstInt(c)))
                }
                TyKind::Int(_) => {
                    let c = num_bigint::BigInt::from(i.to_int(i.size()));
                    Ok(Arc::new(TypX::ConstInt(c)))
                }
                TyKind::Bool => Ok(Arc::new(TypX::ConstBool(i.to_bits(i.size()) != 0))),
                _ => {
                    unsupported_err!(
                        span.expect("span"),
                        format!("this const generic argument ({:?})", cnst)
                    )
                }
            }
        }
        _ => {
            unsupported_err!(
                span.expect("span"),
                format!("this const generic argument ({:?})", cnst)
            )
        }
    }
}

pub(crate) fn is_type_std_rc_or_arc_or_ref<'tcx>(
    tcx: TyCtxt<'tcx>,
    ty: rustc_middle::ty::Ty<'tcx>,
) -> bool {
    match ty.kind() {
        TyKind::Adt(AdtDef(adt_def_data), _args) => {
            let did = adt_def_data.did;
            if let Some(RustItem::Rc | RustItem::Arc) = verus_items::get_rust_item(tcx, did) {
                return true;
            }
        }
        TyKind::Ref(_, _, Mutability::Not) => {
            return true;
        }
        _ => {}
    }
    false
}

// TODO remove if unused
pub(crate) fn _ty_resolved_path_to_debug_path(_tcx: TyCtxt<'_>, ty: &Ty) -> String {
    let Ty { hir_id: _, kind, span: _ } = ty;
    match kind {
        rustc_hir::TyKind::Path(QPath::Resolved(None, path)) => path
            .segments
            .iter()
            .map(|x| x.ident.name.to_ident_string())
            .collect::<Vec<_>>()
            .join("::"),
        _ => panic!("{:?} does not have a resolved path", ty),
    }
}

pub(crate) fn typ_of_expr_adjusted<'tcx>(
    bctx: &BodyCtxt<'tcx>,
    span: Span,
    id: &HirId,
) -> Result<Typ, VirErr> {
    let rustc_hir::Node::Expr(e) = bctx.ctxt.tcx.hir_node(*id) else {
        panic!("typ_of_expr_adjusted expected Expr");
    };
    mid_ty_to_vir(
        bctx.ctxt.tcx,
        &bctx.ctxt.verus_items,
        None::<&mut HashMap<_, _>>,
        bctx.fun_id,
        span,
        &bctx.types.expr_ty_adjusted(e),
        bctx.external_opaque_type_map.as_ref(),
    )
}

pub(crate) fn typ_of_node_unadjusted<'tcx>(
    bctx: &BodyCtxt<'tcx>,
    span: Span,
    id: &HirId,
) -> Result<Typ, VirErr> {
    mid_ty_to_vir(
        bctx.ctxt.tcx,
        &bctx.ctxt.verus_items,
        None::<&mut HashMap<_, _>>,
        bctx.fun_id,
        span,
        &bctx.types.node_type(*id),
        bctx.external_opaque_type_map.as_ref(),
    )
}

pub(crate) fn implements_structural<'tcx>(
    bctx: &BodyCtxt<'tcx>,
    ty: rustc_middle::ty::Ty<'tcx>,
) -> bool {
    let ctxt = &bctx.ctxt;
    let structural_def_id = ctxt
        .verus_items
        .name_to_id
        .get(&VerusItem::Marker(crate::verus_items::MarkerItem::Structural))
        .expect("structural trait is not defined");

    let infcx = ctxt.tcx.infer_ctxt().build(TypingMode::PostAnalysis);
    let ty = ctxt.tcx.erase_and_anonymize_regions(ty);
    if ty.has_escaping_bound_vars() {
        return false;
    }
    let ty_impls_structural = infcx
        .type_implements_trait(
            *structural_def_id,
            vec![ty].into_iter(),
            ctxt.tcx.param_env(bctx.fun_id),
        )
        .must_apply_modulo_regions();
    ty_impls_structural
}

/// Do equality operations on these operands translate into the SMT solver's == operation?
pub(crate) fn is_smt_equality<'tcx>(
    bctx: &BodyCtxt<'tcx>,
    span: Span,
    id1: &HirId,
    id2: &HirId,
) -> Result<bool, VirErr> {
    let rustc_hir::Node::Expr(expr1) = bctx.ctxt.tcx.hir_node(*id1) else {
        panic!("is_smt_equality expected Expr");
    };
    let rustc_hir::Node::Expr(expr2) = bctx.ctxt.tcx.hir_node(*id2) else {
        panic!("is_smt_equality expected Expr");
    };
    let ty1 = bctx.types.expr_ty_adjusted(expr1);
    let ty2 = bctx.types.expr_ty_adjusted(expr2);
    ty_pair_has_smt_equality(bctx, span, ty1, ty2)
}

pub(crate) fn ty_has_smt_equality<'tcx>(
    bctx: &BodyCtxt<'tcx>,
    span: Span,
    ty: rustc_middle::ty::Ty<'tcx>,
) -> Result<bool, VirErr> {
    ty_pair_has_smt_equality(bctx, span, ty, ty)
}

pub(crate) fn ty_pair_has_smt_equality<'tcx>(
    bctx: &BodyCtxt<'tcx>,
    span: Span,
    ty1: rustc_middle::ty::Ty<'tcx>,
    ty2: rustc_middle::ty::Ty<'tcx>,
) -> Result<bool, VirErr> {
    let t1 = bctx.mid_ty_to_vir(span, &ty1)?;
    let t2 = bctx.mid_ty_to_vir(span, &ty2)?;
    match (&*undecorate_typ(&t1), &*undecorate_typ(&t2)) {
        (TypX::Bool, TypX::Bool) => Ok(true),
        (TypX::Int(_), TypX::Int(_)) => Ok(true),
        (TypX::Datatype(..), TypX::Datatype(..)) if types_equal(&t1, &t2) => {
            Ok(implements_structural(&bctx, ty1))
        }
        (TypX::TypParam(_), TypX::TypParam(_)) if types_equal(&t1, &t2) => {
            Ok(implements_structural(&bctx, ty2))
        }
        _ => Ok(false),
    }
}

// Do arithmetic operations on these operands translate into the SMT solver's <=, +, =>, etc.?
// (possibly with clipping/wrapping for finite-size integers?)
pub(crate) fn is_smt_arith<'tcx>(
    bctx: &BodyCtxt<'tcx>,
    span1: Span,
    span2: Span,
    id1: &HirId,
    id2: &HirId,
) -> Result<bool, VirErr> {
    let (t1, t2) =
        (typ_of_expr_adjusted(bctx, span1, id1)?, typ_of_expr_adjusted(bctx, span2, id2)?);
    match (&*undecorate_typ(&t1), &*undecorate_typ(&t2)) {
        (TypX::Bool, TypX::Bool) => Ok(true),
        (TypX::Int(_), TypX::Int(_)) => Ok(true),
        (TypX::Real, TypX::Real) => Ok(true),
        _ => Ok(false),
    }
}

pub(crate) fn is_float_arith<'tcx>(
    bctx: &BodyCtxt<'tcx>,
    span1: Span,
    span2: Span,
    id1: &HirId,
    id2: &HirId,
) -> Result<bool, VirErr> {
    let (t1, t2) =
        (typ_of_expr_adjusted(bctx, span1, id1)?, typ_of_expr_adjusted(bctx, span2, id2)?);
    match (&*undecorate_typ(&t1), &*undecorate_typ(&t2)) {
        (TypX::Float(_), TypX::Float(_)) => Ok(true),
        _ => Ok(false),
    }
}

fn get_proof_fn_one_mode<'tcx>(
    ctxt: &Context<'tcx>,
    span: Span,
    ty: &rustc_middle::ty::Ty<'tcx>,
) -> Result<Mode, VirErr> {
    match &ty.kind() {
        TyKind::Tuple(_) if ty.tuple_fields().len() == 0 => {
            return Ok(Mode::Spec);
        }
        TyKind::Adt(AdtDef(adt_def_data), _args) => {
            let verus_item = ctxt.verus_items.id_to_name.get(&adt_def_data.did);
            match verus_item {
                Some(VerusItem::External(crate::verus_items::ExternalItem::Trk)) => {
                    return Ok(Mode::Proof);
                }
                _ => {}
            }
        }
        _ => {}
    }
    err_span(span, "could not read mode annotations from `proof_fn` type")
}

pub(crate) fn try_get_proof_fn_modes<'tcx>(
    ctxt: &Context<'tcx>,
    span: Span,
    fun_ty: &rustc_middle::ty::Ty<'tcx>,
) -> Result<Option<(Vec<Mode>, Mode)>, VirErr> {
    match &fun_ty.kind() {
        TyKind::Ref(_, t, _) => try_get_proof_fn_modes(ctxt, span, t),
        TyKind::Adt(AdtDef(adt_def_data), args) => {
            let verus_item = ctxt.verus_items.id_to_name.get(&adt_def_data.did);
            if verus_item == Some(&VerusItem::External(crate::verus_items::ExternalItem::FnProof)) {
                assert!(args.len() == 6);
                let arg_mode_tuple = &args[2];
                let ret_mode_typ = &args[3];
                let ret_mode = if let Some(ty) = ret_mode_typ.as_type() {
                    get_proof_fn_one_mode(ctxt, span, &ty)?
                } else {
                    return err_span(span, "unexpected FnProof argument");
                };
                let arg_modes = if let Some(ty) = arg_mode_tuple.as_type() {
                    if let TyKind::Tuple(_) = ty.kind() {
                        let mut modes: Vec<Mode> = Vec::new();
                        for t in ty.tuple_fields().iter() {
                            modes.push(get_proof_fn_one_mode(ctxt, span, &t)?);
                        }
                        modes
                    } else {
                        return err_span(span, "unexpected FnProof argument");
                    }
                } else {
                    return err_span(span, "unexpected FnProof argument");
                };
                return Ok(Some((arg_modes, ret_mode)));
            }
            Ok(None)
        }
        _ => Ok(None),
    }
}

pub(crate) fn check_generic_bound<'tcx>(
    tcx: TyCtxt<'tcx>,
    verus_items: &crate::verus_items::VerusItems,
    param_env_src: DefId,
    span: Span,
    trait_def_id: DefId,
    args: &[GenericArg<'tcx>],
) -> Result<Option<vir::ast::GenericBound>, VirErr> {
    if Some(trait_def_id) == tcx.lang_items().unpin_trait()
        || Some(trait_def_id) == tcx.lang_items().sync_trait()
        || Some(trait_def_id) == tcx.get_diagnostic_item(rustc_span::sym::Send)
    {
        // TODO: when we have full support for auto traits, return Some, not None here
        Ok(None)
    } else {
        let mut vir_args = vec![];
        for arg in args.iter() {
            match arg.kind() {
                GenericArgKind::Lifetime(_) => {}
                GenericArgKind::Type(ty) => {
                    vir_args.push(mid_ty_to_vir(
                        tcx,
                        verus_items,
                        None::<&mut HashMap<_, _>>,
                        param_env_src,
                        span,
                        &ty,
                        None,
                    )?);
                }
                GenericArgKind::Const(cnst) => {
                    vir_args.push(mid_ty_const_to_vir(tcx, Some(span), &cnst)?);
                }
            }
        }
        let trait_name = if Some(trait_def_id) == tcx.lang_items().sized_trait() {
            TraitId::Sizedness(Sizedness::Sized)
        } else if Some(trait_def_id) == tcx.lang_items().meta_sized_trait() {
            TraitId::Sizedness(Sizedness::MetaSized)
        } else if Some(trait_def_id) == tcx.lang_items().pointee_sized_trait() {
            TraitId::Sizedness(Sizedness::PointeeSized)
        } else {
            // Verus attributes are `Unparsed` where get_all_attrs is acceptable per its
            // deprecation message.
            #[allow(deprecated)]
            let trait_attrs = tcx.get_all_attrs(trait_def_id);
            let internal_trait = crate::attributes::is_internal_trait(trait_attrs, None)?;
            if internal_trait {
                return err_span(span, "cannot use trait marked `verifier::internal_trait`");
            }

            TraitId::Path(def_id_to_vir_path(
                tcx,
                verus_items,
                trait_def_id,
                None::<&mut HashMap<_, _>>,
            ))
        };
        Ok(Some(Arc::new(GenericBoundX::Trait(trait_name, Arc::new(vir_args)))))
    }
}

// These 2 functions map a GenericParamDef or ParamTy to the name we use for that type
// parameter in VIR.
//
// In rustc_middle, all the type params have a symbol and an index.
// The indices are all unique. The symbols are unique for all the user-declared type
// params, but they aren't necessarily unique for synthetic params.
// (A synthetic param is a nameless type parameter created when the user writes
// something like `x: impl SomeTrait`.)
//
// In order to keep the AIR readable, though, we want to use the symbol names when
// possible. So:
//  - For synthetic params, use impl%{index} for the name.
//  - For other type params, just use the user-given type param name.

fn generic_param_def_to_vir_name(r#gen: &rustc_middle::ty::GenericParamDef) -> String {
    let is_synthetic = match r#gen.kind {
        GenericParamDefKind::Type { synthetic, .. } => synthetic,
        GenericParamDefKind::Const { .. } => false,
        _ => panic!("expected GenericParamDefKind::Type"),
    };

    if is_synthetic {
        vir::def::PREFIX_IMPL_TYPE_PARAM.to_string() + &r#gen.index.to_string()
    } else {
        r#gen.name.as_str().to_string()
    }
}

pub(crate) fn param_ty_to_vir_name(param: &rustc_middle::ty::ParamTy) -> String {
    let name = param.name.as_str();
    if name.starts_with("impl ") {
        vir::def::PREFIX_IMPL_TYPE_PARAM.to_string() + &param.index.to_string()
    } else {
        name.to_string()
    }
}

pub(crate) fn process_predicate_bounds<'tcx, 'a>(
    tcx: TyCtxt<'tcx>,
    param_env_src: DefId,
    verus_items: &crate::verus_items::VerusItems,
    predicates: impl Iterator<Item = &'a (Clause<'tcx>, Span)>,
    _generics: &'tcx rustc_middle::ty::Generics,
) -> Result<Vec<vir::ast::GenericBound>, VirErr>
where
    'tcx: 'a,
{
    let mut bounds: Vec<vir::ast::GenericBound> = Vec::new();
    for (predicate, span) in predicates {
        // REVIEW: rustc docs say that skip_binder is "dangerous"
        match predicate.kind().skip_binder() {
            ClauseKind::RegionOutlives(_) | ClauseKind::TypeOutlives(_) => {
                // can ignore lifetime bounds
            }
            ClauseKind::Trait(TraitClause {
                trait_ref,
                polarity: rustc_middle::ty::ClausePolarity::Positive,
            }) => {
                let substs = trait_ref.args;

                // For a bound like `T: SomeTrait<X, Y, Z>`, then:
                // T should be index 0,
                // X, Y, Z, should be the rest
                // The SomeTrait is given by the def_id

                // Note that
                // T, X, Y, Z are actually all handled symmetrically
                // in the formal theory of Rust's traits;
                // i.e., the `Self` of a trait is actually the same as any of the other
                // type parameters, it's just special in the notation for convenience.

                let trait_def_id = trait_ref.def_id;

                let generic_bound = check_generic_bound(
                    tcx,
                    verus_items,
                    param_env_src,
                    *span,
                    trait_def_id,
                    substs,
                )?;
                if let Some(bound) = generic_bound {
                    bounds.push(bound);
                }
            }
            ClauseKind::Projection(pred) => {
                let item_def_id = pred.projection_term.expect_projection_def_id();
                let typ = if let Some(ty) = pred.term.as_type() {
                    mid_ty_to_vir(
                        tcx,
                        verus_items,
                        None::<&mut HashMap<_, _>>,
                        param_env_src,
                        *span,
                        &ty,
                        None,
                    )?
                } else {
                    return err_span(*span, "Verus does not currently support this type of bound");
                };
                let substs = pred.projection_term.args;
                let trait_def_id = pred.projection_term.trait_def_id(tcx);
                let assoc_item = tcx.associated_item(item_def_id);
                let name = assoc_item_name(&assoc_item, *span)?;
                let generic_bound = check_generic_bound(
                    tcx,
                    verus_items,
                    param_env_src,
                    *span,
                    trait_def_id,
                    substs,
                )?;
                if let Some(generic_bound) = generic_bound {
                    if let GenericBoundX::Trait(TraitId::Path(path), typs) = &*generic_bound {
                        let bound = GenericBoundX::TypEquality(
                            path.clone(),
                            typs.clone(),
                            name.clone(),
                            typ.clone(),
                        );
                        bounds.push(Arc::new(bound));
                    } else {
                        return err_span(
                            *span,
                            "Verus does not currently support this type of bound",
                        );
                    }
                } else {
                    panic!("internal error: generic_bound should return GenericBoundX::Trait")
                }
            }
            ClauseKind::ConstArgHasType(cnst, ty) => {
                let t1 = mid_ty_const_to_vir(tcx, Some(*span), &cnst)?;
                let t2 = mid_ty_to_vir(
                    tcx,
                    verus_items,
                    None::<&mut HashMap<_, _>>,
                    param_env_src,
                    *span,
                    &ty,
                    None,
                )?;
                let bound = GenericBoundX::ConstTyp(t1, t2);
                bounds.push(Arc::new(bound));
            }
            _ => {
                return err_span(*span, "Verus does not currently support this type of bound");
            }
        }
    }
    Ok(bounds)
}

// REVIEW: Consider using rustc_middle generics instead of hir generics
pub(crate) fn check_item_external_generics<'tcx>(
    tcx: TyCtxt<'tcx>,
    self_generics: Option<(&'tcx Generics, DefId)>,
    generics: &'tcx Generics<'tcx>,
    skip_implicit_lifetimes: bool,
    substs_ref: &rustc_middle::ty::GenericArgs<'tcx>,
    skip_self: bool,
    span: Span,
) -> Result<(), VirErr> {
    let mut generics_params: Vec<GenericParam> = vec![];
    if let Some((r#gen, _)) = self_generics {
        generics_params.extend(r#gen.params.iter().cloned());
    }
    generics_params.extend(generics.params.iter().cloned());

    if skip_implicit_lifetimes {
        generics_params.retain(|gp| {
            !matches!(gp.kind, GenericParamKind::Lifetime { kind: LifetimeParamKind::Elided(_) })
        });
    }

    use rustc_middle::ty::ScalarInt;
    // Check that the generics match (important because we do the substitution to get
    // the types from the external definition)
    let n_skip = if skip_self { 1 } else { 0 };
    let mut substs_ref: Vec<_> = substs_ref.iter().skip(n_skip).collect();
    substs_ref.retain(|arg| match arg.kind() {
        GenericArgKind::Const(cnst) => {
            if let ConstKind::Value(Value { ty, valtree }) = cnst.kind() {
                if let ValTreeKind::Leaf(ScalarInt::TRUE) = *valtree {
                    match ty.kind() {
                        TyKind::Bool => false,
                        _ => true,
                    }
                } else {
                    true
                }
            } else {
                true
            }
        }
        _ => true,
    });
    let err = || {
        err_span(
            span,
            format!(
                "expected generics to match: \n expected {}\n found {}",
                generics_params
                    .iter()
                    .map(|x| x.name.ident().to_string())
                    .collect::<Vec<_>>()
                    .join(", "),
                substs_ref.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(", "),
            ),
        )
    };

    if substs_ref.len() != generics_params.len() {
        return err();
    }
    for (generic_arg, generic_param) in substs_ref.iter().zip(generics_params.iter()) {
        // So if we have like
        //    struct ProxyName<X, 'a>(External<X, 'a>);
        // We need to check the <X, 'a> line up
        // The 'generic_param' (hir) is from ProxyName<X, 'a>
        // and the 'generic_arg' (middle) is from the External<X, 'a>
        let param_name = match generic_param.name {
            rustc_hir::ParamName::Plain(ident) => ident.as_str().to_string(),
            _ => {
                return err();
            }
        };

        match (generic_arg.kind(), &generic_param.kind) {
            (
                GenericArgKind::Lifetime(region),
                GenericParamKind::Lifetime { kind: LifetimeParamKind::Explicit },
            ) => {
                // I guess this check doesn't really matter since we ignore lifetimes anyway
                match region.get_name(tcx) {
                    Some(name) if name.as_str() == param_name => { /* okay */ }
                    _ => {
                        return err();
                    }
                }
            }
            (GenericArgKind::Type(ty), GenericParamKind::Type { default: _, synthetic: false }) => {
                match ty.kind() {
                    TyKind::Param(param) if param.name.as_str() == param_name => { /* okay */ }
                    _ => {
                        return err();
                    }
                }
            }
            (GenericArgKind::Const(c), GenericParamKind::Const { ty: _, default: _ }) => {
                match c.kind() {
                    ConstKind::Param(param) if param.name.as_str() == param_name => {
                        // okay
                        // Rust's type checking already checks us that c's type matches ty,
                        // so we don't have to check that here.
                    }
                    _ => {
                        return err();
                    }
                }
            }
            _ => {
                return err();
            }
        }
    }
    Ok(())
}

fn check_generics_bounds_main<'tcx>(
    tcx: TyCtxt<'tcx>,
    verus_items: &crate::verus_items::VerusItems,
    span: Span,
    hir_generics: Option<&'tcx Generics<'tcx>>,
    check_that_external_body_datatype_declares_positivity: bool,
    error_on_polarity: bool,
    def_id: DefId,
    vattrs: Option<&crate::attributes::VerifierAttrs>,
    mut diagnostics: Option<&mut Vec<vir::ast::VirErrAs>>,
) -> Result<(vir::ast::TypPositives, vir::ast::GenericBounds), VirErr> {
    use vir::ast::AcceptRecursiveType;
    let mut accept_recs: HashMap<String, AcceptRecursiveType> = HashMap::new();

    if let Some(hir_generics) = hir_generics {
        for hir_param in hir_generics.params.iter() {
            let GenericParam {
                hir_id: _,
                name: _,
                span,
                pure_wrt_drop: _,
                kind: _,
                def_id: _,
                colon_span: _,
                source: _,
            } = hir_param;

            let vattrs = get_verifier_attrs(
                tcx.hir_attrs(hir_param.hir_id),
                if let Some(diagnostics) = &mut diagnostics { Some(diagnostics) } else { None },
            )?;
            if vattrs.reject_recursive_types
                || vattrs.reject_recursive_types_in_ground_variants
                || vattrs.accept_recursive_types
            {
                let (attr_name, attr) = if vattrs.reject_recursive_types {
                    ("reject_recursive_types", AcceptRecursiveType::Reject)
                } else if vattrs.reject_recursive_types_in_ground_variants {
                    (
                        "reject_recursive_types_in_ground_variants",
                        AcceptRecursiveType::RejectInGround,
                    )
                } else {
                    ("accept_recursive_types", AcceptRecursiveType::Accept)
                };
                let ident = hir_param.name.ident();
                let name = ident.as_str();

                // TODO stop supporthing this entirely
                //return err_span(
                //    *span,
                //    format!("use the attribute style `#[{attr_name:}({name:})]` at the item level"),
                //);

                accept_recs.insert(name.to_string(), attr);

                if let Some(diagnostics) = &mut diagnostics {
                    crate::attributes::warning_maybe(
                        tcx,
                        def_id,
                        *span,
                        &vir::messages::WarningAllow::OldStyleAcceptRejectRecursiveTypes,
                        || {
                            format!(
                                "use the attribute style `#[{attr_name:}({name:})]` at the item level",
                            )
                        },
                        |msg| diagnostics.push(VirErrAs::Warning(msg)),
                    );
                }
            }
        }
    }

    let generics = tcx.generics_of(def_id);

    let mut mid_params: Vec<&rustc_middle::ty::GenericParamDef> = vec![];
    for param in generics.own_params.iter() {
        match &param.kind {
            GenericParamDefKind::Lifetime { .. } => {} // ignore
            GenericParamDefKind::Type { .. } | GenericParamDefKind::Const { .. } => {
                mid_params.push(param);
            }
        }
    }

    let mut typ_params: Vec<(vir::ast::Ident, vir::ast::AcceptRecursiveType)> = Vec::new();

    // Process all trait bounds.
    let predicates = tcx.clauses_of(def_id);
    let bounds =
        process_predicate_bounds(tcx, def_id, verus_items, predicates.clauses.iter(), generics)?;

    // In traits, the first type param is Self. This is handled specially,
    // so we skip it here.
    // (Skipping it also allows the HIR type params and middle type params to line up.)
    let first_param_is_self = mid_params.len() > 0 && mid_params[0].name == kw::SelfUpper;
    let skip_n = if first_param_is_self { 1 } else { 0 };

    if let Some(vattrs) = vattrs {
        for (x, acc) in &vattrs.accept_recursive_type_list {
            if accept_recs.contains_key(x) {
                return err_span(span, format!("duplicate parameter attribute {x}"));
            }
            accept_recs.insert(x.clone(), *acc);
        }
    }

    for mid_param in mid_params.iter().skip(skip_n) {
        unsupported_err_unless!(!mid_param.pure_wrt_drop, span, "`may_dangle` attribute");

        match mid_param.kind {
            GenericParamDefKind::Type { .. } | GenericParamDefKind::Const { .. } => {}
            _ => {
                continue;
            }
        }

        let mut neg = false;
        let mut pos_some = false;
        let mut pos_all = false;
        let param_name = generic_param_def_to_vir_name(mid_param);
        match accept_recs.get(&param_name) {
            None => {}
            Some(AcceptRecursiveType::Reject) => neg = true,
            Some(AcceptRecursiveType::RejectInGround) => pos_some = true,
            Some(AcceptRecursiveType::Accept) => pos_all = true,
        }
        if accept_recs.contains_key(&param_name) {
            if error_on_polarity {
                return err_span(
                    span,
                    "the `accept_recursive_types`/`reject_recursive_types` attributes are not expected for this kind of item",
                );
            }
            accept_recs.remove(&param_name);
        }
        let accept_rec = match (neg, pos_some, pos_all) {
            (true, false, false) => AcceptRecursiveType::Reject,
            // RejectInGround is the default
            (false, true, false) | (false, false, false) => AcceptRecursiveType::RejectInGround,
            (false, false, true) => AcceptRecursiveType::Accept,
            _ => {
                return err_span(
                    span,
                    "type parameter can only have one of `reject_recursive_types`, `reject_recursive_types_in_ground_variants`, `accept_recursive_types`",
                );
            }
        };

        if let GenericParamDefKind::Type { .. } = &mid_param.kind {
            if check_that_external_body_datatype_declares_positivity
                && !neg
                && !pos_some
                && !pos_all
            {
                return err_span(
                    span,
                    "in `external_body` datatype, each type parameter must be one of: `#[verifier::reject_recursive_types]`, `#[verifier::reject_recursive_types_in_ground_variants]`, `#[verifier::accept_recursive_types]` (`reject_recursive_types` is always safe to use)",
                );
            }
        }

        match &mid_param.kind {
            GenericParamDefKind::Const { .. }
            | GenericParamDefKind::Type { has_default: _, synthetic: _ } => {
                // trait/function bounds
                typ_params.push((Arc::new(param_name), accept_rec));
            }
            _ => {
                unsupported_err!(span, "this kind of generic parameter");
            }
        }
    }
    if accept_recs.is_empty() {
        Ok((Arc::new(typ_params), Arc::new(bounds)))
    } else {
        let multiple = accept_recs.len() > 1;
        let unused_attrs = accept_recs.keys().map(|x| x.as_str()).collect::<Vec<_>>().join(", ");
        err_span(
            span,
            format!("unused parameter attribute{} {unused_attrs}", if multiple { "s" } else { "" }),
        )
    }
}

pub(crate) fn check_generics_bounds_no_polarity<'tcx>(
    tcx: TyCtxt<'tcx>,
    verus_items: &crate::verus_items::VerusItems,
    span: Span,
    hir_generics: Option<&'tcx Generics<'tcx>>,
    def_id: DefId,
    diagnostics: Option<&mut Vec<vir::ast::VirErrAs>>,
) -> Result<(Idents, vir::ast::GenericBounds), VirErr> {
    let (typ_params, typ_bounds) = check_generics_bounds_main(
        tcx,
        verus_items,
        span,
        hir_generics,
        false,
        true,
        def_id,
        None,
        diagnostics,
    )?;
    let typ_params = typ_params.iter().map(|(x, _)| x.clone()).collect();
    Ok((Arc::new(typ_params), typ_bounds))
}

pub(crate) fn check_generics_bounds_with_polarity<'tcx>(
    tcx: TyCtxt<'tcx>,
    verus_items: &crate::verus_items::VerusItems,
    span: Span,
    hir_generics: Option<&'tcx Generics<'tcx>>,
    check_that_external_body_datatype_declares_positivity: bool,
    def_id: DefId,
    vattrs: Option<&crate::attributes::VerifierAttrs>,
    diagnostics: Option<&mut Vec<vir::ast::VirErrAs>>,
) -> Result<(vir::ast::TypPositives, vir::ast::GenericBounds), VirErr> {
    check_generics_bounds_main(
        tcx,
        verus_items,
        span,
        hir_generics,
        check_that_external_body_datatype_declares_positivity,
        false,
        def_id,
        vattrs,
        diagnostics,
    )
}

pub(crate) fn ty_is_vec<'tcx>(tcx: TyCtxt<'tcx>, ty: rustc_middle::ty::Ty<'tcx>) -> bool {
    match ty.kind() {
        TyKind::Adt(adt, _) => {
            let rust_item = verus_items::get_rust_item(tcx, adt.did());
            matches!(rust_item, Some(verus_items::RustItem::Vec))
        }
        _ => false,
    }
}

pub(crate) fn ty_remove_references<'tcx>(
    ty: &'tcx rustc_middle::ty::Ty<'tcx>,
) -> &'tcx rustc_middle::ty::Ty<'tcx> {
    match ty.kind() {
        TyKind::Ref(_, t, Mutability::Not) => ty_remove_references(&t),
        _ => ty,
    }
}

/// Add the OpaqueDef to vir if the function returns an opaque type.
/// If the opaque type is defined by assume specification,
/// check the opaque type defined by the original assume_specification function too.
/// Note: We have checked that the return types of the assume_specification function and
/// assume specification match exactly.
pub(crate) fn check_fn_opaque_ty<'tcx>(
    ctxt: &Context<'tcx>,
    opaque_types: &mut OpaqueTypes,
    fn_def_id: &DefId,
    span: Span,
    assume_specification_def_id: Option<&DefId>,
    collect_hidden_type_eqs: bool,
) -> Result<(HashMap<Path, Path>, HiddenTypes), VirErr> {
    let mut assume_specification_opaque_type_map = HashMap::new();
    let mut hidden_type_eqs = HiddenTypes::default();
    if !ctxt.tcx.def_kind(*fn_def_id).is_fn_like() {
        return Ok((assume_specification_opaque_type_map, hidden_type_eqs));
    }
    let ty = ctxt.tcx.fn_sig(*fn_def_id).skip_binder().output().skip_binder();
    let assume_specification_ty =
        if let Some(assume_specification_def_id) = assume_specification_def_id {
            Some(ctxt.tcx.fn_sig(*assume_specification_def_id).skip_binder().output().skip_binder())
        } else {
            None
        };
    opaque_def_to_vir(
        ctxt,
        opaque_types,
        fn_def_id,
        &ty,
        span,
        assume_specification_ty.as_ref(),
        false,
        &mut assume_specification_opaque_type_map,
        collect_hidden_type_eqs,
        &mut hidden_type_eqs,
    )?;
    Ok((assume_specification_opaque_type_map, hidden_type_eqs))
}

/// What opaque_def_to_vir collects about the hidden types of a function's opaque types (with
/// `collect_hidden_type_eqs`): each opaque type's equality with its hidden type, and the impls
/// by which the hidden types satisfy the opaque types' bounds
#[derive(Default)]
pub(crate) struct HiddenTypes {
    pub(crate) eqs: Vec<(Typ, Typ)>,
    pub(crate) impl_paths: Vec<ImplPath>,
}

/// The impls by which the hidden type of an opaque type defined by `fn_def_id` satisfies the
/// opaque type's `bounds` (instantiated as in the function's signature), selected in the
/// function's typing environment, as Rust's check_opaque_meets_bounds proves them, but with every
/// opaque type in them (the opaque type itself, and another function's, also through generic
/// arguments and nested impls' bounds) replaced by its hidden type, recursively
/// (reveal_opaque_types): the impls of a value of another opaque type are the impls of its hidden
/// type, and need not be reachable through any call in VIR (the function's body may be
/// external_body, or external with an assume_specification). Bounds that hold through the
/// function's own bounds (a type parameter's impl) add nothing here: the function's callers
/// supply those impls. Auto-trait bounds are left out (see impl_paths_for_clauses).
fn hidden_type_impl_paths<'tcx>(
    ctxt: &Context<'tcx>,
    fn_def_id: DefId,
    bounds: rustc_middle::ty::Clauses<'tcx>,
    span: Span,
) -> Result<vir::ast::ImplPaths, VirErr> {
    let clauses = bounds.iter().map(|c| (None, c)).collect();
    impl_paths_for_clauses(ctxt.tcx, &ctxt.verus_items, fn_def_id, clauses, None, span, true)
}

pub(crate) fn opaque_def_to_vir<'tcx>(
    ctxt: &Context<'tcx>,
    opaque_types: &mut OpaqueTypes,
    fn_def_id: &DefId,
    ty: &rustc_middle::ty::Ty<'tcx>,
    span: Span,
    assume_specification_ty: Option<&rustc_middle::ty::Ty<'tcx>>,
    is_assume_specification_ty: bool,
    assume_specification_opaque_type_map: &mut HashMap<Path, Path>,
    collect_hidden_type_eqs: bool,
    hidden_type_eqs: &mut HiddenTypes,
) -> Result<Option<OpaqueType>, VirErr> {
    let unmatch_err_msg = "`impl Trait` return type of `assume_specification` does not match the `impl Trait` return type of the original function";
    let unmatch_err = || crate::internal_err!(span, unmatch_err_msg);

    match (
        ty.kind(),
        assume_specification_ty.map(|assume_specification_ty| assume_specification_ty.kind()),
    ) {
        (rustc_middle::ty::TyKind::Alias(_, al_ty), _)
            if matches!(al_ty.kind, rustc_middle::ty::AliasTyKind::Opaque { .. }) =>
        {
            let alias_def_id =
                al_ty.kind.try_to_opaque().expect("alias kind was checked to be opaque");
            let span = ctxt.tcx.def_span(alias_def_id);
            let opaque_type_path = def_id_to_vir_path(
                ctxt.tcx,
                &ctxt.verus_items,
                alias_def_id.into(),
                None::<&mut HashMap<_, _>>,
            );
            let mut trait_bounds = Vec::new();
            let mut args = Vec::new();
            for arg in al_ty.args {
                match arg.kind() {
                    rustc_type_ir::GenericArgKind::Lifetime(_) => {}
                    rustc_type_ir::GenericArgKind::Type(ty) => {
                        args.push(mid_ty_to_vir(
                            ctxt.tcx,
                            &ctxt.verus_items,
                            None::<&mut HashMap<_, _>>,
                            alias_def_id.into(),
                            span,
                            &ty,
                            None,
                        )?);
                    }
                    rustc_type_ir::GenericArgKind::Const(cnst) => {
                        args.push(crate::rust_to_vir_base::mid_ty_const_to_vir(
                            ctxt.tcx,
                            Some(span),
                            &cnst,
                        )?);
                    }
                }
            }

            let typing_env = TypingEnv::non_body_analysis(ctxt.tcx, alias_def_id);
            let instantiated_bounds = ctxt.tcx.normalize_erasing_regions(
                typing_env,
                ctxt.tcx.item_bounds(alias_def_id).instantiate(ctxt.tcx, al_ty.args),
            );

            // If the opaque type is defined by assume specification, recursively reveal the
            // bounds of the assume_specification opaque type too.
            let assume_specification_ty_instantiated_bounds = if let Some(assume_specification_ty) =
                assume_specification_ty
            {
                if let rustc_middle::ty::TyKind::Alias(_, assume_specification_al_ty) =
                    assume_specification_ty.kind()
                    && matches!(
                        assume_specification_al_ty.kind,
                        rustc_middle::ty::AliasTyKind::Opaque { .. }
                    )
                {
                    let assume_specification_alias_def_id = assume_specification_al_ty
                        .kind
                        .try_to_opaque()
                        .expect("alias kind was checked to be opaque");
                    let assume_specification_span =
                        ctxt.tcx.def_span(assume_specification_alias_def_id);

                    let assume_specification_typing_env =
                        TypingEnv::non_body_analysis(ctxt.tcx, assume_specification_alias_def_id);
                    Some((
                        ctxt.tcx.normalize_erasing_regions(
                            assume_specification_typing_env,
                            ctxt.tcx
                                .item_bounds(assume_specification_alias_def_id)
                                .instantiate(ctxt.tcx, assume_specification_al_ty.args),
                        ),
                        assume_specification_span,
                    ))
                } else {
                    return unmatch_err();
                }
            } else {
                None
            };

            for i in 0..instantiated_bounds.len() {
                match instantiated_bounds[i].kind().skip_binder() {
                    ClauseKind::Trait(TraitClause {
                        trait_ref,
                        polarity: rustc_middle::ty::ClausePolarity::Positive,
                    }) => {
                        let substs = trait_ref.args;
                        let trait_def_id = trait_ref.def_id;
                        let generic_bound = check_generic_bound(
                            ctxt.tcx,
                            &ctxt.verus_items,
                            alias_def_id,
                            span,
                            trait_def_id,
                            substs,
                        )?;
                        if let Some(generic_bound) = generic_bound {
                            trait_bounds.push(generic_bound);
                        } else {
                            unsupported_err!(span, "this type of bound");
                        }
                    }

                    // Additional opaque types can be defined in projections, recurse into them.
                    ClauseKind::Projection(pred) => {
                        let item_def_id = pred.projection_term.expect_projection_def_id();
                        // find the corresponding nested type in the opaque type projection, if it exists
                        let nested_assume_specification_ty = if let Some((
                            assume_specification_ty_instantiated_bounds,
                            assume_specification_ty_span,
                        )) =
                            assume_specification_ty_instantiated_bounds
                        {
                            if let ClauseKind::Projection(assume_specification_pred) =
                                assume_specification_ty_instantiated_bounds[i].kind().skip_binder()
                            {
                                let assume_specification_item_def_id = assume_specification_pred
                                    .projection_term
                                    .expect_projection_def_id();

                                if Some(assume_specification_item_def_id)
                                    == ctxt.tcx.lang_items().fn_once_output()
                                {
                                    return unmatch_err();
                                }

                                if let TermKind::Ty(assume_specification_ty_kind) =
                                    assume_specification_pred.term.kind()
                                {
                                    Some(assume_specification_ty_kind)
                                } else {
                                    return err_span(
                                        assume_specification_ty_span,
                                        "Verus does not currently support this type of bound",
                                    );
                                }
                            } else {
                                return unmatch_err();
                            }
                        } else {
                            None
                        };
                        // recurse. one level deeper into both the assume_specification opaque type and the current opaque type
                        let typ = if let TermKind::Ty(nested_ty) = pred.term.kind() {
                            opaque_def_to_vir(
                                ctxt,
                                opaque_types,
                                fn_def_id,
                                &nested_ty,
                                span,
                                nested_assume_specification_ty.as_ref(),
                                is_assume_specification_ty,
                                assume_specification_opaque_type_map,
                                collect_hidden_type_eqs,
                                hidden_type_eqs,
                            )?;
                            mid_ty_to_vir(
                                ctxt.tcx,
                                &ctxt.verus_items,
                                None::<&mut HashMap<_, _>>,
                                alias_def_id.into(),
                                span,
                                &nested_ty,
                                None,
                            )?
                        } else {
                            return err_span(
                                span,
                                "Verus does not currently support this type of bound",
                            );
                        };
                        let substs = pred.projection_term.args;
                        let trait_def_id = pred.projection_term.trait_def_id(ctxt.tcx);
                        let assoc_item = ctxt.tcx.associated_item(item_def_id);
                        let name = assoc_item_name(&assoc_item, span)?;
                        let generic_bound = check_generic_bound(
                            ctxt.tcx,
                            &ctxt.verus_items,
                            alias_def_id.into(),
                            span,
                            trait_def_id,
                            substs,
                        )?;
                        if let Some(generic_bound) = generic_bound {
                            if let GenericBoundX::Trait(TraitId::Path(path), typs) = &*generic_bound
                            {
                                let bound = GenericBoundX::TypEquality(
                                    path.clone(),
                                    typs.clone(),
                                    name.clone(),
                                    typ.clone(),
                                );
                                trait_bounds.push(Arc::new(bound));
                            } else {
                                return err_span(
                                    span,
                                    "Verus does not currently support this type of bound",
                                );
                            }
                        } else {
                            panic!(
                                "internal error: generic_bound should return GenericBoundX::Trait"
                            )
                        }
                    }
                    _ => {}
                }
            }

            let assume_specification_opaque_ty_vir =
                if let Some(assume_specification_ty) = assume_specification_ty {
                    Some(
                        opaque_def_to_vir(
                            ctxt,
                            opaque_types,
                            fn_def_id,
                            &assume_specification_ty,
                            span,
                            None,
                            true,
                            assume_specification_opaque_type_map,
                            collect_hidden_type_eqs,
                            hidden_type_eqs,
                        )?
                        .expect(unmatch_err_msg),
                    )
                } else {
                    None
                };

            let opaque_ty_vir = ctxt.spanned_new(
                span,
                OpaqueTypeX {
                    def_fun: Arc::new(vir::ast::FunX {
                        path: def_id_to_vir_path(
                            ctxt.tcx,
                            &ctxt.verus_items,
                            *fn_def_id,
                            None::<&mut HashMap<_, _>>,
                        ),
                    }),
                    name: opaque_type_path.clone(),
                    typ_params: Arc::new(args),
                    typ_bounds: Arc::new(trait_bounds),
                },
            );
            if collect_hidden_type_eqs && !is_assume_specification_ty {
                let hidden_ty = ctxt
                    .tcx
                    .type_of_opaque_hir_typeck(alias_def_id.expect_local())
                    .instantiate(ctxt.tcx, al_ty.args)
                    .skip_norm_wip();
                let impl_paths =
                    hidden_type_impl_paths(ctxt, *fn_def_id, instantiated_bounds, span)?;
                hidden_type_eqs.impl_paths.extend(impl_paths.iter().cloned());
                if let Ok(hidden_typ) = mid_ty_to_vir(
                    ctxt.tcx,
                    &ctxt.verus_items,
                    None::<&mut HashMap<_, _>>,
                    *fn_def_id,
                    span,
                    &hidden_ty,
                    None,
                ) {
                    let opaque_typ = Arc::new(TypX::Opaque {
                        def_path: opaque_type_path.clone(),
                        args: opaque_ty_vir.x.typ_params.clone(),
                    });
                    hidden_type_eqs.eqs.push((opaque_typ, hidden_typ));
                }
            }
            if let Some(assume_specification_opaque_ty_vir) = &assume_specification_opaque_ty_vir {
                assume_specification_opaque_type_map.insert(
                    assume_specification_opaque_ty_vir.x.name.clone(),
                    opaque_type_path.clone(),
                );
            }
            if !is_assume_specification_ty {
                opaque_types.push(opaque_ty_vir.clone());
            }

            Ok(Some(opaque_ty_vir))
        }
        (rustc_middle::ty::TyKind::Array(ty, _), None)
        | (rustc_middle::ty::TyKind::Pat(ty, _), None)
        | (rustc_middle::ty::TyKind::Slice(ty), None)
        | (rustc_middle::ty::TyKind::RawPtr(ty, _), None)
        | (rustc_middle::ty::TyKind::Ref(_, ty, _), None) => {
            opaque_def_to_vir(
                ctxt,
                opaque_types,
                fn_def_id,
                &ty,
                span,
                None,
                false,
                assume_specification_opaque_type_map,
                collect_hidden_type_eqs,
                hidden_type_eqs,
            )?;
            Ok(None)
        }
        (rustc_middle::ty::TyKind::Array(ty, _), Some(rustc_middle::ty::TyKind::Array(ty2, _)))
        | (rustc_middle::ty::TyKind::Pat(ty, _), Some(rustc_middle::ty::TyKind::Pat(ty2, _)))
        | (rustc_middle::ty::TyKind::Slice(ty), Some(rustc_middle::ty::TyKind::Slice(ty2)))
        | (
            rustc_middle::ty::TyKind::RawPtr(ty, _),
            Some(rustc_middle::ty::TyKind::RawPtr(ty2, _)),
        )
        | (
            rustc_middle::ty::TyKind::Ref(_, ty, _),
            Some(rustc_middle::ty::TyKind::Ref(_, ty2, _)),
        ) => {
            opaque_def_to_vir(
                ctxt,
                opaque_types,
                fn_def_id,
                &ty,
                span,
                Some(ty2),
                false,
                assume_specification_opaque_type_map,
                collect_hidden_type_eqs,
                hidden_type_eqs,
            )?;
            Ok(None)
        }
        (rustc_middle::ty::TyKind::Tuple(tys), None) => {
            for ty in tys.iter() {
                opaque_def_to_vir(
                    ctxt,
                    opaque_types,
                    fn_def_id,
                    &ty,
                    span,
                    None,
                    false,
                    assume_specification_opaque_type_map,
                    collect_hidden_type_eqs,
                    hidden_type_eqs,
                )?;
            }
            Ok(None)
        }
        (rustc_middle::ty::TyKind::Tuple(tys), Some(rustc_middle::ty::TyKind::Tuple(tys2))) => {
            if tys.len() != tys2.len() {
                return unmatch_err();
            }
            for (ty1, ty2) in tys.iter().zip(tys2.iter()) {
                opaque_def_to_vir(
                    ctxt,
                    opaque_types,
                    fn_def_id,
                    &ty1,
                    span,
                    Some(&ty2),
                    false,
                    assume_specification_opaque_type_map,
                    collect_hidden_type_eqs,
                    hidden_type_eqs,
                )?;
            }
            Ok(None)
        }
        (rustc_middle::ty::TyKind::Adt(_, generic_args), None)
        | (rustc_middle::ty::TyKind::Closure(_, generic_args), None)
        | (rustc_middle::ty::TyKind::CoroutineClosure(_, generic_args), None)
        | (rustc_middle::ty::TyKind::Coroutine(_, generic_args), None)
        | (rustc_middle::ty::TyKind::CoroutineWitness(_, generic_args), None) => {
            for generic_arg in generic_args.iter() {
                if let Some(ty) = generic_arg.as_type() {
                    opaque_def_to_vir(
                        ctxt,
                        opaque_types,
                        fn_def_id,
                        &ty,
                        span,
                        None,
                        false,
                        assume_specification_opaque_type_map,
                        collect_hidden_type_eqs,
                        hidden_type_eqs,
                    )?;
                } else {
                    continue;
                }
            }
            Ok(None)
        }
        (rustc_middle::ty::TyKind::FnDef(_, generic_args), None) => {
            let generic_args = fn_def_args(*generic_args, span)?;
            for generic_arg in generic_args.iter() {
                if let Some(ty) = generic_arg.as_type() {
                    opaque_def_to_vir(
                        ctxt,
                        opaque_types,
                        fn_def_id,
                        &ty,
                        span,
                        None,
                        false,
                        assume_specification_opaque_type_map,
                        collect_hidden_type_eqs,
                        hidden_type_eqs,
                    )?;
                } else {
                    continue;
                }
            }
            Ok(None)
        }
        (
            rustc_middle::ty::TyKind::Adt(_, generic_args1),
            Some(rustc_middle::ty::TyKind::Adt(_, generic_args2)),
        )
        | (
            rustc_middle::ty::TyKind::Closure(_, generic_args1),
            Some(rustc_middle::ty::TyKind::Closure(_, generic_args2)),
        )
        | (
            rustc_middle::ty::TyKind::CoroutineClosure(_, generic_args1),
            Some(rustc_middle::ty::TyKind::CoroutineClosure(_, generic_args2)),
        )
        | (
            rustc_middle::ty::TyKind::Coroutine(_, generic_args1),
            Some(rustc_middle::ty::TyKind::Coroutine(_, generic_args2)),
        )
        | (
            rustc_middle::ty::TyKind::CoroutineWitness(_, generic_args1),
            Some(rustc_middle::ty::TyKind::CoroutineWitness(_, generic_args2)),
        ) => {
            if generic_args1.len() != generic_args2.len() {
                return unmatch_err();
            }
            for (generic_arg1, generic_args) in generic_args1.iter().zip(generic_args2.iter()) {
                match (generic_arg1.as_type(), generic_args.as_type()) {
                    (Some(ty1), Some(ty2)) => {
                        opaque_def_to_vir(
                            ctxt,
                            opaque_types,
                            fn_def_id,
                            &ty1,
                            span,
                            Some(&ty2),
                            false,
                            assume_specification_opaque_type_map,
                            collect_hidden_type_eqs,
                            hidden_type_eqs,
                        )?;
                    }
                    (None, None) => continue,
                    _ => return unmatch_err(),
                }
            }
            Ok(None)
        }
        (
            rustc_middle::ty::TyKind::FnDef(_, generic_args1),
            Some(rustc_middle::ty::TyKind::FnDef(_, generic_args2)),
        ) => {
            let generic_args1 = fn_def_args(*generic_args1, span)?;
            let generic_args2 = fn_def_args(*generic_args2, span)?;
            if generic_args1.len() != generic_args2.len() {
                return unmatch_err();
            }
            for (generic_arg1, generic_args) in generic_args1.iter().zip(generic_args2.iter()) {
                match (generic_arg1.as_type(), generic_args.as_type()) {
                    (Some(ty1), Some(ty2)) => {
                        opaque_def_to_vir(
                            ctxt,
                            opaque_types,
                            fn_def_id,
                            &ty1,
                            span,
                            Some(&ty2),
                            false,
                            assume_specification_opaque_type_map,
                            collect_hidden_type_eqs,
                            hidden_type_eqs,
                        )?;
                    }
                    (None, None) => continue,
                    _ => return unmatch_err(),
                }
            }
            Ok(None)
        }
        (rustc_middle::ty::TyKind::FnPtr(fn_tys, _), None) => {
            opaque_def_to_vir(
                ctxt,
                opaque_types,
                fn_def_id,
                &fn_tys.skip_binder().output(),
                span,
                None,
                false,
                assume_specification_opaque_type_map,
                collect_hidden_type_eqs,
                hidden_type_eqs,
            )?;
            Ok(None)
        }
        (
            rustc_middle::ty::TyKind::FnPtr(fn_tys1, _),
            Some(rustc_middle::ty::TyKind::FnPtr(fn_tys2, _)),
        ) => {
            opaque_def_to_vir(
                ctxt,
                opaque_types,
                fn_def_id,
                &fn_tys1.skip_binder().output(),
                span,
                Some(&fn_tys2.skip_binder().output()),
                false,
                assume_specification_opaque_type_map,
                collect_hidden_type_eqs,
                hidden_type_eqs,
            )?;
            Ok(None)
        }
        _ => Ok(None),
    }
}

/// https://github.com/verus-lang/verus/issues/2541
pub(crate) fn hack_fix_no_lifetime_opaque_ty_issue2541<'tcx>(
    tcx: TyCtxt<'tcx>,
    ty: rustc_middle::ty::Ty<'tcx>,
) -> rustc_middle::ty::Ty<'tcx> {
    // replace unbound lifetime vars with 'static
    // this is _kind of_ like ignoring lifetime constraints, though only works if lifetime
    // params are used covariantly
    rustc_middle::ty::fold_regions(tcx, ty, |region, _debruijn| {
        if matches!(region.kind(), rustc_middle::ty::ReErased) {
            tcx.lifetimes.re_static
        } else {
            region
        }
    })
}

/// The name of an associated item, or an unsupported-feature error for the associated types
/// rustc synthesizes for `-> impl Trait` in traits and `async fn` in traits, which have none.
pub(crate) fn assoc_item_name(
    assoc_item: &rustc_middle::ty::AssocItem,
    span: Span,
) -> Result<vir::ast::Ident, VirErr> {
    match assoc_item.opt_name() {
        Some(name) => Ok(Arc::new(name.to_string())),
        None => unsupported_err!(
            span,
            "return-position `impl Trait` in a trait, or `async fn` in a trait"
        ),
    }
}
