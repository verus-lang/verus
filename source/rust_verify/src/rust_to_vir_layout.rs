//! `size_of` and `align_of` facts derived from rustc's layout.
//!
//! For every concrete type that the verified crate mentions, the facts that rustc computes for the
//! compilation target are exported as broadcast axioms, as if `global layout T is size == N,
//! align == A` had been written. The axioms are pruned unless `size_of` and the type are reached.
//! The crate records the target, and crates derived for different targets cannot be combined.
//! The derivation runs only with `-V derive-layout`.

use crate::context::ContextX;
use crate::verus_items::{VerusItem, VstdItem};
use rustc_middle::ty::util::IntTypeExt;
use rustc_middle::ty::{Ty, TyKind, TypeVisitableExt, TypingEnv};
use std::collections::HashSet;
use std::sync::Arc;
use vir::ast::{
    ArchWordBits, BinaryOp, CallTarget, CallTargetAttrs, CallTargetKind, ExprX, FunX, Function,
    FunctionAttrsX, FunctionKind, IntRange, ItemKind, Mode, Opaqueness, ParamX, SpannedTyped,
    TriggerAnnotation, Typ, TypX, UnaryOp, VirErr, Visibility,
};
use vir::ast_util::{bool_typ, unit_typ};
use vir::def::Spanned;

/// The prebuilt libraries are not derived for a target
fn derivation_enabled(ctxt: &ContextX<'_>) -> bool {
    ctxt.cmd_line_args.derive_layout
        && !matches!(
            ctxt.crate_name,
            vir::ast::CrateId::Vstd | vir::ast::CrateId::Core | vir::ast::CrateId::Alloc
        )
}

/// Records the concrete types inside `ty`, which are candidates for derived layout facts.
pub(crate) fn record_candidates<'tcx>(
    ctxt: &ContextX<'tcx>,
    param_env_src: rustc_hir::def_id::DefId,
    ty: Ty<'tcx>,
) {
    if !derivation_enabled(ctxt) || ty.has_param() || ty.has_infer() {
        return;
    }
    let mut candidates = ctxt.layout_candidates.borrow_mut();
    for arg in ty.walk() {
        if let Some(t) = arg.as_type() {
            if !t.has_param() && !t.has_infer() {
                candidates.entry(t).or_insert(param_env_src);
            }
        }
    }
}

/// Whether the layout of `ty` can depend on the width of `usize`
fn depends_on_pointer_width<'tcx>(
    ctxt: &ContextX<'tcx>,
    typing_env: TypingEnv<'tcx>,
    ty: Ty<'tcx>,
    seen: &mut HashSet<Ty<'tcx>>,
) -> bool {
    let tcx = ctxt.tcx;
    if !seen.insert(ty) {
        return false;
    }
    match ty.kind() {
        TyKind::Bool | TyKind::Char | TyKind::Float(_) | TyKind::Never => false,
        TyKind::Int(t) => matches!(t, rustc_middle::ty::IntTy::Isize),
        TyKind::Uint(t) => matches!(t, rustc_middle::ty::UintTy::Usize),
        TyKind::Tuple(tys) => {
            tys.iter().any(|t| depends_on_pointer_width(ctxt, typing_env, t, seen))
        }
        // the length is the constant that rustc evaluated for the target
        TyKind::Array(t, _) => depends_on_pointer_width(ctxt, typing_env, *t, seen),
        // `NonZero<T>` contains a pattern type `T is 1..`, whose bounds are literals; its layout
        // depends on the width of `usize` only through `T`
        TyKind::Adt(adt, args)
            if tcx.is_diagnostic_item(rustc_span::Symbol::intern("NonZero"), adt.did()) =>
        {
            args.types().any(|t| depends_on_pointer_width(ctxt, typing_env, t, seen))
        }
        TyKind::Adt(adt, args) => {
            // `#[repr(isize)]` and `#[repr(usize)]`
            if adt.is_enum()
                && adt.repr().int.is_some()
                && depends_on_pointer_width(
                    ctxt,
                    typing_env,
                    adt.repr().discr_type().to_ty(tcx),
                    seen,
                )
            {
                return true;
            }
            adt.all_fields().any(|field| {
                match tcx.try_normalize_erasing_regions(typing_env, field.ty(tcx, args)) {
                    Ok(t) => depends_on_pointer_width(ctxt, typing_env, t, seen),
                    // the layout of this type is not computed
                    Err(_) => true,
                }
            })
        }
        // pointers, references, function pointers, trait objects, closures, pattern types, ...
        _ => true,
    }
}

pub(crate) struct DerivedLayouts {
    pub functions: Vec<Function>,
    /// The target the facts were computed for, if there is at least one fact
    pub target: Option<String>,
}

/// Builds one broadcast axiom per concrete type recorded by `record_candidates`
pub(crate) fn derive_layout_functions<'tcx>(
    ctxt: &ContextX<'tcx>,
    arch_word_bits: ArchWordBits,
) -> Result<DerivedLayouts, VirErr> {
    let none = DerivedLayouts { functions: vec![], target: None };
    let tcx = ctxt.tcx;
    if !derivation_enabled(ctxt) || tcx.sess.opts.unstable_opts.randomize_layout {
        return Ok(none);
    }
    let vstd_fun = |item: VstdItem, path: &str| {
        let key = VerusItem::Vstd(item, Some(Arc::new(path.to_owned())));
        ctxt.verus_items
            .name_to_id
            .get(&key)
            .map(|def_id| Arc::new(FunX { path: ctxt.def_id_to_vir_path(*def_id) }))
    };
    let (Some(size_of), Some(align_of)) = (
        vstd_fun(VstdItem::LayoutSizeOf, "layout::size_of"),
        vstd_fun(VstdItem::LayoutAlignOf, "layout::align_of"),
    ) else {
        return Ok(none);
    };

    let target_bits = tcx.data_layout.pointer_size().bits() as u32;
    let pointer_width_known = arch_word_bits == ArchWordBits::Exactly(target_bits);
    let typing_env = TypingEnv::fully_monomorphized();
    let mut candidates: Vec<(Ty<'tcx>, rustc_hir::def_id::DefId)> =
        ctxt.layout_candidates.borrow().iter().map(|(t, d)| (*t, *d)).collect();
    candidates.sort_by_cached_key(|(t, _)| format!("{:?}", t));

    let span = tcx.def_span(rustc_hir::def_id::CRATE_DEF_ID);
    let air_span = ctxt.spans.to_air_span(span);
    let root = crate::rust_to_vir::get_root_module_path(ctxt);
    let nat = Arc::new(TypX::Int(IntRange::Nat));
    // A declared layout takes precedence
    let mut seen_typs: HashSet<crate::rust_to_vir_global::TypIgnoreImplPaths> = ctxt
        .explicit_layout_typs
        .iter()
        .map(|t| crate::rust_to_vir_global::TypIgnoreImplPaths(t.clone()))
        .collect();
    let mut functions = Vec::new();
    for (ty, param_env_src) in candidates {
        // a type that cannot be normalized has no layout
        let Ok(ty) = tcx
            .try_normalize_erasing_regions(typing_env, rustc_middle::ty::Unnormalized::new_wip(ty))
        else {
            continue;
        };
        if ty.has_param() || ty.has_infer() || ty.has_aliases() {
            continue;
        }
        if !matches!(
            ty.kind(),
            TyKind::Bool
                | TyKind::Char
                | TyKind::Int(_)
                | TyKind::Uint(_)
                | TyKind::Float(_)
                | TyKind::Tuple(_)
                | TyKind::Array(..)
                | TyKind::Adt(..)
                | TyKind::Ref(_, _, rustc_ast::Mutability::Mut)
        ) {
            continue;
        }
        if !pointer_width_known
            && depends_on_pointer_width(ctxt, typing_env, ty, &mut HashSet::new())
        {
            continue;
        }
        let Ok(layout) = tcx.layout_of(typing_env.as_query_input(ty)) else {
            continue;
        };
        if !layout.is_sized() {
            continue;
        }
        let Ok(typ) = crate::rust_to_vir_base::mid_ty_to_vir(
            tcx,
            &ctxt.verus_items,
            None::<&mut std::collections::HashMap<_, _>>,
            param_env_src,
            span,
            &ty,
            None,
        ) else {
            continue;
        };
        // mathematical integers are not stored
        if matches!(&*typ, TypX::Int(IntRange::Int | IntRange::Nat)) {
            continue;
        }
        if vir::layout::layout_of_typ_supported(&typ, &air_span, true).is_err() {
            continue;
        }
        // `&mut T`, `Box<T>`, `Rc<T>` and `Arc<T>` are derived only where they have the layout of
        // `&T`, for which vstd has axioms
        let pointee = match (ty.kind(), &*typ) {
            (TyKind::Ref(_, pointee, _), _) => Some(*pointee),
            (
                TyKind::Adt(_, args),
                TypX::Decorate(
                    vir::ast::TypDecoration::Box
                    | vir::ast::TypDecoration::Rc
                    | vir::ast::TypDecoration::Arc,
                    _,
                    _,
                ),
            ) => args.types().next(),
            _ => None,
        };
        if let Some(pointee) = pointee {
            let shared_ref = Ty::new_imm_ref(tcx, tcx.lifetimes.re_erased, pointee);
            match tcx.layout_of(typing_env.as_query_input(shared_ref)) {
                Ok(l) if l.size == layout.size && l.align.abi == layout.align.abi => {}
                _ => continue,
            }
        }
        if !seen_typs.insert(crate::rust_to_vir_global::TypIgnoreImplPaths(typ.clone())) {
            continue;
        }
        let type_name: String = vir::ast_util::typ_to_diagnostic_str(&typ)
            .chars()
            .map(|c| if c.is_alphanumeric() { c } else { '_' })
            .collect();
        let facts = [
            (&size_of, layout.size.bytes() as u128, "size"),
            (&align_of, layout.align.abi.bytes() as u128, "align"),
        ];
        for (fact_fun, value, kind) in facts {
            let name = Arc::new(FunX {
                path: root.push_segment(vir::ast::Segment::V(
                    // `%` cannot occur in the name of a user function
                    Arc::new(format!(
                        "VERUS%derived_{}_of_{}_{}",
                        kind,
                        type_name,
                        functions.len()
                    )),
                    0,
                )),
            });
            let mk = |e: ExprX, t: &Typ| SpannedTyped::new(&air_span, t, e);
            let call = mk(
                ExprX::Call {
                    target: CallTarget::Fun(
                        CallTargetKind::Static,
                        fact_fun.clone(),
                        Arc::new(vec![typ.clone()]),
                        Arc::new(vec![]),
                        CallTargetAttrs {
                            autospec: vir::ast::AutospecUsage::Final,
                            const_var: false,
                            assume_external_allowed: false,
                        },
                    ),
                    args: Arc::new(vec![]),
                    post_args: None,
                    body: None,
                },
                &nat,
            );
            let trigger =
                mk(ExprX::Unary(UnaryOp::Trigger(TriggerAnnotation::Trigger(None)), call), &nat);
            let constant = mk(ExprX::Const(vir::ast_util::const_int_from_u128(value)), &nat);
            let eq = mk(ExprX::Binary(BinaryOp::Eq(Mode::Spec), trigger, constant), &bool_typ());
            functions.push(mk_axiom_function(&air_span, name, eq));
        }
    }
    let target = if functions.is_empty() {
        None
    } else {
        Some(tcx.sess.opts.target_triple.tuple().to_owned())
    };
    Ok(DerivedLayouts { functions, target })
}

/// A `broadcast proof fn` without parameters and with the single `ensures` clause `ensure`
fn mk_axiom_function(
    span: &vir::messages::Span,
    name: vir::ast::Fun,
    ensure: vir::ast::Expr,
) -> Function {
    let ret = Spanned::new(
        span.clone(),
        ParamX {
            name: vir::ast_util::air_unique_var(vir::def::RETURN_VALUE),
            typ: unit_typ(),
            mode: Mode::Proof,
            unwrapped_info: None,
            user_mut: false,
        },
    );
    let public = Visibility { restricted_to: None };
    Spanned::new(
        span.clone(),
        vir::ast::FunctionX {
            name,
            proxy: None,
            kind: FunctionKind::Static,
            visibility: public.clone(),
            body_visibility: vir::ast::BodyVisibility::Visibility(public),
            opaqueness: Opaqueness::Opaque,
            owning_module: None,
            mode: Mode::Proof,
            typ_params: Arc::new(vec![]),
            typ_bounds: Arc::new(vec![]),
            params: Arc::new(vec![]),
            outer_ret: ret.clone(),
            inner_ret: ret,
            require: Arc::new(vec![]),
            ensure: (Arc::new(vec![ensure]), Arc::new(vec![])),
            returns: None,
            decrease: Arc::new(vec![]),
            decrease_when: None,
            decrease_by: None,
            fndef_axioms: None,
            mask_spec: None,
            atomic_update: None,
            unwind_spec: None,
            item_kind: ItemKind::Function,
            attrs: Arc::new(FunctionAttrsX {
                inline: false,
                broadcast_forall: true,
                broadcast_forall_only: true,
                no_auto_trigger: false,
                auto_ext_equal: vir::ast::AutoExtEqual {
                    assert: false,
                    assert_by: false,
                    ensures: false,
                    invariant: false,
                },
                autospec: None,
                bit_vector: false,
                atomic: false,
                integer_ring: false,
                is_decrease_by: false,
                check_recommends: false,
                nonlinear: false,
                spinoff_prover: false,
                memoize: false,
                rlimit: None,
                print_zero_args: true,
                print_as_method: false,
                prophecy_dependent: false,
                size_of_broadcast_proof: true,
                derived_layout_fact: true,
                is_type_invariant_fn: false,
                is_external_body: true,
                no_cheating_trusted: false,
                is_unsafe: false,
                impls_cannot_extend_spec: false,
                exec_assume_termination: false,
                assume_compatibility_with_trait_spec: false,
                exec_allows_no_decreases_clause: false,
                tracked_swap: false,
                tracked_take_option: false,
                create_open_invariant_credit: false,
                is_async: false,
                is_drop: false,
                has_trivial_clone: false,
                is_pin_new_unchecked: false,
            }),
            body: None,
            return_opaque_type_eqs: Arc::new(vec![]),
            extra_dependencies: vec![],
            hidden: Arc::new(vec![]),
        },
    )
}
