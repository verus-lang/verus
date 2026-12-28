use crate::context::Context;
use crate::rust_to_vir_adts::get_mid_variant_def_by_name;
use crate::rust_to_vir_base::mk_visibility;
use crate::rust_to_vir_func::FunctionOrConstInfo;
use crate::unsupported_err;
use rustc_hir::def::{CtorKind, CtorOf, DefKind, Res};
use rustc_middle::ty::{Ty, TyCtxt, TyKind, VariantDef};
use rustc_span::Span;
use rustc_span::def_id::DefId;
use std::collections::HashSet;
use std::sync::Arc;
use vir::ast::{
    BodyVisibility, Datatype, DatatypeTransparency, Dt, ExprX, FunX, Function, FunctionKind,
    FunctionX, Idents, ItemKind, Mode, Opaqueness, ParamX, Typ, TypX, Variant, VirErr,
};
use vir::ast_util::{air_unique_var, function_to_stub, ident_binder};
use vir::def::{RETURN_VALUE, Spanned};

pub(crate) struct ConstructorInfo {
    pub function_stub: vir::ast::FunctionStub,
    pub function_full: Function,
}

pub(crate) fn collect_constructor_functions<'tcx>(
    ctxt: &Context<'tcx>,
    vir: &vir::ast::KrateX,
    imported: &[vir::ast::Krate],
    infos: &mut Vec<FunctionOrConstInfo<'tcx>>,
    state: &mut crate::rust_to_vir::State,
) {
    let mut datatypes: HashSet<_> = imported
        .iter()
        .flat_map(|krate| krate.datatypes.iter().map(|d| d.x.name.clone()))
        .collect();

    for datatype in &vir.datatypes {
        // Leave duplicate datatype diagnostics to datatype well-formedness checking.
        if !datatypes.insert(datatype.x.name.clone()) {
            continue;
        }

        if datatype.x.mode != Mode::Exec
            || matches!(datatype.x.transparency, DatatypeTransparency::Never)
            || datatype.x.user_defined_invariant_fn.is_some()
        {
            continue;
        }

        let Dt::Path(path) = &datatype.x.name else { continue };
        let def_id = ctxt.name_def_id_map.borrow()[path];
        let adt = ctxt.tcx.adt_def(def_id);
        if adt.is_union() {
            continue;
        }

        let typ_params: Idents =
            Arc::new(datatype.x.typ_params.iter().map(|(name, _)| name.clone()).collect());
        let typ_args =
            typ_params.iter().map(|name| Arc::new(TypX::TypParam(name.clone()))).collect();
        let ret_typ =
            Arc::new(TypX::Datatype(datatype.x.name.clone(), Arc::new(typ_args), Arc::new(vec![])));

        for variant in datatype.x.variants.iter() {
            let rust_variant = get_mid_variant_def_by_name(ctxt, adt, &variant.name);
            let Some(ctor_id) = rust_variant.ctor_def_id() else { continue };
            if rust_variant.ctor_kind() != Some(CtorKind::Fn)
                || variant.fields.iter().any(|f| f.a.1 != Mode::Exec)
            {
                continue;
            }

            let function =
                make_constructor_function(ctxt, datatype, variant, ctor_id, &typ_params, &ret_typ);

            state.insert_fun_warn_config(ctxt, &function.x.name, def_id);
            infos.push(FunctionOrConstInfo::Constructor(ConstructorInfo {
                function_stub: function_to_stub(&function),
                function_full: function,
            }));
        }
    }
}

fn make_constructor_function(
    ctxt: &Context<'_>,
    datatype: &Datatype,
    variant: &Variant,
    ctor_id: DefId,
    typ_params: &Idents,
    ret_typ: &Typ,
) -> Function {
    let rust_span = ctxt.tcx.def_span(ctor_id);
    let span = &ctxt.spans.to_air_span(rust_span);
    let params: Vec<_> = variant
        .fields
        .iter()
        .enumerate()
        .map(|(i, field)| {
            ctxt.spanned_new(
                rust_span,
                ParamX {
                    name: air_unique_var(&format!("arg{i}")),
                    typ: field.a.0.clone(),
                    mode: Mode::Exec,
                    unwrapped_info: None,
                    user_mut: false,
                },
            )
        })
        .collect();

    let make_body = || {
        let fields = variant
            .fields
            .iter()
            .zip(params.iter())
            .map(|(field, param)| {
                let value = ctxt.spanned_typed_new_vir(
                    span,
                    &param.x.typ,
                    ExprX::Var(param.x.name.clone()),
                );
                ident_binder(&field.name, &value)
            })
            .collect();
        ctxt.spanned_typed_new_vir(
            span,
            ret_typ,
            ExprX::Ctor(datatype.x.name.clone(), variant.name.clone(), Arc::new(fields), None),
        )
    };
    let body = make_body();
    let returns = Some(make_body());

    let ret = ctxt.spanned_new(
        rust_span,
        ParamX {
            name: air_unique_var(RETURN_VALUE),
            typ: ret_typ.clone(),
            mode: Mode::Exec,
            unwrapped_info: None,
            user_mut: false,
        },
    );
    let name = Arc::new(FunX { path: ctxt.def_id_to_vir_path(ctor_id) });
    let visibility = mk_visibility(ctxt, ctor_id);
    Spanned::new(
        span.clone(),
        FunctionX {
            name,
            proxy: None,
            kind: FunctionKind::Static,
            body_visibility: BodyVisibility::Visibility(visibility.clone()),
            opaqueness: Opaqueness::Opaque,
            visibility,
            owning_module: datatype.x.owning_module.clone(),
            mode: Mode::Exec,
            typ_params: typ_params.clone(),
            typ_bounds: datatype.x.typ_bounds.clone(),
            params: Arc::new(params),
            outer_ret: ret.clone(),
            inner_ret: ret,
            require: Arc::new(vec![]),
            ensure: (Arc::new(vec![]), Arc::new(vec![])),
            returns,
            decrease: Arc::new(vec![]),
            decrease_when: None,
            decrease_by: None,
            fndef_axioms: None,
            mask_spec: Some(vir::ast::MaskSpec::InvariantOpens(span.clone(), Arc::new(vec![]))),
            atomic_update: None,
            unwind_spec: Some(vir::ast::UnwindSpec::NoUnwind),
            item_kind: ItemKind::Function,
            attrs: Default::default(),
            body: Some(body),
            return_opaque_type_eqs: Arc::new(vec![]),
            extra_dependencies: vec![],
            hidden: Arc::new(vec![]),
        },
    )
}

#[derive(PartialEq, Eq, Debug)]
pub(crate) enum AdtKind {
    Struct,
    Enum,
    Union,
}

#[derive(Debug)]
pub(crate) struct Ctor<'tcx> {
    pub adt_def_id: DefId,
    pub variant_def: &'tcx VariantDef,
    pub kind: AdtKind,
}

impl<'tcx> Ctor<'tcx> {
    pub(crate) fn variant_name(
        &self,
        tcx: TyCtxt<'tcx>,
        fields: &'tcx [rustc_hir::ExprField<'tcx>],
    ) -> vir::ast::Ident {
        match &self.kind {
            AdtKind::Union => {
                // For a union, rustc has one "variant" with all the fields, while our
                // VIR representation has one variant per field.
                // Use the name of the VIR variant (same as the field name).
                assert!(fields.len() == 1);
                air::ast_util::str_ident(fields[0].ident.as_str())
            }
            AdtKind::Struct | AdtKind::Enum => {
                air::ast_util::str_ident(&self.variant_def.ident(tcx).as_str())
            }
        }
    }
}

// Some notes about rustc's representation:
//
//  * Every ADT has some number of "variants". Structs and unions always 1 "variant".
//
//  * Every variant optionally has a "constructor kind". The ctor_kind() is one of:
//        None, Some(CtorKind::Fn) or Some(CtorKind::Const)
//
//  * For variants that have a CtorKind, there is a separate DefId for the constructor.
//
//  * Res object can resolve to either Constructors, Variants, or Types.
//
//  * When a constructor is used as an expression (ExprKind::Path) it will resolve to the
//    the DefId of the Constructor (the Res will be of DefKind::Ctor or Res::SelfCtor, i.e.,
//    something with Ctor in its name). This can only happen for any variant which has
//    a CtorKind and a Constructor DefId.
//
//  * However, for a *braces-style* constructor expression (ExprKind::Struct),
//    the Res resolves to a Variant (for enums) or to a Type (for structs and unions).
//    This can happen for _any_ variant, not just those that have a CtorKind.

/// Const and tuple-style (i.e., when the path appears in an expression position)
///
/// Returns struct/enum only, never union. Returns None if this is not a constructor.
///
/// Caller should check the CtorKind is correct for its context.
pub(crate) fn resolve_ctor<'tcx>(tcx: TyCtxt<'tcx>, res: Res) -> Option<(Ctor<'tcx>, CtorKind)> {
    match res {
        Res::Def(DefKind::Ctor(CtorOf::Struct, ctor_kind), ctor_did) => {
            let struct_did = tcx.parent(ctor_did);
            let adt_def = tcx.adt_def(struct_did);
            assert!(adt_def.is_struct());
            let variant_def = adt_def.non_enum_variant();
            assert!(variant_def.ctor_kind() == Some(ctor_kind));
            Some((Ctor { adt_def_id: struct_did, variant_def, kind: AdtKind::Struct }, ctor_kind))
        }
        Res::Def(DefKind::Ctor(CtorOf::Variant, ctor_kind), variant_ctor_did) => {
            let variant_did = tcx.parent(variant_ctor_did);
            let enum_did = tcx.parent(variant_did);
            let adt_def = tcx.adt_def(enum_did);
            assert!(adt_def.is_enum());
            let variant_def = adt_def.variant_with_ctor_id(variant_ctor_did);
            assert!(variant_def.ctor_kind() == Some(ctor_kind));
            Some((Ctor { adt_def_id: adt_def.did(), variant_def, kind: AdtKind::Enum }, ctor_kind))
        }
        Res::SelfCtor(impl_id) => {
            let self_ty = tcx.type_of(impl_id).skip_binder();
            let struct_did = match self_ty.kind() {
                TyKind::Adt(adt_def, _args) => adt_def.did(),
                _ => {
                    panic!("got unexpected Self type trying to resolve constructor")
                }
            };

            let adt_def = tcx.adt_def(struct_did);
            assert!(adt_def.is_struct());

            let variant_def = adt_def.non_enum_variant();

            assert!(variant_def.ctor_kind().is_some());

            Some((
                Ctor { adt_def_id: struct_did, variant_def, kind: AdtKind::Struct },
                variant_def.ctor_kind().unwrap(),
            ))
        }
        _ => None,
    }
}

/// Braces-style (i.e., when the path appears as an argument to ExprKind::Struct or PatKind::Struct)
pub(crate) fn resolve_braces_ctor<'tcx>(
    tcx: TyCtxt<'tcx>,
    res: Res,
    ty: Ty<'tcx>,
    allow_union: bool,
    span: Span,
) -> Result<Ctor<'tcx>, VirErr> {
    match ty.kind() {
        TyKind::Adt(adt_def, _args) => {
            if adt_def.is_struct() || adt_def.is_union() {
                if !allow_union && adt_def.is_union() {
                    unsupported_err!(span, "using a union here")
                }
                let kind = if adt_def.is_struct() { AdtKind::Struct } else { AdtKind::Union };
                return Ok(Ctor {
                    adt_def_id: adt_def.did(),
                    variant_def: adt_def.non_enum_variant(),
                    kind,
                });
            }
        }
        _ => {
            panic!("get_adt_res expected Adt type");
        }
    }

    // Must be an enum, so the only possibility is DefKind::Variant
    // (DefKind::Ctor only shows for resolve_ctor, don't have to handle it here)

    match res {
        Res::Def(DefKind::Variant, did) => {
            let enum_did = tcx.parent(did);
            let variant_def = tcx.adt_def(enum_did).variant_with_id(did);
            return Ok(Ctor { adt_def_id: enum_did, variant_def, kind: AdtKind::Enum });
        }
        _ => {
            crate::internal_err!(span, "unexpected Res trying to resolve struct constructor", res)
        }
    }
}
