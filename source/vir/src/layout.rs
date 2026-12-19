use crate::{
    ast::{Typ, TypDecoration, VirErr},
    ast_visitor::map_typ_visitor,
    messages::{Span, error},
};

/// Whether `size_of` and `align_of` facts for `typ` can be stated.
/// `allocator_pointers` also accepts `Box`, `Rc` and `Arc` with their allocator argument.
pub fn layout_of_typ_supported(
    typ: &Typ,
    span: &Span,
    allocator_pointers: bool,
) -> Result<(), VirErr> {
    let _ = map_typ_visitor(typ, &|typ| match &**typ {
        crate::ast::TypX::Bool
        | crate::ast::TypX::Int(_)
        | crate::ast::TypX::Float(_)
        | crate::ast::TypX::Datatype(_, _, _)
        | crate::ast::TypX::Decorate(
            TypDecoration::Ref
            | TypDecoration::Rc
            | TypDecoration::Arc
            | TypDecoration::Box
            | TypDecoration::Tracked
            | TypDecoration::Ghost
            | TypDecoration::Never,
            None,
            _,
        )
        | crate::ast::TypX::Boxed(_)
        | crate::ast::TypX::ConstInt(_)
        | crate::ast::TypX::ConstBool(_)
        | crate::ast::TypX::MutRef(_)
        | crate::ast::TypX::Primitive(_, _) => Ok(typ.clone()),

        crate::ast::TypX::Decorate(
            TypDecoration::Rc | TypDecoration::Arc | TypDecoration::Box,
            Some(_),
            _,
        ) if allocator_pointers => Ok(typ.clone()),

        crate::ast::TypX::SpecFn(_, _)
        | crate::ast::TypX::Real
        | crate::ast::TypX::AnonymousClosure(_, _, _, _)
        | crate::ast::TypX::Dyn(..)
        | crate::ast::TypX::FnDef(..)
        | crate::ast::TypX::Decorate(_, _, _)
        | crate::ast::TypX::TypParam(_)
        | crate::ast::TypX::Projection { .. }
        | crate::ast::TypX::PointeeMetadata(_)
        | crate::ast::TypX::Opaque { .. } => {
            return Err(error(span, "this type is not supported in global `size_of` / `align_of`"));
        }

        crate::ast::TypX::Air(_) | crate::ast::TypX::TypeId => {
            unreachable!()
        }
    })?;
    Ok(())
}
