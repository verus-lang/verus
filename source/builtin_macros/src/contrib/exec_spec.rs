use std::cell::RefCell;
use std::collections::HashMap;
use std::rc::Rc;

use proc_macro::TokenStream;
use proc_macro2::{Group, Span, TokenStream as TokenStream2, TokenTree};
use quote::{format_ident, quote, quote_spanned};
use verus_syn::parse::{Parse, ParseStream};
use verus_syn::spanned::Spanned;
use verus_syn::token::Comma;
use verus_syn::{
    Arm, AttrStyle, Attribute, BinOp, Block, Error, Expr, ExprBinary, ExprClosure, ExprIs,
    ExprIsNot, ExprMatches, ExprPath, Fields, FnArgKind, FnMode, GenericArgument, Ident, ImplItem,
    Index, Item, ItemEnum, ItemFn, ItemImpl, ItemStruct, Lit, MatchesOpExpr, MatchesOpToken,
    Member, Meta, Pat, PatType, Path, PathArguments, PathSegment, ReturnType, Signature, Stmt,
    Type, UnOp, Visibility, parse_macro_input,
};

/// Checks if the given path is of the form
/// `idents[0]::idents[1]::...::idents[n]`,
/// ignoring any path arguments.
fn is_path_eq(path: &Path, idents: &[&str]) -> bool {
    if path.segments.len() != idents.len() {
        return false;
    }
    for (seg, id) in path.segments.iter().zip(idents) {
        if seg.ident != id {
            return false;
        }
    }
    true
}

/// Gets the n-th (angle-bracket) argument as a type.
fn get_seg_type_arg(seg: &PathSegment, n: usize) -> Result<&Type, Error> {
    match &seg.arguments {
        PathArguments::AngleBracketed(args) if n < args.args.len() => {
            if let GenericArgument::Type(typ) = &args.args[n] {
                Ok(typ)
            } else {
                Err(Error::new_spanned(&args.args[n], "expected type argument"))
            }
        }
        _ => Err(Error::new_spanned(seg, "expected type argument")),
    }
}

/// A simple pattern is either a variable (`a`) or a typed variable (`a: T`).
fn get_simple_pat(pat: &Pat) -> Result<(&Ident, Option<Box<Type>>), Error> {
    if let Pat::Ident(pat_ident) = pat {
        return Ok((&pat_ident.ident, None));
    }
    if let Pat::Type(PatType { pat, ty, .. }) = pat {
        if let Pat::Ident(pat_ident) = pat.as_ref() {
            return Ok((&pat_ident.ident, Some(ty.clone())));
        }
    }

    Err(Error::new_spanned(pat, "expect a simple pattern (variable or typed variable)"))
}

/// Appends a `prefix` to the n-th segment of the path.
fn prefix_nth_segment(path: &Path, prefix: &str, n: usize) -> Result<Path, Error> {
    if n >= path.segments.len() {
        return Err(Error::new_spanned(path, "path too short"));
    }

    let seg = &path.segments[n];
    let mut new_path = path.clone();

    new_path.segments[n] = PathSegment {
        ident: Ident::new(&format!("{}{}", prefix, seg.ident), seg.ident.span()),
        arguments: seg.arguments.clone(),
    };

    Ok(new_path)
}

/// Custom parser for a list of items.
struct Items(Vec<Item>);

impl Parse for Items {
    fn parse(input: ParseStream) -> verus_syn::parse::Result<Items> {
        let mut items = Vec::new();
        while !input.is_empty() {
            items.push(input.parse()?);
        }
        Ok(Items(items))
    }
}

/// Custom parser for a comma-separated list of expressions.
struct Exprs(Vec<Expr>);

impl Parse for Exprs {
    fn parse(input: ParseStream) -> verus_syn::parse::Result<Exprs> {
        let mut exprs = Vec::new();
        while !input.is_empty() {
            exprs.push(input.parse()?);
            if input.peek(Comma) {
                input.parse::<Comma>()?;
            }
        }
        Ok(Exprs(exprs))
    }
}

#[derive(Clone, Copy, Debug)]
enum TypeKind {
    Owned,
    Ref,
}

/// Converts a spec type to exec type via `<T as ExecSpecType>::Exec`.
fn compile_type(typ: &Type, ctx: TypeKind) -> Result<TokenStream2, Error> {
    let vstd = crate::syntax::Vstd(Span::call_site());
    let span = typ.span();
    match typ {
        // Treat Seq<T> and other vstd types as a special case since
        // we don't implement ExecSpecType for it
        Type::Path(type_path) => {
            #[allow(clippy::cmp_owned)] // There is no other way to compare an Ident
            if type_path.path.segments.len() == 1 {
                if type_path.path.segments[0].ident.to_string() == "Seq" {
                    let type_arg = get_seg_type_arg(&type_path.path.segments[0], 0)?;
                    let param = compile_type(type_arg, TypeKind::Owned)?;
                    return match ctx {
                        TypeKind::Owned => Ok(quote_spanned! { span => ::std::vec::Vec<#param> }),
                        TypeKind::Ref => Ok(quote_spanned! { span => &[#param] }),
                    };
                } else if type_path.path.segments[0].ident.to_string() == "Multiset" {
                    // todo:
                    // impl ExecSpecType for Multiset to avoid this special case
                    let type_arg = get_seg_type_arg(&type_path.path.segments[0], 0)?;
                    let param = compile_type(type_arg, TypeKind::Owned)?;
                    return match ctx {
                        TypeKind::Owned => Ok(
                            quote_spanned! { span => #vstd::contrib::exec_spec::ExecMultiset<#param> },
                        ),
                        TypeKind::Ref => Ok(
                            quote_spanned! { span => &#vstd::contrib::exec_spec::ExecMultiset<#param> },
                        ),
                    };
                } else if type_path.path.segments[0].ident.to_string() == "MemContents" {
                    let type_arg = get_seg_type_arg(&type_path.path.segments[0], 0)?;
                    let param = compile_type(type_arg, TypeKind::Owned)?;
                    return match ctx {
                        TypeKind::Owned => Ok(
                            quote_spanned! { span => #vstd::contrib::exec_spec::ExecMemContents<#param> },
                        ),
                        TypeKind::Ref => Ok(
                            quote_spanned! { span => &#vstd::contrib::exec_spec::ExecMemContents<#param> },
                        ),
                    };
                } else if type_path.path.segments[0].ident.to_string() == "Map" {
                    // todo:
                    // impl ExecSpecType for Map to avoid this special case
                    let key_type_arg = get_seg_type_arg(&type_path.path.segments[0], 0)?;
                    let key_param = compile_type(key_type_arg, TypeKind::Owned)?;
                    let val_type_arg = get_seg_type_arg(&type_path.path.segments[0], 1)?;
                    let val_param = compile_type(val_type_arg, TypeKind::Owned)?;
                    return match ctx {
                        TypeKind::Owned => Ok(
                            quote_spanned! { span => ::std::collections::HashMap<#key_param, #val_param> },
                        ),
                        TypeKind::Ref => Ok(
                            quote_spanned! { span => &::std::collections::HashMap<#key_param, #val_param> },
                        ),
                    };
                } else if type_path.path.segments[0].ident.to_string() == "Set" {
                    // todo:
                    // impl ExecSpecType for Map to avoid this special case
                    let key_type_arg = get_seg_type_arg(&type_path.path.segments[0], 0)?;
                    let key_param = compile_type(key_type_arg, TypeKind::Owned)?;
                    return match ctx {
                        TypeKind::Owned => {
                            Ok(quote_spanned! { span => ::std::collections::HashSet<#key_param> })
                        }
                        TypeKind::Ref => {
                            Ok(quote_spanned! { span => &::std::collections::HashSet<#key_param> })
                        }
                    };
                } else if type_path.path.segments[0].ident.to_string() == "Option" {
                    // TODO: implement ExecSpecType for Option<T> so that
                    // we don't need this special case
                    let type_arg = get_seg_type_arg(&type_path.path.segments[0], 0)?;
                    let param = compile_type(type_arg, TypeKind::Owned)?;
                    return match ctx {
                        TypeKind::Owned => {
                            Ok(quote_spanned! { span => ::core::option::Option<#param> })
                        }
                        TypeKind::Ref => {
                            Ok(quote_spanned! { span => &::core::option::Option<#param> })
                        }
                    };
                } else if type_path.path.segments[0].ident.to_string() == "Result" {
                    // TODO: implement ExecSpecType for Result<T, E> so that
                    // we don't need this special case
                    let t_arg = get_seg_type_arg(&type_path.path.segments[0], 0)?;
                    let e_arg = get_seg_type_arg(&type_path.path.segments[0], 1)?;
                    let t_param = compile_type(t_arg, TypeKind::Owned)?;
                    let e_param = compile_type(e_arg, TypeKind::Owned)?;
                    return match ctx {
                        TypeKind::Owned => Ok(
                            quote_spanned! { span => ::core::result::Result<#t_param, #e_param> },
                        ),
                        TypeKind::Ref => Ok(
                            quote_spanned! { span => &::core::result::Result<#t_param, #e_param> },
                        ),
                    };
                // Special cases for common types to throw more informative errors
                } else if type_path.path.segments[0].ident.to_string() == "Vec"
                    || type_path.path.segments[0].ident.to_string() == "HashMap"
                    || type_path.path.segments[0].ident.to_string() == "HashSet"
                    || type_path.path.segments[0].ident.to_string() == "ExecMultiset"
                    || type_path.path.segments[0].ident.to_string() == "String"
                    || type_path.path.segments[0].ident.to_string() == "str"
                    || type_path.path.segments[0].ident.to_string() == "nat"
                    || type_path.path.segments[0].ident.to_string() == "int"
                    || type_path.path.segments[0].ident.to_string() == "real"
                {
                    return Err(Error::new_spanned(
                        &typ,
                        "Type cannot be compiled from spec code to exec code. Hint: supported types are primitive integers (uN, usize, iN, isize), bool, char, SpecString (for strings), Seq, Multiset, Map, Set.",
                    ));
                }
            }
        }

        // Treat tuples as special case since we
        // can't enumerate all possible impls for them
        Type::Tuple(type_tuple) => {
            let types = type_tuple
                .elems
                .iter()
                .map(|ty| compile_type(ty, TypeKind::Owned))
                .collect::<Result<Vec<_>, Error>>()?;
            return match ctx {
                TypeKind::Owned => Ok(quote_spanned! { span => (#(#types,)*) }),
                TypeKind::Ref => Ok(quote_spanned! { span => &(#(#types,)*) }),
            };
        }

        _ => {}
    }

    // Otherwise we assume that the type has
    // ExecSpecType implemented
    Ok(match ctx {
        TypeKind::Owned => {
            quote_spanned! { span => <#typ as #vstd::contrib::exec_spec::ExecSpecType>::ExecOwnedType }
        }
        TypeKind::Ref => {
            quote_spanned! { span => <#typ as #vstd::contrib::exec_spec::ExecSpecType>::ExecRefType<'_> }
        }
    })
}

// Rejects `tracked` items
fn reject_tracked_data_mode(mode: &verus_syn::DataMode) -> Result<(), Error> {
    if let verus_syn::DataMode::Tracked(mode_tracked) = mode {
        return Err(Error::new_spanned(
            &mode_tracked.tracked_token,
            "`tracked` datatypes are not supported in exec_spec: a permission type has \
             no executable mirror, as its fields are ghost state.",
        ));
    }
    Ok(())
}

/// Rejects explicit `tracked`/`ghost` markers on individual fields, which
/// `compile_struct`/`compile_enum` would otherwise silently mirror into
/// the `Exec*` type.
fn reject_field_mode_markers<'a>(
    fields: impl IntoIterator<Item = &'a verus_syn::Field>,
) -> Result<(), Error> {
    for field in fields {
        match &field.mode {
            verus_syn::DataMode::Tracked(mode_tracked) => {
                return Err(Error::new_spanned(
                    &mode_tracked.tracked_token,
                    "`tracked` fields are not supported in exec_spec: permission-typed \
                     state has no executable mirror.",
                ));
            }
            verus_syn::DataMode::Ghost(mode_ghost) => {
                return Err(Error::new_spanned(
                    &mode_ghost.ghost_token,
                    "explicit `ghost` field markers are not supported in exec_spec.",
                ));
            }
            _ => {}
        }
    }
    Ok(())
}

/// Generates a verified `PartialEq`, `PartialEqSpecImpl`, and `ObeysDeepEq` impls for an exec type.
fn compile_partial_eq(exec_name: &Ident, eq_body: TokenStream2) -> TokenStream2 {
    let vstd = crate::syntax::Vstd(Span::call_site());
    let span = exec_name.span();
    quote_spanned! { span =>
        impl ::core::cmp::PartialEq for #exec_name {
            #[allow(unreachable_patterns)] // false branch may be unreachable if enum has only one variant
            fn eq(&self, other: &Self) -> bool {
                let this = self;
                #eq_body
            }
        }

        #[cfg(verus_keep_ghost)]
        impl #vstd::std_specs::cmp::PartialEqSpecImpl for #exec_name {
            open spec fn obeys_eq_spec() -> bool {
                true
            }

            open spec fn eq_spec(&self, other: &Self) -> bool {
                #vstd::view::DeepView::deep_view(self) == #vstd::view::DeepView::deep_view(other)
            }
        }

        impl #vstd::contrib::exec_spec::ObeysDeepEq for #exec_name {
            proof fn lemma_obeys_deep_eq() {
                reveal(#vstd::laws_eq::obeys_deep_eq);
            }
        }
    }
}

/// The compiled types of the given fields, one per field, in order.
///
/// Deliberately not deduplicated: two types can print the same and still be different
/// (e.g., `$crate::S` passed in from different crates, or def-site hygiene), and dropping
/// one would leave a field's type out of the bounds and the premises of the key-model
/// axiom in `compile_exec_spec_key`. Repeated bounds, premises and lemma calls are harmless.
fn compile_field_types<'a>(
    fields: impl Iterator<Item = &'a verus_syn::Field>,
) -> Result<Vec<TokenStream2>, Error> {
    fields.map(|field| compile_type(&field.ty, TypeKind::Owned)).collect()
}

/// Generates the `ExecSpecKey` impl for an exec type, so that it can be used as a
/// key of the hash tables implementing `Set`, `Map` and `Multiset`.
///
/// The exec type derives `Hash` (over every field) and has a generated `==` that
/// compares every field by deep view. So equal values hash identically whenever
/// every field type obeys the key model (equal fields hash identically) *and* obeys
/// deep equality (fields with equal deep views are equal). Both premises are needed:
/// with only the first, a field type with a lossy deep view gives values that are
/// `==` but hash differently. Verus can't see this because it doesn't reason about
/// derived `Hash`, so it is assumed (with `admit`). This is why `--no-cheating`
/// rejects the output of `exec_spec_verified!`.
///
/// The assumption is about unverified generated code (derived `Hash` and `Eq`, and the
/// `external` `Clone` impl from `compile_clone`), which is expanded in the user's scope.
/// So that code must not depend on names the user can redirect: it uses absolute paths
/// (`::core::...`, `Vstd` for vstd) and calls trait methods by path, never method syntax,
/// which would prefer an inherent method of the same name.
///
/// The impl only applies when every field type is `ExecSpecKey`.
/// The bounds are under a dummy binder (`for<'a>`) so that rustc
/// doesn't reject the impl when one of them is unsatisfiable.
fn compile_exec_spec_key(exec_name: &Ident, field_types: &[TokenStream2]) -> TokenStream2 {
    let vstd = crate::syntax::Vstd(Span::call_site());
    let span = exec_name.span();
    let axiom_name = format_ident!("axiom_{}_obeys_key_model", exec_name);
    quote_spanned! { span =>
        // Not marked `#[verus::trusted]`, so `--no-cheating` rejects it.
        // A `proof fn` with `admit()` rather than an `axiom fn`: a body-less proof fn that
        // mentions `obeys_deep_eq::<#exec_name>` makes the generated `PartialEq::eq` of
        // `#exec_name` fail to verify (a Verus issue).
        #[allow(non_snake_case)]
        #[doc(hidden)]
        proof fn #axiom_name()
            requires
                #(#vstd::std_specs::hash::obeys_key_model::<#field_types>(),)*
                #(#vstd::laws_eq::obeys_deep_eq::<#field_types>(),)*
            ensures
                #vstd::std_specs::hash::obeys_key_model::<#exec_name>(),
        {
            admit();
        }

        impl #vstd::contrib::exec_spec::ExecSpecKey for #exec_name
        where
            #(for<'a> #field_types: #vstd::contrib::exec_spec::ExecSpecKey,)*
        {
            proof fn lemma_obeys_key_model() {
                #(<#field_types as #vstd::contrib::exec_spec::ExecSpecKey>::lemma_obeys_key_model();)*
                #(<#field_types as #vstd::contrib::exec_spec::ObeysDeepEq>::lemma_obeys_deep_eq();)*
                #axiom_name();
            }
        }
    }
}

/// Generates the `Clone` impl for an exec type, cloning field by field.
///
/// `obeys_key_model` (assumed by `compile_exec_spec_key`) requires that cloning a key
/// yields an identical, equal copy; e.g., `HashMap::clone` clones keys without rehashing.
/// Generating the impl keeps users from writing a `Clone` impl that breaks this.
/// As in `compile_exec_spec_key`, the bounds are under a dummy binder (`for<'a>`) so that
/// rustc doesn't reject the impl when a field type isn't `Clone`.
/// The impl is `external`, since Verus doesn't support rustc's built-in `Clone` impls
/// (e.g., for tuples); it is plain field-wise cloning, as `#[derive(Clone)]` would generate.
fn compile_clone(
    exec_name: &Ident,
    field_types: &[TokenStream2],
    body: TokenStream2,
) -> TokenStream2 {
    let span = exec_name.span();
    quote_spanned! { span =>
        #[verifier::external]
        impl ::core::clone::Clone for #exec_name
        where
            #(for<'a> #field_types: ::core::clone::Clone,)*
        {
            fn clone(&self) -> Self {
                #body
            }
        }
    }
}

/// Fully qualified path of `Clone::clone`, used for field-wise cloning, so that an
/// inherent `clone` method on a field type can't shadow it (that would break the
/// `obeys_key_model` assumption in `compile_exec_spec_key`).
fn clone_fn_path(span: Span) -> TokenStream2 {
    quote_spanned! { span => ::core::clone::Clone::clone }
}

/// Fully qualified path of `DeepViewClone::deep_clone`, so that an inherent `deep_clone`
/// method on a field type isn't called instead.
fn deep_clone_fn_path(span: Span) -> TokenStream2 {
    let vstd = crate::syntax::Vstd(Span::call_site());
    quote_spanned! { span => #vstd::contrib::exec_spec::DeepViewClone::deep_clone }
}

/// Compiles a struct item.
fn compile_struct(item_struct: &ItemStruct) -> Result<TokenStream2, Error> {
    let vstd = crate::syntax::Vstd(Span::call_site());
    // note: types of struct fields are effectively constrained to those whose compiled types impl DeepView, DeepViewClone, and ObeysDeepEq.
    reject_tracked_data_mode(&item_struct.mode)?;
    reject_field_mode_markers(item_struct.fields.iter())?;
    if !item_struct.generics.params.is_empty() {
        return Err(Error::new_spanned(&item_struct.generics, "generics not supported"));
    }

    let spec_name = &item_struct.ident;
    let exec_name: Ident = Ident::new(&format!("Exec{}", item_struct.ident), item_struct.span());

    // Generate the fields
    let exec_fields = match &item_struct.fields {
        Fields::Named(fields_named) => {
            let span = fields_named.span();
            let fields = fields_named
                .named
                .iter()
                .map(|field| {
                    let vis = &field.vis;
                    let field_name = field.ident.as_ref().unwrap();
                    let field_type = compile_type(&field.ty, TypeKind::Owned)?;
                    let span = field.span();
                    Ok(quote_spanned! { span => #vis #field_name: #field_type })
                })
                .collect::<Result<Vec<_>, Error>>()?;

            quote_spanned! { span => { #(#fields,)* } }
        }
        Fields::Unnamed(fields_unnamed) => {
            let span = fields_unnamed.span();
            let fields = fields_unnamed
                .unnamed
                .iter()
                .map(|field| {
                    let vis = &field.vis;
                    let field_type = compile_type(&field.ty, TypeKind::Owned)?;
                    let span = field.span();
                    Ok(quote_spanned! { span => #vis #field_type })
                })
                .collect::<Result<Vec<_>, Error>>()?;

            quote_spanned! { span => ( #(#fields,)* ) ; }
        }
        Fields::Unit => {
            let span = item_struct.span();
            quote_spanned! { span => ; }
        }
    };

    // Generate the body of fn view
    let view_body = match &item_struct.fields {
        Fields::Named(fields_named) => {
            let span = fields_named.span();
            let field_views = fields_named.named.iter().map(|field| {
                let field_name = &field.ident;
                let span = field.span();
                quote_spanned! { span => #field_name: #vstd::view::DeepView::deep_view(&self.#field_name) }
            });

            quote_spanned! { span => #spec_name { #(#field_views,)* } }
        }
        Fields::Unnamed(fields_unnamed) => {
            let span = fields_unnamed.span();
            let field_views = fields_unnamed.unnamed.iter().enumerate().map(|(i, field)| {
                let i = Index::from(i);
                let span = field.span();
                quote_spanned! { span => #vstd::view::DeepView::deep_view(&self.#i) }
            });

            quote_spanned! { span => #spec_name(#(#field_views,)*) }
        }
        Fields::Unit => {
            let span = item_struct.span();
            quote_spanned! { span => #spec_name }
        }
    };

    // Generate the body of the DeepViewClone (`deep_clone`) and Clone (`clone`) impls
    let clone_body = |clone_fn: TokenStream2| match &item_struct.fields {
        Fields::Named(fields_named) => {
            let span = fields_named.span();
            let field_views = fields_named.named.iter().map(|field| {
                let field_name = &field.ident;
                let span = field.span();
                quote_spanned! { span => #field_name: #clone_fn(&self.#field_name) }
            });

            quote_spanned! { span => #exec_name { #(#field_views,)* } }
        }
        Fields::Unnamed(fields_unnamed) => {
            let span = fields_unnamed.span();
            let field_views = fields_unnamed.unnamed.iter().enumerate().map(|(i, field)| {
                let i = Index::from(i);
                let span = field.span();
                quote_spanned! { span => #clone_fn(&self.#i) }
            });

            quote_spanned! { span => #exec_name(#(#field_views,)*) }
        }
        Fields::Unit => {
            let span = item_struct.span();
            quote_spanned! { span => #exec_name }
        }
    };

    // Generate body of the PartialEq impl
    let eq_body = match &item_struct.fields {
        Fields::Named(fields_named) => {
            let span = fields_named.span();
            let field_eq = fields_named.named.iter().map(|field| {
                let field_name = &field.ident;
                let field_type = compile_type(&field.ty, TypeKind::Ref)?;
                let span = field.span();
                Ok(quote_spanned! { span => #vstd::contrib::exec_spec::deep_eq::<#field_type>(#vstd::contrib::exec_spec::ToRef::<#field_type>::get_ref(&this.#field_name), #vstd::contrib::exec_spec::ToRef::<#field_type>::get_ref(&other.#field_name)) })
            }).collect::<Result<Vec<_>, Error>>()?;

            quote_spanned! { span => #(#field_eq)&&* }
        }
        Fields::Unnamed(fields_unnamed) => {
            let span = fields_unnamed.span();
            let field_eq = fields_unnamed.unnamed.iter().enumerate().map(|(i, field)| {
                let i = Index::from(i);
                let field_type = compile_type(&field.ty, TypeKind::Ref)?;
                let span = field.span();
                Ok(quote_spanned! { span => #vstd::contrib::exec_spec::deep_eq::<#field_type>(#vstd::contrib::exec_spec::ToRef::<#field_type>::get_ref(&this.#i), #vstd::contrib::exec_spec::ToRef::<#field_type>::get_ref(&other.#i)) })
            }).collect::<Result<Vec<_>, Error>>()?;

            quote_spanned! { span => #(#field_eq)&&* }
        }
        Fields::Unit => {
            let span = item_struct.span();
            quote_spanned! { span => true }
        }
    };

    let vis = &item_struct.vis;

    // Only open the view if the struct and all fields are public
    let span = item_struct.vis.span();
    let open_or_close = if let Visibility::Public(..) = item_struct.vis {
        if item_struct
            .fields
            .iter()
            .all(|field| if let Visibility::Public(..) = field.vis { true } else { false })
        {
            quote_spanned! { span => open }
        } else {
            quote_spanned! { span => closed }
        }
    } else {
        quote_spanned! { span => closed }
    };

    let partial_eq = compile_partial_eq(&exec_name, eq_body);

    let field_types = compile_field_types(item_struct.fields.iter())?;
    let clone =
        compile_clone(&exec_name, &field_types, clone_body(clone_fn_path(item_struct.span())));
    let deep_clone_body = clone_body(deep_clone_fn_path(item_struct.span()));
    let exec_spec_key = compile_exec_spec_key(&exec_name, &field_types);

    let span = item_struct.span();
    Ok(quote_spanned! { span =>
        #[verifier::ext_equal]
        #item_struct

        #[derive(::core::cmp::Eq, ::core::hash::Hash)]
        #vis struct #exec_name #exec_fields

        impl #vstd::contrib::exec_spec::ExecSpecType for #spec_name {
            type ExecOwnedType = #exec_name;
            type ExecRefType<'a> = &'a #exec_name;
        }

        impl<'a> #vstd::contrib::exec_spec::ToRef<&'a #exec_name> for &'a #exec_name {
            fn get_ref(self) -> &'a #exec_name {
                self
            }
        }

        impl<'a> #vstd::contrib::exec_spec::ToOwned<#exec_name> for &'a #exec_name {
            fn get_owned(self) -> #exec_name {
                #vstd::contrib::exec_spec::DeepViewClone::deep_clone(self)
            }
        }

        impl #vstd::view::DeepView for #exec_name {
            type V = #spec_name;

            #open_or_close
            spec fn deep_view(&self) -> #spec_name {
                #view_body
            }
        }

        impl #vstd::contrib::exec_spec::DeepViewClone for #exec_name {
            fn deep_clone(&self) -> Self {
                #deep_clone_body
            }
        }

        #clone

        #partial_eq

        #exec_spec_key
    })
}

/// Compiles an enum item.
fn compile_enum(item_enum: &ItemEnum) -> Result<TokenStream2, Error> {
    let vstd = crate::syntax::Vstd(Span::call_site());
    reject_tracked_data_mode(&item_enum.mode)?;
    reject_field_mode_markers(item_enum.variants.iter().flat_map(|v| v.fields.iter()))?;
    if !item_enum.generics.params.is_empty() {
        return Err(Error::new_spanned(&item_enum.generics, "generics not supported"));
    }

    let spec_name = &item_enum.ident;
    let exec_name: Ident = Ident::new(&format!("Exec{}", item_enum.ident), item_enum.span());

    // Compile the type of each variant
    let exec_variants = item_enum
        .variants
        .iter()
        .map(|variant| {
            let name = &variant.ident;

            // Keep explicit discriminants so that `e as T` agrees
            // between the spec enum and the exec enum
            let discriminant = variant.discriminant.as_ref().map(|(eq, expr)| quote! { #eq #expr });

            Ok(match &variant.fields {
                Fields::Named(fields_named) => {
                    let span = fields_named.span();
                    let fields = fields_named
                        .named
                        .iter()
                        .map(|field| {
                            let field_name = field.ident.as_ref().unwrap();
                            let typ = compile_type(&field.ty, TypeKind::Owned)?;
                            let span = field.span();
                            Ok(quote_spanned! { span => #field_name: #typ })
                        })
                        .collect::<Result<Vec<_>, Error>>()?;

                    quote_spanned! { span =>
                        #name {
                            #(#fields,)*
                        } #discriminant
                    }
                }
                Fields::Unnamed(fields_unnamed) => {
                    let fields = fields_unnamed
                        .unnamed
                        .iter()
                        .map(|field| compile_type(&field.ty, TypeKind::Owned))
                        .collect::<Result<Vec<_>, Error>>()?;
                    let span = fields_unnamed.span();
                    quote_spanned! { span =>
                        #name(#(#fields,)*) #discriminant
                    }
                }
                Fields::Unit => {
                    let span = variant.span();
                    quote_spanned! { span => #name #discriminant }
                }
            })
        })
        .collect::<Result<Vec<_>, Error>>()?;

    // The representation determines the discriminant type, so it must match too
    let repr_attrs = item_enum.attrs.iter().filter(|attr| attr.path().is_ident("repr"));

    // Match arms in the DeepView implementation
    let deep_view_variant_arms = item_enum.variants.iter()
        .map(|variant| {
            let variant_name = &variant.ident;

            // Generate match arms for each variant
            match &variant.fields {
                Fields::Named(fields_named) => {
                    let span = fields_named.span();
                    let field_names = fields_named.named.iter().map(|field| &field.ident);
                    let field_views = fields_named.named.iter().map(|field| {
                        let field_name = &field.ident;
                        let span = field.span();
                        quote_spanned! { span => #field_name: #vstd::view::DeepView::deep_view(#field_name) }
                    });

                    quote_spanned! { span => #exec_name::#variant_name { #(#field_names,)* } => #spec_name::#variant_name { #(#field_views,)* } }
                }
                Fields::Unnamed(fields_unnamed) => {
                    let span = fields_unnamed.span();
                    let field_names = fields_unnamed.unnamed.iter()
                        .enumerate()
                        .map(|(i, field)| Ident::new(&format!("f{}", i), field.span()))
                        .collect::<Vec<_>>();

                    let field_views = fields_unnamed.unnamed.iter().enumerate().map(|(i, field)| {
                        let field_name = &field_names[i];
                        let span = field.span();
                        quote_spanned! { span => #vstd::view::DeepView::deep_view(#field_name) }
                    });

                    quote_spanned! { span => #exec_name::#variant_name(#(#field_names,)*) => #spec_name::#variant_name(#(#field_views,)*) }
                }
                Fields::Unit => {
                    let span = variant.span();
                    quote_spanned! { span =>
                        #exec_name::#variant_name => #spec_name::#variant_name
                    }
                }
            }
        });

    // Match arms in the DeepViewClone (`deep_clone`) and Clone (`clone`) implementations
    let clone_variant_arms = |clone_fn: TokenStream2| {
        item_enum.variants.iter()
        .map(|variant| {
            let variant_name = &variant.ident;

            // Generate match arms for each variant
            match &variant.fields {
                Fields::Named(fields_named) => {
                    let span = fields_named.span();
                    let field_names = fields_named.named.iter().map(|field| &field.ident);
                    let field_views = fields_named.named.iter().map(|field| {
                        let field_name = &field.ident;
                        let span = field.span();
                        quote_spanned! { span => #field_name: #clone_fn(#field_name) }
                    });

                    quote_spanned! { span => #exec_name::#variant_name { #(#field_names,)* } => #exec_name::#variant_name { #(#field_views,)* } }
                }
                Fields::Unnamed(fields_unnamed) => {
                    let span = fields_unnamed.span();
                    let field_names = fields_unnamed.unnamed.iter()
                        .enumerate()
                        .map(|(i, field)| Ident::new(&format!("f{}", i), field.span()))
                        .collect::<Vec<_>>();

                    let field_views = fields_unnamed.unnamed.iter().enumerate().map(|(i, field)| {
                        let field_name = &field_names[i];
                        let span = field.span();
                        quote_spanned! { span => #clone_fn(#field_name) }
                    });

                    quote_spanned! { span => #exec_name::#variant_name(#(#field_names,)*) => #exec_name::#variant_name(#(#field_views,)*) }
                }
                Fields::Unit => {
                    let span = variant.span();
                    quote_spanned! { span =>
                        #exec_name::#variant_name => #exec_name::#variant_name
                    }
                }
            }
        }).collect::<Vec<_>>()
    };

    // Match arms in the PartialEq implementation
    let eq_variant_arms = item_enum.variants.iter()
        .map(|variant| {
            let variant_name = &variant.ident;

            // Generate match arms for each variant
            match &variant.fields {
                Fields::Named(fields_named) => {
                    let span = fields_named.span();
                    let field_names_this = fields_named.named.iter()
                        .enumerate()
                        .map(|(i, field)| Ident::new(&format!("this_{}", i), field.span()))
                        .collect::<Vec<_>>();
                    let field_names_other = fields_named.named.iter()
                        .enumerate()
                        .map(|(i, field)| Ident::new(&format!("other_{}", i), field.span()))
                        .collect::<Vec<_>>();
                    let field_eqs = fields_named.named.iter().enumerate().map(|(i, field)| {
                        let field_name_this = &field_names_this[i];
                        let field_name_other = &field_names_other[i];
                        let field_type = compile_type(&field.ty, TypeKind::Ref)?;
                        let span = field.span();
                        Ok(quote_spanned! { span => #vstd::contrib::exec_spec::deep_eq::<#field_type>(#vstd::contrib::exec_spec::ToRef::<#field_type>::get_ref(#field_name_this), #vstd::contrib::exec_spec::ToRef::<#field_type>::get_ref(#field_name_other)) })
                    }).collect::<Result<Vec<_>, Error>>()?;

                    let field_matches_this = fields_named.named.iter().enumerate().map(|(i, field)| {
                        let field_name_this = &field_names_this[i];
                        let ident = &field.ident;
                        let span = field.span();
                        quote_spanned! { span => #ident: #field_name_this }
                    });
                    let field_matches_other = fields_named.named.iter().enumerate().map(|(i, field)| {
                        let field_name_other = &field_names_other[i];
                        let ident = &field.ident;
                        let span = field.span();
                        quote_spanned! { span => #ident: #field_name_other }
                    });

                    Ok(quote_spanned! { span => (#exec_name::#variant_name { #(#field_matches_this,)* }, #exec_name::#variant_name { #(#field_matches_other,)* }) => #(#field_eqs)&&* })
                }
                Fields::Unnamed(fields_unnamed) => {
                    let span = fields_unnamed.span();
                    let field_names_this = fields_unnamed.unnamed.iter()
                        .enumerate()
                        .map(|(i, field)| Ident::new(&format!("this_{}", i), field.span()))
                        .collect::<Vec<_>>();
                    let field_names_other = fields_unnamed.unnamed.iter()
                        .enumerate()
                        .map(|(i, field)| Ident::new(&format!("other_{}", i), field.span()))
                        .collect::<Vec<_>>();
                    let field_eqs: Vec<_> = fields_unnamed.unnamed.iter().enumerate().map(|(i, field)| {
                        let field_name_this = &field_names_this[i];
                        let field_name_other = &field_names_other[i];
                        let field_type = compile_type(&field.ty, TypeKind::Ref)?;
                        let span = field.span();
                        Ok(quote_spanned! { span => #vstd::contrib::exec_spec::deep_eq::<#field_type>(#vstd::contrib::exec_spec::ToRef::<#field_type>::get_ref(#field_name_this), #vstd::contrib::exec_spec::ToRef::<#field_type>::get_ref(#field_name_other)) })
                    }).collect::<Result<Vec<_>, Error>>()?;

                    Ok(quote_spanned! { span => (#exec_name::#variant_name ( #(#field_names_this,)* ), #exec_name::#variant_name ( #(#field_names_other,)* )) => #(#field_eqs)&&* })
                }
                Fields::Unit => {
                    let span = variant.span();
                    Ok(quote_spanned! { span =>
                        (#exec_name::#variant_name { .. }, #exec_name::#variant_name { .. }) => true
                    })
                }
            }
        }).collect::<Result<Vec<_>, Error>>()?;

    let vis = &item_enum.vis;

    // Generate `exec_is_<Variant>(&self) -> bool` predicates on the Exec
    // enum, used to compile the `e is Variant` spec pattern.
    let is_variant_methods = item_enum
        .variants
        .iter()
        .map(|variant| {
            let variant_name = &variant.ident;
            let method_name = Ident::new(&format!("exec_is_{}", variant_name), variant_name.span());
            // create an exec match statement between named fields
            let pat = match &variant.fields {
                Fields::Named(_) => quote! { #exec_name::#variant_name { .. } },
                Fields::Unnamed(_) => quote! { #exec_name::#variant_name (..) },
                Fields::Unit => quote! { #exec_name::#variant_name },
            };
            let span = variant.span();

            // each method's visibility tracks the enum's visibility, ensuring
            // the method is not any more visible than the spec enum itself
            quote_spanned! { span =>
                #[allow(unreachable_patterns)]
                #[allow(non_snake_case)]
                #vis fn #method_name(&self) -> (res: bool)
                    ensures res == matches!(#vstd::view::DeepView::deep_view(self), #spec_name::#variant_name { .. })
                {
                    match self {
                        # pat => true,
                        _ => false,
                    }
                }
            }
        })
        .collect::<Vec<_>>();

    // collect all arrow fields
    let mut arrow_fields: Vec<(&Ident, String, TokenStream2, &verus_syn::Field)> = Vec::new();
    for variant in &item_enum.variants {
        let variant_name = &variant.ident;
        match &variant.fields {
            // struct-style variant fields (e.g., `Variant { x, .. }`)
            Fields::Named(fields_named) => {
                for field in &fields_named.named {
                    let field_name = field.ident.as_ref().unwrap();
                    let pat = quote! { #exec_name::#variant_name { #field_name: __v, .. } };
                    arrow_fields.push((variant_name, field_name.to_string(), pat, field));
                }
            }
            // Tuple-style variant fields (e.g., `Variant(_, x, ..)`)
            Fields::Unnamed(fields_unnamed) => {
                for (i, field) in fields_unnamed.unnamed.iter().enumerate() {
                    let wild = (0..i).map(|_| quote! { _ });
                    let pat = quote! { #exec_name::#variant_name(#(#wild,)* __v, ..) };
                    arrow_fields.push((variant_name, i.to_string(), pat, field));
                }
            }
            Fields::Unit => {}
        }
    }

    let arrow_method = |member: String,
                        field: &verus_syn::Field,
                        cases: Vec<(&Ident, &TokenStream2)>|
     -> Result<TokenStream2, Error> {
        let method_name = Ident::new(&format!("exec_arrow_{}", member), field.span());
        let spec_method = Ident::new(&format!("arrow_{}", member), field.span());
        let typ = compile_type(&field.ty, TypeKind::Owned)?;
        let variant_names = cases.iter().map(|(v, _)| *v);
        let pats = cases.iter().map(|(_, p)| *p);
        let span = field.span();
        Ok(quote_spanned! { span =>
            #[allow(unreachable_patterns)]
            #[allow(non_snake_case)]
            #vis fn #method_name(&self) -> (res: &#typ)
                requires #(matches!(#vstd::view::DeepView::deep_view(self), #spec_name::#variant_names { .. }))||*
                ensures #vstd::view::DeepView::deep_view(res) == #vstd::view::DeepView::deep_view(self).#spec_method()
            {
                match self {
                    #(#pats)|* => __v,
                    _ => #vstd::pervasive::unreached(),
                }
            }
        })
    };

    // collect all arrow methods
    let mut arrow_methods = Vec::new();
    for (variant_name, member, pat, field) in &arrow_fields {
        arrow_methods.push(arrow_method(
            format!("{}_{}", variant_name, member),
            field,
            vec![(*variant_name, pat)],
        )?);
    }
    let mut direct_members: Vec<&String> = Vec::new();
    for (_, member, _, _) in &arrow_fields {
        if !direct_members.contains(&member) {
            direct_members.push(member);
        }
    }
    for member in direct_members {
        let cases: Vec<_> = arrow_fields.iter().filter(|(_, m, _, _)| m == member).collect();
        if let [(variant_name, _, pat, field)] = cases[..] {
            arrow_methods.push(arrow_method(member.clone(), field, vec![(*variant_name, pat)])?);
        }
    }

    let span = item_enum.vis.span();
    let open_or_close = if let Visibility::Public(..) = item_enum.vis {
        quote_spanned! { span => open }
    } else {
        quote_spanned! { span => closed }
    };

    let partial_eq = compile_partial_eq(
        &exec_name,
        quote! {
            match (this, other) {
                #(#eq_variant_arms,)*
                (_, _) => false
            }
        },
    );

    let field_types =
        compile_field_types(item_enum.variants.iter().flat_map(|variant| variant.fields.iter()))?;
    let clone_arms = clone_variant_arms(clone_fn_path(item_enum.span()));
    let clone = compile_clone(
        &exec_name,
        &field_types,
        quote! {
            match self {
                #(#clone_arms,)*
            }
        },
    );
    let deep_clone_variant_arms = clone_variant_arms(deep_clone_fn_path(item_enum.span()));
    let exec_spec_key = compile_exec_spec_key(&exec_name, &field_types);

    let span = item_enum.span();
    Ok(quote_spanned! { span =>
        #[verifier::ext_equal]
        #item_enum

        #[derive(::core::cmp::Eq, ::core::hash::Hash)]
        #(#repr_attrs)*
        #vis enum #exec_name {
            #(#exec_variants,)*
        }

        impl #vstd::contrib::exec_spec::ExecSpecType for #spec_name {
            type ExecOwnedType = #exec_name;
            type ExecRefType<'a> = &'a #exec_name;
        }

        impl<'a> #vstd::contrib::exec_spec::ToRef<&'a #exec_name> for &'a #exec_name {
            fn get_ref(self) -> &'a #exec_name {
                self
            }
        }

        impl<'a> #vstd::contrib::exec_spec::ToOwned<#exec_name> for &'a #exec_name {
            fn get_owned(self) -> #exec_name {
                #vstd::contrib::exec_spec::DeepViewClone::deep_clone(self)
            }
        }

        impl #vstd::view::DeepView for #exec_name {
            type V = #spec_name;

            #open_or_close
            spec fn deep_view(&self) -> #spec_name {
                match self {
                    #(#deep_view_variant_arms,)*
                }
            }
        }

        impl #vstd::contrib::exec_spec::DeepViewClone for #exec_name {
            fn deep_clone(&self) -> Self {
                match self {
                    #(#deep_clone_variant_arms,)*
                }
            }
        }

        #clone

        impl #exec_name {
            #(#is_variant_methods)*
            #(#arrow_methods)*
        }

        #partial_eq

        #exec_spec_key
    })
}

/// Token-level rewrite of `self` to a non-Rust keyword in spec-mode clause expressions.
///
/// `replace_self_tokens` exists to allow `compile_sig` to support specs with
/// the self type. `compile_sig` emits deep-view snapshot at the top of the emitted exec
/// function's body:
///
/// ```ignore
/// let __exec_spec_self_view: <SelfTy> = self.deep_view();
/// ```
///
/// then runs every clause expression through this function with
/// `replacement = __exec_spec_self_view`.
fn replace_self_tokens(ts: TokenStream2, replacement: &Ident) -> TokenStream2 {
    replace_ident_tokens(ts, "self", replacement)
}

/// Replaces every identifier token `target` (recursively) with `replacement`.
fn replace_ident_tokens(ts: TokenStream2, target: &str, replacement: &Ident) -> TokenStream2 {
    ts.into_iter()
        .map(|tt| match tt {
            TokenTree::Ident(ident) if ident == target => {
                TokenTree::Ident(Ident::new(&replacement.to_string(), ident.span()))
            }
            TokenTree::Group(g) => {
                let mut new_g = Group::new(
                    g.delimiter(),
                    replace_ident_tokens(g.stream(), target, replacement),
                );
                new_g.set_span(g.span());
                TokenTree::Group(new_g)
            }
            other => other,
        })
        .collect()
}

/// Compiles a spec fn to the exec fn signature.
fn compile_sig(
    ctx: &mut LocalCtx,
    sig: &Signature,
    vis: &Visibility,
    self_ty: Option<&Ident>,
    unverified: bool,
) -> Result<TokenStream2, Error> {
    // Does this function have a receiver, e.g. `receiver.function_call()` ?
    let mut has_receiver = false;
    let receiver_param = if let Some(self_ty_ident) = self_ty {
        if let Some(verus_syn::FnArg { kind: FnArgKind::Receiver(receiver), .. }) =
            sig.inputs.first()
        {
            // Only `&self` is supported for now
            if receiver.reference.is_none() {
                return Err(Error::new_spanned(
                    receiver,
                    "only `&self` is supported in exec_spec impl methods",
                ));
            }
            if receiver.mutability.is_some() {
                return Err(Error::new_spanned(
                    receiver,
                    "`&mut self` is not supported in exec_spec impl methods",
                ));
            }

            has_receiver = true;
            let exec_spec = Ident::new(&format!("Exec{}", self_ty_ident), self_ty_ident.span());
            ctx.add(Ident::new("self", receiver.self_token.span), VarMode::Ref);
            let span = receiver.span();
            Some(quote_spanned! { span => self: &#exec_spec })
        } else {
            None
        }
    } else {
        None
    };

    for param in &sig.inputs {
        if let Some(tracked_token) = &param.tracked {
            return Err(Error::new_spanned(
                tracked_token,
                "`tracked` parameters are not supported in exec_spec: permissions have \
                 no executable mirror. Spec fns should take the permission's *view* \
                 (e.g. `MemContents<T>`) instead",
            ));
        }
    }

    let spec_params = sig
        .inputs
        .iter()
        // only compile typed parameters, dropping any receiver
        .filter(|p| matches!(p.kind, FnArgKind::Typed(_)))
        .map(|param| {
            if let FnArgKind::Typed(pat_type) = &param.kind {
                let name = &pat_type.pat;
                let (name, _) = get_simple_pat(name)?;
                Ok((name, pat_type.ty.as_ref()))
            } else {
                Err(Error::new_spanned(param, "unsupported parameter type"))
            }
        })
        .collect::<Result<Vec<_>, Error>>()?;

    // Compile parameters
    let params = spec_params
        .iter()
        .map(|(name, typ)| {
            ctx.add((*name).clone(), VarMode::Ref);
            let typ = compile_type(typ, TypeKind::Ref)?;
            let span = name.span();
            Ok(quote_spanned! { span => #name: #typ })
        })
        .collect::<Result<Vec<_>, Error>>()?;

    // Compile return type
    let span = sig.output.span();
    let ret_type = match &sig.output {
        ReturnType::Default => quote_spanned! { span => () },
        ReturnType::Type(_, _, _, ty) => {
            let typ = compile_type(ty, TypeKind::Owned)?;
            quote_spanned! { span => #typ }
        }
    };

    let spec_name = &sig.ident;
    let exec_name = Ident::new(&format!("exec_{spec_name}"), spec_name.span());

    // Generate a specification stating that
    //   requires <recommends clause of spec_f>
    //   ensures result.deep_view() =~~= spec_f(x1.deep_view(), ..., xn.deep_view())
    //      (or T::spec_f(&self.deep_view(), ...) / T::spec_f(...) for impl items)
    //   decreases <decreases clause of spec_f>

    // For impl methods: bind `__exec_spec_self_view` to the spec view of self,
    // and substitute occurences of `self` in user clauses with this name
    // (since `self` is a keyword and cannot be shadowed by `let self = ...`).
    let self_view_ident = Ident::new("__exec_spec_self_view", Span::call_site());
    let self_binding = if has_receiver {
        let self_ty_ident = self_ty.unwrap();
        quote! { let #self_view_ident: #self_ty_ident = self.deep_view(); }
    } else {
        quote! {}
    };

    // Substitute each spec var with <exec_var>.deep_view()
    let param_bindings = spec_params
        .iter()
        .map(|(name, typ)| {
            let span = name.span();
            quote_spanned! { span =>
                let #name: #typ = #name.deep_view();
            }
        })
        .collect::<Vec<_>>();

    let rewrite_clause = |expr: &Expr| -> TokenStream2 {
        let raw = quote! { #expr };
        // replace `&self` with `__exec_spec_self_view` throughout the entire expression
        let raw = if has_receiver { replace_self_tokens(raw, &self_view_ident) } else { raw };
        // The clauses are emitted inside `impl ExecT { ... }`, where `Self` means `ExecT`;
        // in the original spec method, `Self` means `T`, so replace it explicitly.
        match self_ty {
            Some(self_ty_ident) => replace_ident_tokens(raw, "Self", self_ty_ident),
            None => raw,
        }
    };

    let span = sig.spec.span();
    let mut requires = if let Some(recommends) = &sig.spec.recommends {
        let requires = recommends.exprs.exprs.iter().map(|expr| {
            let span = expr.span();
            let body = rewrite_clause(expr);
            quote_spanned! { span =>
                ({ #self_binding #(#param_bindings)* #body })
            }
        });

        quote_spanned! { span =>
            #(#requires,)*
        }
    } else {
        quote_spanned! { span => true }
    };

    let decreases = if let Some(decreases) = &sig.spec.decreases {
        let decrease_exprs = decreases.decreases.exprs.exprs.iter().map(|expr| {
            let span = expr.span();
            let body = rewrite_clause(expr);
            quote_spanned! { span =>
                ({ #self_binding #(#param_bindings)* #body })
            }
        });

        // When clauses are put into the requires clause
        // since it is only supported in spec mode
        if let Some((_, when_expr)) = &decreases.when {
            let span = when_expr.span();
            let body = rewrite_clause(when_expr);
            requires = quote_spanned! { span =>
                ({ #self_binding #(#param_bindings)* #body }), #requires
            };
        }

        if decreases.via.is_some() {
            return Err(Error::new_spanned(decreases, "via clause is not supported"));
        }

        quote_spanned! { span =>
            decreases #(#decrease_exprs),*
        }
    } else {
        quote_spanned! { span => }
    };

    let args_deep_view = spec_params.iter().map(|(name, _)| {
        let span = name.span();
        quote_spanned! { span => #name.deep_view() }
    });

    let ext_eq = BinOp::ExtDeepEq(Default::default());

    // The postcondition must name exactly the spec function being compiled.
    // For impl items, use a qualified path `T::f(...)`: a bare `f(...)` would resolve
    // to a module-level function `f` (if any) instead of the associated function `T::f`,
    // and method-call syntax could pick up a different method (e.g. a by-value trait
    // method `f(self)` takes precedence over the inherent `f(&self)`).
    let post_call = match self_ty {
        Some(self_ty_ident) => {
            let self_arg = if has_receiver { Some(quote! { &self.deep_view() }) } else { None };
            let all_args = self_arg.into_iter().chain(args_deep_view);
            quote! { #self_ty_ident::#spec_name(#(#all_args),*) }
        }
        None => quote! { #spec_name(#(#args_deep_view),*) },
    };

    // build the full parameter list (receiver first if present)
    let all_params: Vec<TokenStream2> = receiver_param.into_iter().chain(params).collect();

    let span = sig.span();
    let sig_common = quote! {
        #vis fn #exec_name(
            #(#all_params,)*
        ) -> (res: #ret_type)
            requires #requires
            ensures res.deep_view() #ext_eq #post_call
            #decreases
    };

    let sig_tokens = if unverified {
        quote_spanned! { span =>
            #[verifier::external_body]
            #sig_common
        }
    } else {
        quote_spanned! { span =>
            #sig_common
        }
    };

    // Set token's span to the original signature's span
    // e.g. this will forward all "failed post-condition"
    // errors to the signature
    Ok(respan(sig_tokens, sig.span()))
}

/// Each variable is marked with a mode indicating
/// whether it is the owned or the borrowed version
/// of the spec type.
#[derive(Clone, Copy, Debug, PartialEq)]
enum VarMode {
    Owned,
    Ref,
}

/// Records the locals and their modes.
#[derive(Clone, Debug)]
struct LocalCtx {
    /// Name of the current spec function
    cur_fn: Ident,
    /// Mapping local variables to their modes
    vars: HashMap<Ident, VarMode>,
    /// A global counter for generating fresh trigger
    /// function names (unique per function).
    trigger_fns: Rc<RefCell<Vec<(Ident, Type)>>>,
}

impl LocalCtx {
    fn new(cur_fn: &Ident) -> Self {
        LocalCtx {
            cur_fn: cur_fn.clone(),
            vars: HashMap::new(),
            trigger_fns: Rc::new(RefCell::new(Vec::new())),
        }
    }

    fn add(&mut self, ident: Ident, mode: VarMode) {
        self.vars.insert(ident, mode);
    }

    /// Generates a fresh trigger function name
    fn gen_fresh_trigger_fn(&self, typ: &Type) -> Ident {
        let idx = self.trigger_fns.borrow().len();
        let name = Ident::new(&format!("trigger_{}_{}", self.cur_fn, idx), Span::call_site());
        self.trigger_fns.borrow_mut().push((name.clone(), typ.clone()));
        name
    }
}

/// Maps a spec mode path to the corresponding exec mode path
/// Assuming that it is already checked that path is not a
/// local variable.
fn compile_pat_path(path: &Path) -> Result<Path, Error> {
    if path.segments.len() <= 2 {
        // Special case: do not change Some, None, Ok, Err
        if is_path_eq(path, &["Some"])
            || is_path_eq(path, &["None"])
            || is_path_eq(path, &["Ok"])
            || is_path_eq(path, &["Err"])
        {
            return Ok(path.clone());
        }

        // Self::Variant - leave Self alone since we are inside `impl ExecT { ... }`)
        if path.segments[0].ident == "Self" {
            return Ok(path.clone());
        }

        // Assuming this is either a enum variant (length 2)
        // or struct name (length 1)
        prefix_nth_segment(path, "Exec", 0)
    } else {
        Err(Error::new_spanned(path, "unexpected path"))
    }
}

#[derive(Clone, Debug, PartialEq)]
enum ExprPathKind {
    Local(VarMode),
    FnName,
    StructOrEnum,
    Constant,
    Unknown,
}

/// The compilation of a path only looks at the path, so it would drop the `<T>` of `<T>::x`:
/// qualified paths other than the constants of `is_qualified_primitive_constant` are rejected.
fn reject_qself(qself: &Option<verus_syn::QSelf>) -> Result<(), Error> {
    match qself {
        Some(qself) => Err(Error::new(qself.lt_token.span, "unsupported qualified path")),
        None => Ok(()),
    }
}

/// Whether `name` is a primitive type with associated constants such as `MAX`
fn is_primitive_type_name(name: &str) -> bool {
    matches!(
        name,
        "usize"
            | "u8"
            | "u16"
            | "u32"
            | "u64"
            | "u128"
            | "isize"
            | "i8"
            | "i16"
            | "i32"
            | "i64"
            | "i128"
            | "char"
            | "f32"
            | "f64"
    )
}

/// Whether `ident` names an associated constant, such as `MAX` (all capital letters)
fn is_constant_name(ident: &Ident) -> bool {
    ident.to_string().chars().all(|c| c.is_uppercase())
}

/// Whether `expr_path` is a constant of a primitive type written with a qualified path,
/// e.g. `<u8>::MAX`, as vstd's integer specifications write it
fn is_qualified_primitive_constant(expr_path: &ExprPath) -> bool {
    let Some(qself) = &expr_path.qself else {
        return false;
    };
    let Type::Path(ty) = qself.ty.as_ref() else {
        return false;
    };
    qself.position == 0
        && ty.qself.is_none()
        && ty.path.get_ident().is_some_and(|id| is_primitive_type_name(&id.to_string()))
        && expr_path.path.segments.len() == 1
        && expr_path.path.segments[0].arguments.is_none()
        && is_constant_name(&expr_path.path.segments[0].ident)
}

/// Infers the kind of path based on context and the form of the path.
/// TODO: a bit ad-hoc
fn infer_expr_path_kind(ctx: &LocalCtx, path: &Path) -> ExprPathKind {
    if is_path_eq(path, &["Some"])
        || is_path_eq(path, &["None"])
        || is_path_eq(path, &["Ok"])
        || is_path_eq(path, &["Err"])
    {
        return ExprPathKind::StructOrEnum;
    }

    if is_path_eq(path, &["Some"])
        || is_path_eq(path, &["None"])
        || is_path_eq(path, &["Ok"])
        || is_path_eq(path, &["Err"])
    {
        return ExprPathKind::StructOrEnum;
    }

    // e.g. usize::MAX, usize::MIN, ...
    if path.segments.len() == 2
        && is_constant_name(&path.segments[1].ident)
        && is_primitive_type_name(&path.segments[0].ident.to_string())
    {
        return ExprPathKind::Constant;
    }

    if path.segments.len() == 1 {
        let seg = &path.segments[0];
        if let Some(mode) = ctx.vars.get(&seg.ident) {
            return ExprPathKind::Local(*mode);
        }
    }

    // TODO: currently we can't reliably distinguish
    // between enum/struct names from function calls
    // so we simply use a heuristic that if the path
    // contains any capital letters, we assume that
    // it is a struct/enum name; otherwise we assume that
    // it is a function name

    let has_capital =
        path.segments.iter().any(|seg| seg.ident.to_string().chars().any(|c| c.is_uppercase()));

    if has_capital {
        if path.segments.len() <= 2 { ExprPathKind::StructOrEnum } else { ExprPathKind::Unknown }
    } else {
        if path.segments.len() != 0 { ExprPathKind::FnName } else { ExprPathKind::Unknown }
    }
}

/// Similar to `compile_pat_path`, but for paths occurring in expressions.
/// TODO: find ways to make this more reliable
fn compile_expr_path(
    ctx: &LocalCtx,
    path: &Path,
    known_kind: Option<ExprPathKind>,
) -> Result<(Path, ExprPathKind), Error> {
    // Special case: do not change Some, None, Ok, Err
    if is_path_eq(path, &["Some"])
        || is_path_eq(path, &["None"])
        || is_path_eq(path, &["Ok"])
        || is_path_eq(path, &["Err"])
    {
        return Ok((path.clone(), ExprPathKind::StructOrEnum));
    }

    // For self-prefixed paths inside `impl ExecT { ... }`, `Self` already
    // resolves to `ExecT`. So:
    //   - `Self::Variant` (variant constructor): leave as-is
    //   - `Self::method` (associated fn call): rewrite last segment to
    //     `exec_method`, but keep the leading `Self`.
    if path.segments.len() == 1 && path.segments[0].ident == "Self" {
        return Ok((path.clone(), ExprPathKind::StructOrEnum));
    } else if path.segments.len() == 2 && path.segments[0].ident == "Self" {
        let last_ident = &path.segments[1].ident;
        let last_str = last_ident.to_string();
        let starts_upper = last_str.chars().next().is_some_and(|c| c.is_uppercase());
        if starts_upper {
            // Variants constructor: Self::Variant
            return Ok((path.clone(), ExprPathKind::StructOrEnum));
        } else {
            // Associated method: Self::method -> Self::exec_method
            let new_path = prefix_nth_segment(path, "exec_", path.segments.len() - 1)?;
            return Ok((new_path, ExprPathKind::FnName));
        }
    }

    // Special case: convert Seq and other vstd types to their exec type
    // this part is quite brittle, only seems to work with return type of StructOrEnum
    if path.segments.len() >= 1 && path.segments[0].ident == "Seq" {
        let seg = &path.segments[0];
        let mut new_path = path.clone();

        new_path.segments[0] = PathSegment {
            ident: Ident::new("Vec", seg.ident.span()),
            arguments: seg.arguments.clone(),
        };

        new_path = prefix_nth_segment(&new_path, "exec_", new_path.segments.len() - 1)?;

        return Ok((new_path, ExprPathKind::StructOrEnum));
    } else if path.segments.len() >= 1 && path.segments[0].ident == "Map" {
        let seg = &path.segments[0];
        let mut new_path = path.clone();

        new_path.segments[0] = PathSegment {
            ident: Ident::new("HashMap", seg.ident.span()),
            arguments: seg.arguments.clone(),
        };

        new_path = prefix_nth_segment(&new_path, "exec_", new_path.segments.len() - 1)?;

        return Ok((new_path, ExprPathKind::StructOrEnum));
    } else if path.segments.len() >= 1 && path.segments[0].ident == "Set" {
        let seg = &path.segments[0];
        let mut new_path = path.clone();

        new_path.segments[0] = PathSegment {
            ident: Ident::new("HashSet", seg.ident.span()),
            arguments: seg.arguments.clone(),
        };

        new_path = prefix_nth_segment(&new_path, "exec_", new_path.segments.len() - 1)?;

        return Ok((new_path, ExprPathKind::StructOrEnum));
    } else if path.segments.len() >= 1 && path.segments[0].ident == "Multiset" {
        let seg = &path.segments[0];
        let mut new_path = path.clone();

        new_path.segments[0] = PathSegment {
            ident: Ident::new("ExecMultiset", seg.ident.span()),
            arguments: seg.arguments.clone(),
        };

        new_path = prefix_nth_segment(&new_path, "exec_", new_path.segments.len() - 1)?;

        return Ok((new_path, ExprPathKind::StructOrEnum));
    }

    // Get or infer the path kind
    let kind = if let Some(kind) = known_kind { kind } else { infer_expr_path_kind(ctx, path) };

    let new_path = match kind {
        // Do not change local variables or function parameters
        ExprPathKind::Local(..) => path.clone(),
        ExprPathKind::FnName => prefix_nth_segment(path, "exec_", path.segments.len() - 1)?,
        ExprPathKind::StructOrEnum => prefix_nth_segment(path, "Exec", 0)?,
        ExprPathKind::Constant => path.clone(),
        ExprPathKind::Unknown => return Err(Error::new_spanned(path, "unknown path kind")),
    };

    Ok((new_path, kind))
}

/// Compiles a spec mode pattern to an exec mode pattern,
/// potentially shadowing some local variables.
///
/// For paths occurring in the patterns,
/// we assume that they are only used in two ways:
///   - SpecEnumName::Variant => ExecSpecEnumName::ExecVariant
///   - SpecStructName => ExecSpecStructName
///
/// i.e. for paths of length 2, we prefix the first segment with `Exec`
/// and for paths of length 1, we prefix the last segment with `Exec`.
fn compile_pattern(
    ctx: &mut LocalCtx,
    pat: &Pat,
    new_locals: &mut Vec<Ident>,
) -> Result<TokenStream2, Error> {
    match pat {
        Pat::Ident(pat_ident) => {
            // TODO: why do we need this case?
            #[allow(clippy::cmp_owned)] // There is no other way to compare an Ident
            if pat_ident.ident.to_string() == "None" {
                return Ok(quote! { #pat });
            }

            // Bound variables are added as params since
            // we will explicitly convert them to borrowed types
            // as opposed to owned types
            ctx.add(pat_ident.ident.clone(), VarMode::Ref);
            if !new_locals.contains(&pat_ident.ident) {
                new_locals.push(pat_ident.ident.clone());
            }
            Ok(quote! { #pat })
        }

        Pat::Type(pat_ty) => {
            let inner_pat = compile_pattern(ctx, &pat_ty.pat, new_locals)?;
            let ty = pat_ty.ty.clone();

            Ok(quote! { #inner_pat: #ty })
        }

        Pat::Path(pat_path) => {
            reject_qself(&pat_path.qself)?;
            let new_path = compile_pat_path(&pat_path.path)?;
            Ok(quote! { #new_path })
        }

        Pat::Wild(..) => Ok(quote! { #pat }),
        Pat::Rest(..) => Ok(quote! { #pat }),

        Pat::TupleStruct(pat_tuple_struct) => {
            reject_qself(&pat_tuple_struct.qself)?;
            let new_path = compile_pat_path(&pat_tuple_struct.path)?;
            let pats = pat_tuple_struct
                .elems
                .iter()
                .map(|pat| compile_pattern(ctx, pat, new_locals))
                .collect::<Result<Vec<_>, Error>>()?;

            Ok(quote! {
                #new_path(#(#pats,)*)
            })
        }

        Pat::Struct(pat_struct) => {
            reject_qself(&pat_struct.qself)?;
            let new_path = compile_pat_path(&pat_struct.path)?;
            let pats = pat_struct
                .fields
                .iter()
                .map(|field| {
                    let Member::Named(name) = &field.member else {
                        return Err(Error::new_spanned(field, "unsupported unamed field pattern"));
                    };
                    let pat = compile_pattern(ctx, &field.pat, new_locals)?;
                    Ok(quote! {
                        #name: #pat
                    })
                })
                .collect::<Result<Vec<_>, Error>>()?;

            let wildcard = if pat_struct.rest.is_some() {
                quote! { .. }
            } else {
                quote! {}
            };

            Ok(quote! {
                #new_path { #(#pats,)* #wildcard }
            })
        }

        Pat::Tuple(pat_tuple) => {
            let pats = pat_tuple
                .elems
                .iter()
                .map(|pat| compile_pattern(ctx, pat, new_locals))
                .collect::<Result<Vec<_>, Error>>()?;

            Ok(quote! {
                (#(#pats,)*)
            })
        }

        // TODO: maybe?
        // Pat::Struct(pat_struct) => todo!(),
        // Pat::Or(pat_or) => todo!(),
        // Pat::Macro(pat_macro) => todo!(),
        // Pat::Lit(pat_lit) => todo!(),
        _ => Err(Error::new_spanned(pat, "unsupported pattern")),
    }
}

/// Compiles a match arm.
fn compile_match_arm(ctx: &LocalCtx, arm: &Arm, unverified: bool) -> Result<TokenStream2, Error> {
    let mut ctx = ctx.clone();
    let mut new_locals = Vec::new();

    let pat = compile_pattern(&mut ctx, &arm.pat, &mut new_locals)?;

    // New locals needs to be converted into the canonical borrowed types (e.g. from &String => &str)
    let local_converts = new_locals
        .iter()
        .map(|ident| {
            quote! {
                let #ident = #ident.get_ref();
            }
        })
        .collect::<Vec<_>>();

    let guard = match &arm.guard {
        Some((_, guard)) => {
            let guard = compile_expr(&ctx, guard, VarMode::Owned, unverified)?;
            quote! { if { #(#local_converts)* #guard } }
        }
        None => quote! {},
    };

    let body = compile_expr(&ctx, &arm.body, VarMode::Owned, unverified)?;

    Ok(quote! {
        #pat #guard => {
            #(#local_converts)*
            #body
        }
    })
}

#[derive(Clone)]
struct GuardedQuantifierBounds {
    lower: Box<Expr>,
    upper: Box<Expr>,
    lower_op: BinOp,
    upper_op: BinOp,
}

#[derive(Clone)]
struct GuardedQuantifierVar {
    quant_var: Ident,
    quant_type: Box<Type>,
    bounds: GuardedQuantifierBounds,
}

struct GuardedQuantifierVerified {
    quant_var: GuardedQuantifierVar,
    guard_op: BinOp,
    body: Box<Expr>,
}

struct GuardedQuantifierUnverified {
    guard_op: BinOp,
    body: Box<Expr>,
    guarded_vars: Vec<GuardedQuantifierVar>,
}

const UNSUPPORTED_QUANTIFIER_ERROR_MSG: &str = "Within the exec_spec_unverified! macro, quantifier expressions must match one of these forms:
- forall |x1: <type1>, x2: <type2>, ..., xN: <typeN>| <guard1> && <guard2> && ... && <guardN> ==> <body>
- exists |x1: <type1>, x2: <type2>, ..., xN: <typeN>| <guard1> && <guard2> && ... && <guardN> && <body>

Where <guardI> is one of:
- <lowerI> <= xI < <upperI>
- <lowerI> <= xI <= <upperI>
- <lowerI> < xI < <upperI>
- <lowerI> < xI <= <upperI>
And <lowerI> and <upperI> may mention xJ for all J < I.";

const UNSUPPORTED_QUANTIFIED_TYPE_ERROR_MSG: &str = "Unsupported quantified type.

Within the exec_spec_unverified! macro, quantified variables must have one of the following Rust types: u8, u16, u32, u64, u128, usize, i8, i16, i32, i64, i128, isize, char. Note: int and nat are not allowed.";

const UNTRUSTED_UNSUPPORTED_QUANTIFIER_ERROR_MSG: &str =
    "Within the exec_spec_verified! macro, quantifiers must have one of these forms:
- forall |x: <type>| <guard> ==> <body>
- exists |x: <type>| <guard> && <body>

Where <guard> is one of:
- <lower> <= x < <upper>
- <lower> <= x <= <upper>
- <lower> < x < <upper>
- <lower> < x <= <upper>";

const UNTRUSTED_UNSUPPORTED_QUANTIFIED_TYPE_ERROR_MSG: &str = "Unsupported quantified type.

Within the exec_spec_verified! macro, quantified variables must have one of the following Rust types: u8, u16, u32, u64, u128, usize, i8, i16, i32, i64, i128, isize. Note: int, nat, and real are not allowed.";

/// Extracts a single guard expression
fn get_single_guard(
    guard: &Expr,
    quant_var: &Ident,
    unverified: bool,
) -> Result<GuardedQuantifierBounds, Error> {
    // <guard> == <lower> <op> x <op> <upper>
    let Expr::Binary(ExprBinary { left: lower_guard, op: upper_op, right: upper, .. }) = guard
    else {
        return Err(Error::new_spanned(
            guard,
            "Unsupported quantifier expression.\n".to_owned()
                + (if unverified {
                    UNSUPPORTED_QUANTIFIER_ERROR_MSG
                } else {
                    UNTRUSTED_UNSUPPORTED_QUANTIFIER_ERROR_MSG
                }),
        ));
    };
    let _ = match upper_op {
        BinOp::Lt(..) | BinOp::Le(..) => {}
        _ => {
            return Err(Error::new_spanned(
                upper_op,
                "Unsupported quantifier expression.\n".to_owned()
                    + (if unverified {
                        UNSUPPORTED_QUANTIFIER_ERROR_MSG
                    } else {
                        UNTRUSTED_UNSUPPORTED_QUANTIFIER_ERROR_MSG
                    }),
            ));
        }
    };

    let Expr::Binary(ExprBinary { left: lower, op: lower_op, right: guard_var, .. }) =
        lower_guard.as_ref()
    else {
        return Err(Error::new_spanned(
            lower_guard,
            "Unsupported quantifier expression.\n".to_owned()
                + (if unverified {
                    UNSUPPORTED_QUANTIFIER_ERROR_MSG
                } else {
                    UNTRUSTED_UNSUPPORTED_QUANTIFIER_ERROR_MSG
                }),
        ));
    };
    let _ = match lower_op {
        BinOp::Lt(..) | BinOp::Le(..) => (),
        _ => {
            return Err(Error::new_spanned(
                lower_op,
                "Unsupported quantifier expression.\n".to_owned()
                    + (if unverified {
                        UNSUPPORTED_QUANTIFIER_ERROR_MSG
                    } else {
                        UNTRUSTED_UNSUPPORTED_QUANTIFIER_ERROR_MSG
                    }),
            ));
        }
    };

    // Parses the guard variable as a one-component path
    let guard_var = if let Expr::Path(ExprPath { path, .. }) = guard_var.as_ref() {
        let segments: Vec<_> = path.segments.iter().collect();
        if segments.len() == 1 {
            &segments[0].ident
        } else {
            return Err(Error::new_spanned(
                guard_var,
                "Unsupported quantifier expression: expected a simple variable.\n".to_owned()
                    + (if unverified {
                        UNSUPPORTED_QUANTIFIER_ERROR_MSG
                    } else {
                        UNTRUSTED_UNSUPPORTED_QUANTIFIER_ERROR_MSG
                    }),
            ));
        }
    } else {
        return Err(Error::new_spanned(
            guard_var,
            "Unsupported quantifier expression: expected a simple variable.\n".to_owned()
                + (if unverified {
                    UNSUPPORTED_QUANTIFIER_ERROR_MSG
                } else {
                    UNTRUSTED_UNSUPPORTED_QUANTIFIER_ERROR_MSG
                }),
        ));
    };

    if guard_var != quant_var {
        return Err(Error::new_spanned(
            guard_var,
            "Unsupported quantifier expression: quantified variable does not match the guard variable.\n".to_owned() + (if unverified { UNSUPPORTED_QUANTIFIER_ERROR_MSG } else { UNTRUSTED_UNSUPPORTED_QUANTIFIER_ERROR_MSG })
        ));
    }

    Ok(GuardedQuantifierBounds {
        lower_op: lower_op.clone(),
        upper_op: upper_op.clone(),
        lower: lower.clone(),
        upper: upper.clone(),
    })
}

/// Returns true when the given type is supported in a quantified expression for the given mode
fn check_quant_type(quant_type: &Type, unverified: bool) -> Result<(), Error> {
    match quant_type {
        Type::Path(type_path) => {
            if type_path.path.segments.len() == 1 {
                let ident = &type_path.path.segments.first().unwrap().ident;
                if unverified {
                    if !(ident == "u8"
                        || ident == "u16"
                        || ident == "u32"
                        || ident == "u64"
                        || ident == "u128"
                        || ident == "usize"
                        || ident == "i8"
                        || ident == "i16"
                        || ident == "i32"
                        || ident == "i64"
                        || ident == "i128"
                        || ident == "isize"
                        || ident == "char")
                    {
                        return Err(Error::new_spanned(
                            quant_type,
                            UNSUPPORTED_QUANTIFIED_TYPE_ERROR_MSG,
                        ));
                    }
                } else {
                    if !(ident == "u8"
                        || ident == "u16"
                        || ident == "u32"
                        || ident == "u64"
                        || ident == "u128"
                        || ident == "usize"
                        || ident == "i8"
                        || ident == "i16"
                        || ident == "i32"
                        || ident == "i64"
                        || ident == "i128"
                        || ident == "isize")
                    {
                        return Err(Error::new_spanned(
                            quant_type,
                            UNTRUSTED_UNSUPPORTED_QUANTIFIED_TYPE_ERROR_MSG,
                        ));
                    }
                }
            }
        }
        _ => {
            return Err(Error::new_spanned(
                quant_type,
                if unverified {
                    UNSUPPORTED_QUANTIFIED_TYPE_ERROR_MSG
                } else {
                    UNTRUSTED_UNSUPPORTED_QUANTIFIED_TYPE_ERROR_MSG
                },
            ));
        }
    };
    Ok(())
}

/// Matches the closure to the form
///   `|x| <guard> ==> <body>`
/// or
///   `|x| <guard> && <body>`
/// where <guard> is one of:
///   `<lower> <= x < <upper>`
///   `<lower> <= x <= <upper>`
///   `<lower> < x < <upper>`
///   `<lower> < x <= <upper>`
fn get_guarded_range_quant_verified(
    closure: &ExprClosure,
) -> Result<GuardedQuantifierVerified, Error> {
    if closure.inputs.len() != 1 {
        return Err(Error::new_spanned(
            closure,
            "The exec_spec_verified! macro only supports single variable per quantifier. If multiple quantified variables are needed, use nested quantifiers instead.",
        ));
    }

    let (quant_var, Some(quant_type)) = get_simple_pat(&closure.inputs[0].pat)? else {
        return Err(Error::new_spanned(
            closure,
            "The exec_spec_verified! macro only supports typed quantified variables.",
        ));
    };

    // check for commonly used unsupported types to provide a more informative error message
    let _ = check_quant_type(&*quant_type, false)?;

    // |x| <guard> ==>/&& <body>
    let Expr::Binary(ExprBinary { left: guard, op: guard_op, right: body, .. }) =
        closure.body.as_ref()
    else {
        return Err(Error::new_spanned(
            closure,
            "Unsupported quantified expression.\n".to_owned()
                + UNTRUSTED_UNSUPPORTED_QUANTIFIER_ERROR_MSG,
        ));
    };

    // <guard> == <lower> <op> x <op> <upper>
    let bounds = get_single_guard(&guard, &quant_var, false)?;

    Ok(GuardedQuantifierVerified {
        quant_var: GuardedQuantifierVar { quant_var: quant_var.clone(), quant_type, bounds },
        guard_op: guard_op.clone(),
        body: body.clone(),
    })
}

/// Compiles some forms of forall/exists quantifiers to loops.
fn compile_guarded_quant_verified(
    ctx: &LocalCtx,
    op: &UnOp,
    expr: &Expr,
) -> Result<TokenStream2, Error> {
    // Quantified variables and the body of the quantified expression
    // is expected to be described as a closure.
    let Expr::Closure(closure) = expr else {
        return Err(Error::new_spanned(
            expr,
            "Ill-formed quantified expression.\n".to_owned()
                + UNTRUSTED_UNSUPPORTED_QUANTIFIER_ERROR_MSG,
        ));
    };

    // TODO: support other forms of quantifiers
    let quant = get_guarded_range_quant_verified(closure)?;

    let quant_var = &quant.quant_var.quant_var;
    let quant_type = &quant.quant_var.quant_type;
    let lower = &quant.quant_var.bounds.lower;
    let upper = &quant.quant_var.bounds.upper;
    let lower_op = &quant.quant_var.bounds.lower_op;
    let upper_op = &quant.quant_var.bounds.upper_op;
    let guard_op = &quant.guard_op;
    let body = &quant.body;
    let mut compiled_lower = compile_expr(ctx, lower, VarMode::Owned, false)?;
    if let BinOp::Lt(..) = lower_op {
        compiled_lower = quote! { #compiled_lower + 1 };
    };
    let mut compiled_upper = compile_expr(ctx, upper, VarMode::Owned, false)?;
    if let BinOp::Le(..) = upper_op {
        compiled_upper = quote! { #compiled_upper + 1 };
    };

    let mut body_ctx = ctx.clone();
    body_ctx.add(quant_var.clone(), VarMode::Owned);
    let compiled_body = compile_expr(&body_ctx, body, VarMode::Ref, false)?;
    let mut quant_attrs = closure.inner_attrs.clone();

    if quant_attrs.len() == 0 {
        quant_attrs.push(Attribute {
            pound_token: Default::default(),
            style: AttrStyle::Inner(Default::default()),
            bracket_token: Default::default(),
            meta: Meta::Path(Path::from(Ident::new("auto", Span::call_site()))),
        });
    }

    // Since #body and #expr will be used as spec code in exec mode
    // we have to convert all variables in the context to their spec versions via deep_view
    let mut var_names: Vec<&Ident> = ctx.vars.keys().collect();
    var_names.sort_by_key(|name| name.to_string());
    let local_view: Vec<TokenStream2> = var_names
        .into_iter()
        .map(|name| {
            quote! { let #name = #name.deep_view(); }
        })
        .collect();

    // Some common pieces
    let expr_span = expr.span();
    let bound_expr = match (lower_op, upper_op) {
        (BinOp::Lt(..), BinOp::Lt(..))
        | (BinOp::Le(..), BinOp::Lt(..))
        | (BinOp::Lt(..), BinOp::Le(..))
        | (BinOp::Le(..), BinOp::Le(..)) => quote! { _lower <= #quant_var < _upper },
        (_, _) => {
            return Err(Error::new_spanned(
                expr,
                "Ill-formed quantified expression.\n".to_owned()
                    + UNTRUSTED_UNSUPPORTED_QUANTIFIER_ERROR_MSG,
            ));
        }
    };
    //let inv_bound = quote_spanned! { expr_span => _lower <= #quant_var <= _upper };
    let inv_bound = match (lower_op, upper_op) {
        (BinOp::Lt(..), BinOp::Lt(..))
        | (BinOp::Le(..), BinOp::Lt(..))
        | (BinOp::Lt(..), BinOp::Le(..))
        | (BinOp::Le(..), BinOp::Le(..)) => quote! { _lower <= #quant_var <= _upper },
        (_, _) => {
            return Err(Error::new_spanned(
                expr,
                "Ill-formed quantified expression.\n".to_owned()
                    + UNTRUSTED_UNSUPPORTED_QUANTIFIER_ERROR_MSG,
            ));
        }
    };
    let decreases = quote_spanned! { expr_span => _upper - #quant_var };
    let quant_var_update = quote! { #quant_var += 1; };
    let final_assert = quote_spanned! { expr_span => _res == { #(#local_view)* #op #expr } };

    // Generate a fresh trigger function
    let trigger_fn_name = ctx.gen_fresh_trigger_fn(quant_type);

    match (op, guard_op) {
        (UnOp::Forall(..), BinOp::Imply(..)) => {
            // Generate some pieces separately so that we can attach spans to them
            let inv = quote_spanned! { expr_span => _res == {
                let _upper = #quant_var;
                #(#local_view)*
                forall |#quant_var: #quant_type|
                    #![trigger #trigger_fn_name(#quant_var)]
                    #(#quant_attrs)* !(#bound_expr) || (#body)
            }};
            let assert_trigger = quote_spanned! { expr_span => { #(#local_view)* !(#body) } };

            Ok(quote! {
                {
                    let _lower = #compiled_lower;
                    let _upper = #compiled_upper;
                    let mut _res = true;
                    let mut #quant_var = _lower;

                    if _lower < _upper {
                        while #quant_var < _upper
                            invariant #inv_bound, #inv,
                            decreases #decreases,
                        {
                            if !(#compiled_body) {
                                proof { let _ = #trigger_fn_name(#quant_var); }
                                assert(#assert_trigger);
                                _res = false;
                                break;
                            }
                            #quant_var_update
                        }
                    }
                    proof { let _ = #trigger_fn_name(_lower); }
                    assert(#final_assert);
                    _res
                }
            })
        }

        (UnOp::Exists(..), BinOp::And(..)) => {
            let inv = quote_spanned! { expr_span => _res == {
                let _upper = #quant_var;
                #(#local_view)*
                exists |#quant_var: #quant_type|
                    #![trigger #trigger_fn_name(#quant_var)]
                    #(#quant_attrs)*
                    (_lower <= #quant_var < _upper) && (#body)
            }};
            let assert_trigger = quote_spanned! { expr_span => { #(#local_view)* (#body) } };

            Ok(quote! {
                {
                    let _lower = #compiled_lower;
                    let _upper = #compiled_upper;
                    let mut _res = false;
                    let mut #quant_var = _lower;

                    if _lower < _upper {
                        while #quant_var < _upper
                            invariant #inv_bound, #inv,
                            decreases #decreases,
                        {
                            if (#compiled_body) {
                                proof { let _ = #trigger_fn_name(#quant_var); }
                                assert(#assert_trigger);
                                _res = true;
                                break;
                            }
                            #quant_var_update
                        }
                    }
                    proof { let _ = #trigger_fn_name(_lower); }
                    assert(#final_assert);
                    _res
                }
            })
        }

        _ => Err(Error::new_spanned(
            expr,
            "Unsupported quantified expression.\n".to_owned()
                + UNTRUSTED_UNSUPPORTED_QUANTIFIER_ERROR_MSG,
        )),
    }
}

/// Matches the closure to the form
/// |x1: <type1>, x2: <type2>, ..., xN: <typeN>| <guard1> && <guard2> && ... && <guardN> ==> <body>
/// or
/// |x1: <type1>, x2: <type2>, ..., xN: <typeN>| <guard1> && <guard2> && ... && <guardN> && <body>
fn get_guarded_range_quant_unverified(
    closure: &ExprClosure,
) -> Result<GuardedQuantifierUnverified, Error> {
    let quant_vars = closure.inputs.iter().map(|input| {
        let (quant_var, Some(quant_type)) = get_simple_pat(&input.pat)? else {
            return Err(Error::new_spanned(closure, "Missing type on quantified variable. The exec_spec_unverified! macro only supports typed quantified variables: forall/exists |x: <type>|."));
        };
        // check that the type is supported
        let _ = check_quant_type(&*quant_type, true)?;
        Ok((quant_var, quant_type))
    }).collect::<Result<Vec<_>, Error>>()?;

    // |x| <guard> <guard_op> <body>
    let mut guarded_vars = Vec::new();
    let Expr::Binary(ExprBinary { left, op: guard_op, right: body, .. }) = closure.body.as_ref()
    else {
        return Err(Error::new_spanned(
            closure,
            "Unsupported quantifier expression.\n".to_owned() + UNSUPPORTED_QUANTIFIER_ERROR_MSG,
        ));
    };

    // process <guard1> && <guard2> && ... && <guardN> left-to-right
    let mut remaining = left;
    for i in 0..quant_vars.len() {
        let single_guard;
        if i < quant_vars.len() - 1 {
            let Expr::Binary(ExprBinary { left: head, op: BinOp::And(..), right: tail, .. }) =
                remaining.as_ref()
            else {
                return Err(Error::new_spanned(
                    remaining,
                    "Unsupported quantifier expression.\n".to_owned()
                        + UNSUPPORTED_QUANTIFIER_ERROR_MSG,
                ));
            };
            single_guard = tail;
            remaining = head;
        } else {
            single_guard = remaining;
        }

        // <guard> == <lower> <= x < <upper>
        let bounds =
            get_single_guard(&single_guard, &quant_vars[quant_vars.len() - 1 - i].0, true)?;
        guarded_vars.insert(
            0,
            GuardedQuantifierVar {
                bounds,
                quant_var: quant_vars[quant_vars.len() - 1 - i].0.clone(),
                quant_type: quant_vars[quant_vars.len() - 1 - i].1.clone(),
            },
        );
    }

    Ok(GuardedQuantifierUnverified { guard_op: guard_op.clone(), body: body.clone(), guarded_vars })
}

/// Compiles the initialization, update statement, initial condition, and while loop condition for a single variable
fn compile_single_quant_var(
    ctx: &LocalCtx,
    var: &GuardedQuantifierVar,
) -> Result<(TokenStream2, TokenStream2, TokenStream2, TokenStream2), Error> {
    let quant_var = &var.quant_var;
    let quant_type = &var.quant_type;
    let is_char = match &**quant_type {
        Type::Path(type_path) => {
            type_path.path.segments.len() == 1
                && type_path.path.segments.first().unwrap().ident == "char"
        }
        _ => false,
    };

    let mut compiled_lower = compile_expr(ctx, &var.bounds.lower, VarMode::Owned, true)?;
    if let BinOp::Lt(..) = var.bounds.lower_op {
        compiled_lower = if is_char {
            quote! { char::from_u32(#compiled_lower as u32 + 1).unwrap(); }
        } else {
            quote! { #compiled_lower + 1 }
        };
    };
    let mut compiled_upper = compile_expr(ctx, &var.bounds.upper, VarMode::Owned, true)?;
    if let BinOp::Le(..) = var.bounds.upper_op {
        compiled_upper = if is_char {
            quote! { char::from_u32(#compiled_upper as u32 + 1).unwrap(); }
        } else {
            quote! { #compiled_upper + 1 }
        };
    };

    let lower = Ident::new(&format!("_lower_{}", quant_var), quant_var.span());
    let upper = Ident::new(&format!("_upper_{}", quant_var), quant_var.span());
    let cur = quant_var;

    let init = quote! {
        let #lower = #compiled_lower;
        let #upper = #compiled_upper;
        let mut #cur = #lower;
    };

    let update = if is_char {
        quote! { #cur = char::from_u32(#cur as u32 + 1).unwrap(); }
    } else {
        quote! { #cur += 1; }
    };

    let init_cond = quote! {
        #lower < #upper
    };

    let while_cond = quote! {
        #cur < #upper
    };

    Ok((init, update, init_cond, while_cond))
}

/// Compiles nested loops for the guarded variables, given the quantifier op (exists/forall), body expression, and guard operator (&&/==>)
fn compile_guarded_quant_loops_unverified(
    ctx: &LocalCtx,
    op: &UnOp,
    expr: &Expr,
    guard_op: &BinOp,
    body: &Expr,
    guarded_vars: &Vec<GuardedQuantifierVar>,
) -> Result<TokenStream2, Error> {
    let (init, update, init_cond, while_cond) = compile_single_quant_var(ctx, &guarded_vars[0])?;

    let mut body_ctx = ctx.clone();
    body_ctx.add(guarded_vars[0].quant_var.clone(), VarMode::Owned);
    let compiled_body;
    if guarded_vars.len() == 1 {
        let compiled_body_expr = compile_expr(&body_ctx, &body, VarMode::Ref, true)?;
        compiled_body = match op {
            UnOp::Forall(..) => quote! {
                if !(#compiled_body_expr) {
                    _res = false;
                    break;
                }
            },
            UnOp::Exists(..) => quote! {
                if #compiled_body_expr {
                    _res = true;
                    break;
                }
            },
            _ => {
                return Err(Error::new_spanned(
                    expr,
                    "Unsupported quantifier expression.\n".to_owned()
                        + UNSUPPORTED_QUANTIFIER_ERROR_MSG,
                ));
            }
        }
    } else {
        let mut next_vars = guarded_vars.clone();
        next_vars.remove(0);
        let compiled_inner = compile_guarded_quant_loops_unverified(
            &body_ctx, op, expr, guard_op, body, &next_vars,
        )?;
        compiled_body = match op {
            UnOp::Forall(..) => quote! {
                #compiled_inner
                if !_res {
                    break;
                }
            },
            UnOp::Exists(..) => quote! {
                #compiled_inner
                if _res {
                    break;
                }
            },
            _ => {
                return Err(Error::new_spanned(
                    expr,
                    "Unsupported quantifier expression.\n".to_owned()
                        + UNSUPPORTED_QUANTIFIER_ERROR_MSG,
                ));
            }
        }
    }

    match (op, guard_op) {
        (UnOp::Forall(..), BinOp::Imply(..)) => Ok(quote! {
            {
                #init

                if #init_cond {
                    while #while_cond
                    {
                        #compiled_body
                        #update
                    }
                }
            }
        }),
        (UnOp::Exists(..), BinOp::And(..)) => Ok(quote! {
            {
                #init

                if #init_cond {
                    while #while_cond
                    {
                        #compiled_body
                        #update
                    }
                }
            }
        }),
        _ => Err(Error::new_spanned(
            expr,
            "Unsupported quantifier expression.\n".to_owned() + UNSUPPORTED_QUANTIFIER_ERROR_MSG,
        )),
    }
}

/// Compiles some forms of forall/exists quantifiers to loops.
fn compile_guarded_quant_unverified(
    ctx: &LocalCtx,
    op: &UnOp,
    expr: &Expr,
) -> Result<TokenStream2, Error> {
    // Quantified variables and the body of the quantifier expression
    // is expected to be described as a closure.
    let Expr::Closure(closure) = expr else {
        return Err(Error::new_spanned(
            expr,
            "Ill-formed quantifier expression.\n".to_owned() + UNSUPPORTED_QUANTIFIER_ERROR_MSG,
        ));
    };

    // TODO: support other forms of quantifiers
    let quant = get_guarded_range_quant_unverified(closure)?;

    let loops = compile_guarded_quant_loops_unverified(
        ctx,
        op,
        expr,
        &quant.guard_op,
        &quant.body,
        &quant.guarded_vars,
    )?;

    match op {
        UnOp::Forall(..) => Ok(quote! {
            {
                let mut _res = true;

                #loops

                _res
            }
        }),
        UnOp::Exists(..) => Ok(quote! {
            {
                let mut _res = false;

                #loops

                _res
            }
        }),
        _ => Err(Error::new_spanned(
            expr,
            "Unsupported quantifier expression.\n".to_owned() + UNSUPPORTED_QUANTIFIER_ERROR_MSG,
        )),
    }
}

/// Compiles an expression
///
/// Suppose the original expression has (spec) type `T`
/// the exec expression returned from this function should
/// have the type
/// - `T::ExecRefType<'_>` if mode is `VarMode::Ref`
/// - `T::ExecOwnedType` if mode is `VarMode::Owned`
fn compile_expr(
    ctx: &LocalCtx,
    expr: &Expr,
    mode: VarMode,
    unverified: bool,
) -> Result<TokenStream2, Error> {
    let vstd = crate::syntax::Vstd(Span::call_site());
    let expr_ts = match expr {
        Expr::Lit(lit) => match &lit.lit {
            Lit::Str(..) => match mode {
                VarMode::Ref => quote! { #lit },
                VarMode::Owned => quote! { #lit.to_string() },
            },

            // Same owned/borrowed types for these cases
            Lit::Byte(..) | Lit::Char(..) | Lit::Int(..) | Lit::Float(..) | Lit::Bool(..) => {
                quote! { #lit }
            }

            _ => return Err(Error::new_spanned(lit, "unsupported literal")),
        },

        // Blocks have the owned type, so we need to
        // convert back a reference again
        Expr::Block(expr_block) => {
            let block_expr = compile_block(ctx, &expr_block.block, unverified)?;

            match mode {
                VarMode::Ref => quote! { #block_expr.get_ref() },
                VarMode::Owned => quote! { #block_expr }, // block already have the owned mode
            }
        }

        // Macro invocations get passed through
        // except for the case of `seq![...]` => `&[...]`
        Expr::Macro(expr_macro) => {
            if is_path_eq(&expr_macro.mac.path, &["seq"]) {
                let spec_args = &expr_macro.mac.tokens;

                // Parse the seq! macro call arguments
                let args = verus_syn::parse2::<Exprs>(spec_args.clone())?;

                // Compile each argument
                let args = args
                    .0
                    .iter()
                    .map(|arg| compile_expr(ctx, arg, VarMode::Owned, unverified))
                    .collect::<Result<Vec<_>, Error>>()?;

                // We need to convert each argument to the owned type
                let owned = quote! { {
                    let v = vec![ #(#args),* ];
                    // Sometimes required for proving functional correctness
                    assert(v.deep_view() == seq![ #spec_args ]);
                    v
                } };

                match mode {
                    VarMode::Ref => quote! { #owned.get_ref() },
                    VarMode::Owned => owned,
                }
            } else {
                // TODO: typing?
                quote! { #expr_macro }
            }
        }

        Expr::Paren(expr_paren) => {
            let inner = compile_expr(ctx, &expr_paren.expr, mode, unverified)?;
            quote! { #inner } // we'll insert the parenthesis in the end
        }

        Expr::Field(expr_field) => {
            // The base of a field is always get as a reference
            // since we want to avoid partially moving the base
            let expr = compile_expr(ctx, &expr_field.base, VarMode::Ref, unverified)?;
            let field = &expr_field.member;
            // By default, x.y have the owned type of field y
            // so we need to take the reference and convert it
            // into the ref type
            match mode {
                VarMode::Ref => quote! { (&#expr.#field).get_ref() },

                // Basically clone the field
                VarMode::Owned => quote! { (&#expr.#field).get_ref().get_owned() },
            }
        }

        // A constant such as `<u8>::MAX`, which has the borrowed type, as `u8::MAX`
        Expr::Path(expr_path) if is_qualified_primitive_constant(expr_path) => match mode {
            VarMode::Ref => quote! { #expr_path },
            VarMode::Owned => quote! { #expr_path.get_owned() },
        },

        // If the variable is a local variable
        // we need to convert it into ref type;
        // otherwise if it is a parameter,
        // we can directly use it
        Expr::Path(expr_path) => {
            reject_qself(&expr_path.qself)?;
            let (new_path, kind) = compile_expr_path(ctx, &expr_path.path, None)?;

            match kind {
                ExprPathKind::Local(local_mode) => match (local_mode, mode) {
                    // Borrowed type should be structural, so we can just copy
                    (VarMode::Ref, VarMode::Ref) => quote! { #new_path },
                    (VarMode::Ref, VarMode::Owned) => quote! { (#new_path).get_owned() },
                    (VarMode::Owned, VarMode::Ref) => quote! { (#new_path).get_ref() },

                    // We still need to clone in this case, since
                    // we don't want to move the variable
                    (VarMode::Owned, VarMode::Owned) => quote! { #new_path.get_ref().get_owned() },
                },

                ExprPathKind::StructOrEnum => match mode {
                    VarMode::Ref => quote! { #new_path.get_ref() },
                    VarMode::Owned => quote! { #new_path },
                },

                // We assume that constants (e.g. usize::MAX)
                // have the borrowed type
                ExprPathKind::Constant => match mode {
                    VarMode::Ref => quote! { #new_path },
                    VarMode::Owned => quote! { #new_path.get_owned() },
                },

                _ => return Err(Error::new_spanned(expr_path, "unsupported path expression")),
            }
        }

        // Currently we only support binary operators
        // on arithmetic and boolean types
        //
        // Since these types have ExecSpecType::ExecRefType<'_>
        // being the same as ExecSpecType::ExecOwnedType (see vstd::exec_spec),
        // we can just apply the operator directly
        //
        // We also support equality (TODO)
        Expr::Binary(expr_binary) => match &expr_binary.op {
            // `bool` has the same owned and borrowed types, so no need to convert here
            BinOp::Eq(..) => {
                let left = compile_expr(ctx, &expr_binary.left, VarMode::Ref, unverified)?;
                let right = compile_expr(ctx, &expr_binary.right, VarMode::Ref, unverified)?;
                quote! { #vstd::contrib::exec_spec::deep_eq(#left, #right) }
            }

            BinOp::Ne(..) => {
                let left = compile_expr(ctx, &expr_binary.left, VarMode::Ref, unverified)?;
                let right = compile_expr(ctx, &expr_binary.right, VarMode::Ref, unverified)?;
                quote! { !#vstd::contrib::exec_spec::deep_eq(#left, #right) }
            }

            // TODO
            // BinOp::BigEq(..) => todo!(),
            // BinOp::BigNe(..) => todo!(),
            // BinOp::ExtEq(..) => todo!(),
            // BinOp::ExtNe(..) => todo!(),
            // BinOp::ExtDeepEq(..) => todo!(),
            // BinOp::ExtDeepNe(..) => todo!(),

            // Assuming these return integer/boolean types
            // which have the same owned and borrowed types
            // so no need to convert with get_ref/get_owned
            BinOp::Add(..)
            | BinOp::Sub(..)
            | BinOp::Mul(..)
            | BinOp::Div(..)
            | BinOp::Rem(..)
            | BinOp::And(..)
            | BinOp::Or(..)
            | BinOp::BitXor(..)
            | BinOp::BitAnd(..)
            | BinOp::BitOr(..)
            | BinOp::Shl(..)
            | BinOp::Shr(..)
            | BinOp::Lt(..)
            | BinOp::Le(..)
            | BinOp::Ge(..)
            | BinOp::Gt(..) => {
                let op = &expr_binary.op;
                let left = compile_expr(ctx, &expr_binary.left, VarMode::Ref, unverified)?;
                let right = compile_expr(ctx, &expr_binary.right, VarMode::Ref, unverified)?;

                quote! { #left #op #right }
            }

            // `a ==> b` to `!a || b`
            BinOp::Imply(..) => {
                let left = compile_expr(ctx, &expr_binary.left, VarMode::Ref, unverified)?;
                let right = compile_expr(ctx, &expr_binary.right, VarMode::Ref, unverified)?;
                quote! { !(#left) || (#right) }
            }

            // `a <== b` to `!b || a`
            BinOp::Exply(..) => {
                let left = compile_expr(ctx, &expr_binary.left, VarMode::Ref, unverified)?;
                let right = compile_expr(ctx, &expr_binary.right, VarMode::Ref, unverified)?;
                quote! { !(#right) || (#left) }
            }

            // `a <==> b` to `a == b`
            BinOp::Equiv(..) => {
                let left = compile_expr(ctx, &expr_binary.left, VarMode::Ref, unverified)?;
                let right = compile_expr(ctx, &expr_binary.right, VarMode::Ref, unverified)?;
                quote! { #vstd::contrib::exec_spec::deep_eq(#left, #right) }
            }

            // Spec-level equality forms, lowered to `deep_eq`
            //
            //   `===`   BigEq      -- non-extensional spec eq
            //   `=~=`   ExtEq      -- extensional eq (e.g. slice deep view)
            //   `=~~=`  ExtDeepEq  -- deep extensional eq
            //   `!==`   BigNe
            //   `!~=`   ExtNe
            //   `!~~=`  ExtDeepNe
            BinOp::BigEq(..) | BinOp::ExtEq(..) | BinOp::ExtDeepEq(..) => {
                let left = compile_expr(ctx, &expr_binary.left, VarMode::Ref, unverified)?;
                let right = compile_expr(ctx, &expr_binary.right, VarMode::Ref, unverified)?;
                quote! { #vstd::contrib::exec_spec::deep_eq(#left, #right) }
            }

            BinOp::BigNe(..) | BinOp::ExtNe(..) | BinOp::ExtDeepNe(..) => {
                let left = compile_expr(ctx, &expr_binary.left, VarMode::Ref, unverified)?;
                let right = compile_expr(ctx, &expr_binary.right, VarMode::Ref, unverified)?;
                quote! { !#vstd::contrib::exec_spec::deep_eq(#left, #right) }
            }

            // No plan to support
            // BinOp::AddAssign(plus_eq) => todo!(),
            // BinOp::SubAssign(minus_eq) => todo!(),
            // BinOp::MulAssign(star_eq) => todo!(),
            // BinOp::DivAssign(slash_eq) => todo!(),
            // BinOp::RemAssign(percent_eq) => todo!(),
            // BinOp::BitXorAssign(caret_eq) => todo!(),
            // BinOp::BitAndAssign(and_eq) => todo!(),
            // BinOp::BitOrAssign(or_eq) => todo!(),
            // BinOp::ShlAssign(shl_eq) => todo!(),
            // BinOp::ShrAssign(shr_eq) => todo!(),
            _ => return Err(Error::new_spanned(expr_binary, "unsupported binary operator")),
        },

        // `as T` for a primitive T will be preserved
        // `as int`/`as nat` will be removed
        // TODO: more strict checking here
        Expr::Cast(expr_cast) => match expr_cast.ty.as_ref() {
            Type::Path(type_path)
                if is_path_eq(&type_path.path, &["int"])
                    || is_path_eq(&type_path.path, &["nat"]) =>
            {
                compile_expr(ctx, &expr_cast.expr, mode, unverified)?
            }

            _ => {
                let typ = compile_type(&expr_cast.ty, TypeKind::Ref)?;
                let expr = compile_expr(ctx, &expr_cast.expr, mode, unverified)?;

                quote! {
                    (#expr as #typ)
                }
            }
        },

        Expr::If(expr_if) => {
            let cond = compile_expr(ctx, &expr_if.cond, VarMode::Ref, unverified)?;
            let then_branch = compile_block(ctx, &expr_if.then_branch, unverified)?;

            // let e = &expr_if.else_branch.as_ref().unwrap().1;
            // println!("???: {}", quote! { #e });

            let else_branch = compile_expr(
                ctx,
                &expr_if
                    .else_branch
                    .as_ref()
                    .ok_or(Error::new_spanned(
                        expr_if,
                        "else branch is required for if expression",
                    ))?
                    .1,
                VarMode::Owned, // to align with the owned type of then_branch
                unverified,
            )?;

            let owned = quote! {
                if #cond
                    #then_branch
                else {
                    #else_branch
                }
            };

            match mode {
                VarMode::Ref => quote! { #owned.get_ref() },
                VarMode::Owned => owned,
            }
        }

        // View expressions are ignored (e.g. "abc"@ => "abc")
        // TODO: more strict rules here
        Expr::View(view) => {
            let expr = compile_expr(ctx, &view.expr, mode, unverified)?;
            quote! { #expr }
        }

        // NOTE: this only supports indexing into Seq<T>
        // but NOT SpecString, whose exec version (String)
        // does not have a direct indexing operator
        Expr::Index(expr_index) => {
            let base = compile_expr(ctx, &expr_index.expr, VarMode::Ref, unverified)?;
            let index = compile_expr(ctx, &expr_index.index, VarMode::Ref, unverified)?;

            match mode {
                VarMode::Ref => quote! { #base.exec_index(#index).get_ref() },

                // Clone to avoid partial moves
                VarMode::Owned => quote! { #base.exec_index(#index).get_ref().get_owned() },
            }
        }

        // Only support unary arithmetic operators
        Expr::Unary(expr_unary) => match &expr_unary.op {
            UnOp::Neg(..) | UnOp::Not(..) => {
                let op = &expr_unary.op;
                let expr = compile_expr(ctx, &expr_unary.expr, VarMode::Ref, unverified)?;
                quote! { #op #expr }
            }
            UnOp::Deref(..) => {
                // compile the inner expression in owned mode, then re-borrow with
                // `get_ref()` if the caller wants a ref
                let inner = compile_expr(ctx, &expr_unary.expr, VarMode::Owned, unverified)?;
                match mode {
                    VarMode::Owned => quote! { #inner },
                    VarMode::Ref => quote! { #inner.get_ref() },
                }
            }
            UnOp::Forall(..) | UnOp::Exists(..) => {
                // todo - should support all features in both modes
                if unverified {
                    let compiled =
                        compile_guarded_quant_unverified(ctx, &expr_unary.op, &expr_unary.expr)?;
                    match mode {
                        VarMode::Ref => quote! { #compiled.get_ref() },
                        VarMode::Owned => compiled,
                    }
                } else {
                    let compiled =
                        compile_guarded_quant_verified(ctx, &expr_unary.op, &expr_unary.expr)?;
                    match mode {
                        VarMode::Ref => quote! { #compiled.get_ref() },
                        VarMode::Owned => compiled,
                    }
                }
            }
            // skip all compilation of proof blocks
            // todo - would proof blocks ever be needed?
            UnOp::Proof(..) => return Ok(TokenStream2::new()),
            _ => return Err(Error::new_spanned(expr_unary, "unsupported unary operator")),
        },

        Expr::BigAnd(big_and) => {
            let exprs = big_and
                .exprs
                .iter()
                .map(|e| compile_expr(ctx, &e.expr, VarMode::Ref, unverified))
                .collect::<Result<Vec<_>, Error>>()?;
            quote! { #((#exprs))&&* }
        }

        Expr::BigOr(big_or) => {
            let exprs = big_or
                .exprs
                .iter()
                .map(|e| compile_expr(ctx, &e.expr, VarMode::Ref, unverified))
                .collect::<Result<Vec<_>, Error>>()?;
            quote! { #((#exprs))||* }
        }

        // The current assumption is that the called
        // function has a corresponding exec version
        // with an "exec_" prefix
        // i.e. spec: foo, exec: exec_foo
        //
        // TODO: this assumption might be a bit brittle
        Expr::Call(expr_call) => {
            // Assume that the function is a path
            let Expr::Path(fn_path) = expr_call.func.as_ref() else {
                return Err(Error::new_spanned(expr_call, "unsupported callee"));
            };

            // Handling verus's `is_variant(<x>, "Variant")` builtin.
            // It has no exec companion, so the default rename to
            // `exec_is_variant` produces an unresolved-fn error.
            // Hence, we lower itt he same way as `x is Variant`
            if fn_path.path.segments.len() == 1
                && fn_path.path.segments[0].ident == "is_variant"
                && expr_call.args.len() == 2
            {
                let variant_name: Option<String> = match expr_call.args.iter().nth(1) {
                    Some(Expr::Lit(lit)) => {
                        if let verus_syn::Lit::Str(s) = &lit.lit {
                            Some(s.value())
                        } else {
                            None
                        }
                    }
                    _ => None,
                };
                if let Some(vname) = variant_name {
                    let recv_expr = expr_call.args.iter().next().unwrap();
                    // Compile the receiver as a Ref (it's typically
                    // `&Option<T>` etc. in spec form).
                    let recv = compile_expr(ctx, recv_expr, VarMode::Ref, unverified)?;
                    let owned = match vname.as_str() {
                        "Some" => quote! { ::core::matches!(#recv, Some(_)) },
                        "None" => quote! { ::core::matches!(#recv, None) },
                        "Ok" => quote! { ::core::matches!(#recv, Ok(_)) },
                        "Err" => quote! { ::core::matches!(#recv, Err(_)) },
                        _ => {
                            let method = format_ident!("exec_is_{}", vname);
                            quote! { #recv.#method() }
                        }
                    };
                    let result = match mode {
                        VarMode::Ref => quote! { #owned.get_ref() },
                        VarMode::Owned => owned,
                    };
                    return Ok(result);
                }
            }

            reject_qself(&fn_path.qself)?;
            let (exec_fn_path, kind) = compile_expr_path(ctx, &fn_path.path, None)?;

            let owned = match kind {
                // Struct/enums requires owned arguments
                ExprPathKind::StructOrEnum => {
                    let args = expr_call
                        .args
                        .iter()
                        .map(|arg| compile_expr(ctx, arg, VarMode::Owned, unverified))
                        .collect::<Result<Vec<_>, Error>>()?;
                    quote! { #exec_fn_path(#(#args),*) }
                }

                ExprPathKind::FnName => {
                    let args = expr_call
                        .args
                        .iter()
                        .map(|arg| compile_expr(ctx, arg, VarMode::Ref, unverified))
                        .collect::<Result<Vec<_>, Error>>()?;
                    quote! { #exec_fn_path(#(#args),*) }
                }

                _ => return Err(Error::new_spanned(expr_call, "unsupported callee path")),
            };

            match mode {
                VarMode::Ref => quote! { #owned.get_ref() },
                VarMode::Owned => owned,
            }
        }

        // We only permit a limited set of method calls
        Expr::MethodCall(expr_method_call) => match expr_method_call.method.to_string().as_str() {
            "len" => {
                let receiver =
                    compile_expr(ctx, &expr_method_call.receiver, VarMode::Ref, unverified)?;
                quote! { #receiver.exec_len() }
            }

            "dom" => {
                let receiver =
                    compile_expr(ctx, &expr_method_call.receiver, VarMode::Ref, unverified)?;
                match mode {
                    VarMode::Ref => quote! { #receiver.exec_dom().get_ref() },

                    // Clone to avoid partial moves
                    VarMode::Owned => quote! { #receiver.exec_dom().get_ref().get_owned() },
                }
            }

            "index" => {
                let base = compile_expr(ctx, &expr_method_call.receiver, VarMode::Ref, unverified)?;
                let index = compile_expr(
                    ctx,
                    &expr_method_call.args.last().unwrap(),
                    VarMode::Ref,
                    unverified,
                )?;

                match mode {
                    VarMode::Ref => quote! { #base.exec_index(#index).get_ref() },
                    VarMode::Owned => quote! { #base.exec_index(#index).get_ref().get_owned() },
                }
            }

            "drop_first" => {
                let receiver =
                    compile_expr(ctx, &expr_method_call.receiver, VarMode::Ref, unverified)?;

                match mode {
                    VarMode::Ref => quote! { #receiver.exec_drop_first() },
                    VarMode::Owned => quote! { #receiver.exec_drop_first().get_owned() },
                }
            }

            "drop_last" => {
                let receiver =
                    compile_expr(ctx, &expr_method_call.receiver, VarMode::Ref, unverified)?;

                match mode {
                    VarMode::Ref => quote! { #receiver.exec_drop_last() },
                    VarMode::Owned => quote! { #receiver.exec_drop_last().get_owned() },
                }
            }

            "add" => {
                let receiver =
                    compile_expr(ctx, &expr_method_call.receiver, VarMode::Ref, unverified)?;
                let arg = compile_expr(
                    ctx,
                    &expr_method_call.args.last().unwrap(),
                    VarMode::Ref,
                    unverified,
                )?;

                match mode {
                    VarMode::Ref => quote! { #receiver.exec_add(#arg).get_ref() },
                    VarMode::Owned => quote! { #receiver.exec_add(#arg).get_ref().get_owned() },
                }
            }

            "push" => {
                let receiver =
                    compile_expr(ctx, &expr_method_call.receiver, VarMode::Ref, unverified)?;
                let arg = compile_expr(
                    ctx,
                    &expr_method_call.args.last().unwrap(),
                    VarMode::Owned,
                    unverified,
                )?;

                match mode {
                    VarMode::Ref => quote! { #receiver.exec_push(#arg).get_ref() },
                    VarMode::Owned => quote! { #receiver.exec_push(#arg).get_ref().get_owned() },
                }
            }

            "update" => {
                let receiver =
                    compile_expr(ctx, &expr_method_call.receiver, VarMode::Ref, unverified)?;
                let index = compile_expr(
                    ctx,
                    &expr_method_call.args.first().unwrap(),
                    VarMode::Ref,
                    unverified,
                )?;
                let arg = compile_expr(
                    ctx,
                    &expr_method_call.args.last().unwrap(),
                    VarMode::Owned,
                    unverified,
                )?;

                match mode {
                    VarMode::Ref => quote! { #receiver.exec_update(#index, #arg).get_ref() },
                    VarMode::Owned => {
                        quote! { #receiver.exec_update(#index, #arg).get_ref().get_owned() }
                    }
                }
            }

            "subrange" => {
                let receiver =
                    compile_expr(ctx, &expr_method_call.receiver, VarMode::Ref, unverified)?;
                let arg1 = compile_expr(
                    ctx,
                    &expr_method_call.args.first().unwrap(),
                    VarMode::Ref,
                    unverified,
                )?;
                let arg2 = compile_expr(
                    ctx,
                    &expr_method_call.args.last().unwrap(),
                    VarMode::Ref,
                    unverified,
                )?;

                match mode {
                    VarMode::Ref => quote! { #receiver.exec_subrange(#arg1, #arg2) },
                    VarMode::Owned => quote! { #receiver.exec_subrange(#arg1, #arg2).get_owned() },
                }
            }

            "to_multiset" => {
                let receiver =
                    compile_expr(ctx, &expr_method_call.receiver, VarMode::Ref, unverified)?;

                match mode {
                    VarMode::Ref => quote! { #receiver.exec_to_multiset().get_ref() },
                    VarMode::Owned => quote! { #receiver.exec_to_multiset().get_ref().get_owned() },
                }
            }

            "take" => {
                let receiver =
                    compile_expr(ctx, &expr_method_call.receiver, VarMode::Ref, unverified)?;
                let arg = compile_expr(
                    ctx,
                    &expr_method_call.args.first().unwrap(),
                    VarMode::Ref,
                    unverified,
                )?;

                match mode {
                    VarMode::Ref => quote! { #receiver.exec_take(#arg) },
                    VarMode::Owned => quote! { #receiver.exec_take(#arg).get_owned() },
                }
            }

            "skip" => {
                let receiver =
                    compile_expr(ctx, &expr_method_call.receiver, VarMode::Ref, unverified)?;
                let arg = compile_expr(
                    ctx,
                    &expr_method_call.args.first().unwrap(),
                    VarMode::Ref,
                    unverified,
                )?;

                match mode {
                    VarMode::Ref => quote! { #receiver.exec_skip(#arg) },
                    VarMode::Owned => quote! { #receiver.exec_skip(#arg).get_owned() },
                }
            }

            "last" => {
                let receiver =
                    compile_expr(ctx, &expr_method_call.receiver, VarMode::Ref, unverified)?;

                match mode {
                    VarMode::Ref => quote! { #receiver.exec_last().get_ref() },
                    VarMode::Owned => quote! { #receiver.exec_last().get_ref().get_owned() },
                }
            }

            "first" => {
                let receiver =
                    compile_expr(ctx, &expr_method_call.receiver, VarMode::Ref, unverified)?;

                match mode {
                    VarMode::Ref => quote! { #receiver.exec_first().get_ref() },
                    VarMode::Owned => quote! { #receiver.exec_first().get_ref().get_owned() },
                }
            }

            "count" => {
                let base = compile_expr(ctx, &expr_method_call.receiver, VarMode::Ref, unverified)?;
                let value = compile_expr(
                    ctx,
                    &expr_method_call.args.first().unwrap(),
                    VarMode::Owned,
                    unverified,
                )?;

                match mode {
                    VarMode::Ref => quote! { #base.exec_count(#value) },
                    VarMode::Owned => quote! { #base.exec_count(#value) },
                }
            }

            "is_prefix_of" => {
                let receiver =
                    compile_expr(ctx, &expr_method_call.receiver, VarMode::Ref, unverified)?;
                let arg = compile_expr(
                    ctx,
                    &expr_method_call.args.first().unwrap(),
                    VarMode::Ref,
                    unverified,
                )?;

                match mode {
                    VarMode::Ref => quote! { #receiver.exec_is_prefix_of(#arg) },
                    VarMode::Owned => quote! { #receiver.exec_is_prefix_of(#arg) },
                }
            }

            "is_suffix_of" => {
                let receiver =
                    compile_expr(ctx, &expr_method_call.receiver, VarMode::Ref, unverified)?;
                let arg = compile_expr(
                    ctx,
                    &expr_method_call.args.first().unwrap(),
                    VarMode::Ref,
                    unverified,
                )?;

                match mode {
                    VarMode::Ref => quote! { #receiver.exec_is_suffix_of(#arg) },
                    VarMode::Owned => quote! { #receiver.exec_is_suffix_of(#arg) },
                }
            }

            "contains" => {
                let receiver =
                    compile_expr(ctx, &expr_method_call.receiver, VarMode::Ref, unverified)?;
                let arg = compile_expr(
                    ctx,
                    &expr_method_call.args.first().unwrap(),
                    VarMode::Owned,
                    unverified,
                )?;

                match mode {
                    VarMode::Ref => quote! { #receiver.exec_contains(#arg) },
                    VarMode::Owned => quote! { #receiver.exec_contains(#arg) },
                }
            }

            "get" => {
                let receiver =
                    compile_expr(ctx, &expr_method_call.receiver, VarMode::Ref, unverified)?;
                let arg = compile_expr(
                    ctx,
                    &expr_method_call.args.first().unwrap(),
                    VarMode::Owned,
                    unverified,
                )?;

                match mode {
                    VarMode::Ref => quote! { #receiver.exec_get(#arg).get_ref() },
                    VarMode::Owned => quote! { #receiver.exec_get(#arg).get_ref().get_owned() },
                }
            }

            "index_of" => {
                let receiver =
                    compile_expr(ctx, &expr_method_call.receiver, VarMode::Ref, unverified)?;
                let arg = compile_expr(
                    ctx,
                    &expr_method_call.args.first().unwrap(),
                    VarMode::Owned,
                    unverified,
                )?;

                match mode {
                    VarMode::Ref => quote! { #receiver.exec_index_of(#arg) },
                    VarMode::Owned => quote! { #receiver.exec_index_of(#arg) },
                }
            }

            "index_of_first" => {
                let receiver =
                    compile_expr(ctx, &expr_method_call.receiver, VarMode::Ref, unverified)?;
                let arg = compile_expr(
                    ctx,
                    &expr_method_call.args.first().unwrap(),
                    VarMode::Owned,
                    unverified,
                )?;

                match mode {
                    VarMode::Ref => quote! { #receiver.exec_index_of_first(#arg).get_ref() },
                    VarMode::Owned => {
                        quote! { #receiver.exec_index_of_first(#arg).get_ref().get_owned() }
                    }
                }
            }

            "index_of_last" => {
                let receiver =
                    compile_expr(ctx, &expr_method_call.receiver, VarMode::Ref, unverified)?;
                let arg = compile_expr(
                    ctx,
                    &expr_method_call.args.first().unwrap(),
                    VarMode::Owned,
                    unverified,
                )?;

                match mode {
                    VarMode::Ref => quote! { #receiver.exec_index_of_last(#arg).get_ref() },
                    VarMode::Owned => {
                        quote! { #receiver.exec_index_of_last(#arg).get_ref().get_owned() }
                    }
                }
            }

            "insert" => {
                let receiver =
                    compile_expr(ctx, &expr_method_call.receiver, VarMode::Ref, unverified)?;
                if expr_method_call.args.len() == 2 {
                    let arg1 = compile_expr(
                        ctx,
                        &expr_method_call.args.first().unwrap(),
                        VarMode::Owned,
                        unverified,
                    )?;
                    let arg2 = compile_expr(
                        ctx,
                        &expr_method_call.args.last().unwrap(),
                        VarMode::Owned,
                        unverified,
                    )?;

                    match mode {
                        VarMode::Ref => quote! { #receiver.exec_insert(#arg1, #arg2).get_ref() },
                        VarMode::Owned => {
                            quote! { #receiver.exec_insert(#arg1, #arg2).get_ref().get_owned() }
                        }
                    }
                } else {
                    let arg = compile_expr(
                        ctx,
                        &expr_method_call.args.first().unwrap(),
                        VarMode::Owned,
                        unverified,
                    )?;

                    match mode {
                        VarMode::Ref => quote! { #receiver.exec_insert(#arg).get_ref() },
                        VarMode::Owned => {
                            quote! { #receiver.exec_insert(#arg).get_ref().get_owned() }
                        }
                    }
                }
            }

            "remove" => {
                let receiver =
                    compile_expr(ctx, &expr_method_call.receiver, VarMode::Ref, unverified)?;
                let arg = compile_expr(
                    ctx,
                    &expr_method_call.args.first().unwrap(),
                    VarMode::Owned,
                    unverified,
                )?;

                match mode {
                    VarMode::Ref => quote! { #receiver.exec_remove(#arg).get_ref() },
                    VarMode::Owned => quote! { #receiver.exec_remove(#arg).get_ref().get_owned() },
                }
            }

            "intersect" => {
                let receiver =
                    compile_expr(ctx, &expr_method_call.receiver, VarMode::Ref, unverified)?;
                let arg = compile_expr(
                    ctx,
                    &expr_method_call.args.last().unwrap(),
                    VarMode::Ref,
                    unverified,
                )?;

                match mode {
                    VarMode::Ref => quote! { #receiver.exec_intersect(#arg).get_ref() },
                    VarMode::Owned => {
                        quote! { #receiver.exec_intersect(#arg).get_ref().get_owned() }
                    }
                }
            }

            "union" => {
                let receiver =
                    compile_expr(ctx, &expr_method_call.receiver, VarMode::Ref, unverified)?;
                let arg = compile_expr(
                    ctx,
                    &expr_method_call.args.last().unwrap(),
                    VarMode::Ref,
                    unverified,
                )?;

                match mode {
                    VarMode::Ref => quote! { #receiver.exec_union(#arg).get_ref() },
                    VarMode::Owned => quote! { #receiver.exec_union(#arg).get_ref().get_owned() },
                }
            }

            "difference" => {
                let receiver =
                    compile_expr(ctx, &expr_method_call.receiver, VarMode::Ref, unverified)?;
                let arg = compile_expr(
                    ctx,
                    &expr_method_call.args.last().unwrap(),
                    VarMode::Ref,
                    unverified,
                )?;

                match mode {
                    VarMode::Ref => quote! { #receiver.exec_difference(#arg).get_ref() },
                    VarMode::Owned => {
                        quote! { #receiver.exec_difference(#arg).get_ref().get_owned() }
                    }
                }
            }

            "sub" => {
                let receiver =
                    compile_expr(ctx, &expr_method_call.receiver, VarMode::Ref, unverified)?;
                let arg = compile_expr(
                    ctx,
                    &expr_method_call.args.first().unwrap(),
                    VarMode::Ref,
                    unverified,
                )?;

                match mode {
                    VarMode::Ref => quote! { #receiver.exec_sub(#arg).get_ref() },
                    VarMode::Owned => quote! { #receiver.exec_sub(#arg).get_ref().get_owned() },
                }
            }

            "unwrap" => {
                let receiver =
                    compile_expr(ctx, &expr_method_call.receiver, VarMode::Ref, unverified)?;

                match mode {
                    VarMode::Ref => quote! { #receiver.exec_unwrap().get_ref() },
                    VarMode::Owned => quote! { #receiver.exec_unwrap().get_ref().get_owned() },
                }
            }

            other => {
                // Fallthrough: unrecognized methods are rewritten from `recv.foo(args)`
                // to `recv.exec_foo(args)`, with `recv` and each arg compiled in `VarMode::Ref`
                // and the result adapted to the caller's mode.
                //
                // This matches the naming convention of what `compile_impl` emits for user-defined
                // spec methods on types compiled within the same `exec_spec` invocation, so this
                // resolves correctly when `foo` is one such method.
                //
                // If `foo` is genuinely unknown, rustc will report `no method named exec_foo`
                // at the original call site. The only soundness risk is a collision, where the
                // receiver's type is literally `exec_foo`.

                let receiver =
                    compile_expr(ctx, &expr_method_call.receiver, VarMode::Ref, unverified)?;
                let exec_method =
                    Ident::new(&format!("exec_{}", other), expr_method_call.method.span());
                let args = expr_method_call
                    .args
                    .iter()
                    .map(|arg| compile_expr(ctx, arg, VarMode::Ref, unverified))
                    .collect::<Result<Vec<_>, Error>>()?;

                let owned = quote! { #receiver.#exec_method(#(#args),*) };

                match mode {
                    VarMode::Ref => quote! { #owned.get_ref() },
                    VarMode::Owned => owned,
                }
            }
        },

        Expr::Match(expr_match) => {
            let expr = compile_expr(ctx, &expr_match.expr, VarMode::Ref, unverified)?;
            let arms = expr_match
                .arms
                .iter()
                .map(|arm| compile_match_arm(ctx, arm, unverified))
                .collect::<Result<Vec<_>, Error>>()?;

            let owned = quote! {
                match #expr {
                    #(#arms,)*
                }
            };

            match mode {
                VarMode::Ref => quote! { #owned.get_ref() },
                VarMode::Owned => owned,
            }
        }

        Expr::Tuple(expr_tuple) => {
            let exprs = expr_tuple
                .elems
                .iter()
                .map(|e| compile_expr(ctx, e, VarMode::Owned, unverified))
                .collect::<Result<Vec<_>, Error>>()?;

            match mode {
                VarMode::Ref => quote! { (#(#exprs),*).get_ref() },
                VarMode::Owned => quote! { (#(#exprs),*) },
            }
        }

        Expr::Struct(expr_struct) => {
            reject_qself(&expr_struct.qself)?;
            let (new_path, kind) =
                compile_expr_path(ctx, &expr_struct.path, Some(ExprPathKind::StructOrEnum))?;

            if kind != ExprPathKind::StructOrEnum {
                return Err(Error::new_spanned(expr_struct, "expected a struct or enum path"));
            }

            // Compile the fields
            let fields = expr_struct
                .fields
                .iter()
                .map(|field| {
                    let Member::Named(name) = &field.member else {
                        return Err(Error::new_spanned(
                            field,
                            "unsupported unamed field in struct expression",
                        ));
                    };
                    let value = compile_expr(ctx, &field.expr, VarMode::Owned, unverified)?;
                    Ok(quote! { #name: #value })
                })
                .collect::<Result<Vec<_>, Error>>()?;

            let owned = quote! {
                #new_path {
                    #(#fields,)*
                }
            };

            match mode {
                VarMode::Ref => quote! { #owned.get_ref() },
                VarMode::Owned => owned,
            }
        }

        // 1. `lhs matches pat ==> rhs` to `match lhs { pat => rhs, _ => true }`
        // 2. `lhs matches pat && rhs` to `match lhs { pat => rhs, _ => false }`
        // 3. `lhs matches pat` to `match lhs { pat => true, _ => false }`
        Expr::Matches(ExprMatches { lhs, pat, op_expr, .. }) => {
            let mut ctx = ctx.clone();
            let mut new_locals = Vec::new();
            let pat = compile_pattern(&mut ctx, pat, &mut new_locals)?;

            let lhs = compile_expr(&ctx, lhs, VarMode::Ref, unverified)?;

            let true_rhs = if let Some(MatchesOpExpr { rhs, .. }) = op_expr {
                let rhs = compile_expr(&ctx, rhs, VarMode::Owned, unverified)?;
                quote! { { #rhs } }
            } else {
                quote! { true }
            };

            let false_rhs = match op_expr {
                Some(MatchesOpExpr { op_token, .. }) => match op_token {
                    MatchesOpToken::Implies(..) => quote! { true },
                    MatchesOpToken::AndAnd(..) => quote! { false },
                    MatchesOpToken::BigAnd => quote! { false },
                },
                None => quote! { false },
            };

            let owned = quote! {
                match #lhs {
                    #pat => #true_rhs,
                    _ => #false_rhs,
                }
            };

            match mode {
                VarMode::Ref => quote! { #owned.get_ref() },
                VarMode::Owned => owned,
            }
        }

        // `expr is Variant`: dispatched to a generated `exec_is_<Variant>` method
        // on the Exec enum.
        Expr::Is(ExprIs { base, variant_ident, .. }) => {
            let base_compiled = compile_expr(ctx, base, VarMode::Ref, unverified)?;
            let owned = match variant_ident.to_string().as_str() {
                "Some" => quote_spanned! {variant_ident.span() =>
                    matches!(#base_compiled, Some(_))
                },
                "None" => quote_spanned! { variant_ident.span() =>
                    matches!(#base_compiled, None)
                },
                "Ok" => quote_spanned! { variant_ident.span() =>
                    matches!(#base_compiled, Ok(_))
                },
                "Err" => quote_spanned! { variant_ident.span() =>
                    matches!(#base_compiled, Err(_))
                },
                _ => {
                    let method =
                        Ident::new(&format!("exec_is_{}", variant_ident), variant_ident.span());
                    quote_spanned! { variant_ident.span() =>
                        #base_compiled.#method()
                    }
                }
            };
            match mode {
                VarMode::Ref => quote! { (#owned).get_ref() },
                VarMode::Owned => owned,
            }
        }

        // `expr isnt Variant`: negation of `Expr::Is`
        Expr::IsNot(ExprIsNot { base, variant_ident, .. }) => {
            let base_compiled = compile_expr(ctx, base, VarMode::Ref, unverified)?;
            let owned = match variant_ident.to_string().as_str() {
                "Some" => quote_spanned! {variant_ident.span() =>
                    !matches!(#base_compiled, Some(_))
                },
                "None" => quote_spanned! { variant_ident.span() =>
                    !matches!(#base_compiled, None)
                },
                "Ok" => quote_spanned! { variant_ident.span() =>
                    !matches!(#base_compiled, Ok(_))
                },
                "Err" => quote_spanned! { variant_ident.span() =>
                    !matches!(#base_compiled, Err(_))
                },
                _ => {
                    let method =
                        Ident::new(&format!("exec_is_{}", variant_ident), variant_ident.span());
                    quote_spanned! { variant_ident.span() =>
                        !#base_compiled.#method()
                    }
                }
            };
            match mode {
                VarMode::Ref => quote! { (#owned).get_ref() },
                VarMode::Owned => owned,
            }
        }

        // `expr->member` is dispatched to `exec_arrow_<member>`
        Expr::GetField(verus_syn::ExprGetField { base, member, .. }) => {
            let base_compiled = compile_expr(ctx, base, VarMode::Ref, unverified)?;
            let member_str = match member {
                verus_syn::Member::Named(id) => id.to_string(),
                verus_syn::Member::Unnamed(idx) => idx.index.to_string(),
            };
            let method = Ident::new(&format!("exec_arrow_{}", member_str), member.span());
            match mode {
                VarMode::Ref => quote! { #base_compiled.#method().get_ref() },
                VarMode::Owned => quote! { #base_compiled.#method().get_ref().get_owned() },
            }
        }

        // TODOs:
        // Expr::Let(expr_let) => todo!(),

        // Maybe TODOs:
        // Expr::Verbatim(token_stream) => todo!(),
        // Expr::Has(expr_has) => todo!(),
        // Expr::HasNot(expr_has_not) => todo!(),

        // No plan to support:
        // Expr::Array(expr_array) => todo!(),
        // Expr::Assign(expr_assign) => todo!(),
        // Expr::Async(expr_async) => todo!(),
        // Expr::Await(expr_await) => todo!(),
        // Expr::Break(expr_break) => todo!(),
        // Expr::Const(expr_const) => todo!(),
        // Expr::Continue(expr_continue) => todo!(),
        // Expr::ForLoop(expr_for_loop) => todo!(),
        // Expr::Group(expr_group) => todo!(),
        // Expr::Infer(expr_infer) => todo!(),
        // Expr::Loop(expr_loop) => todo!(),
        // Expr::Range(expr_range) => todo!(),
        // Expr::RawAddr(expr_raw_addr) => todo!(),
        // Expr::Reference(expr_reference) => todo!(),
        // Expr::Repeat(expr_repeat) => todo!(),
        // Expr::Return(expr_return) => todo!(),
        // Expr::Try(expr_try) => todo!(),
        // Expr::TryBlock(expr_try_block) => todo!(),
        // Expr::Unsafe(expr_unsafe) => todo!(),
        // Expr::While(expr_while) => todo!(),
        // Expr::Yield(expr_yield) => todo!(),
        // Expr::Assume(assume) => todo!(),
        // Expr::Assert(assert) => todo!(),
        // Expr::AssertForall(assert_forall) => todo!(),
        // Expr::RevealHide(reveal_hide) => todo!(),
        _ => return Err(Error::new_spanned(expr, "unsupported expression")),
    };

    // Wrap another token tree group
    // so that the outer layer won't override
    // the span of what's inside the group.
    // And also helps with clarifying associativity
    let expr_span = expr.span();
    let expr_ts = quote_spanned! { expr_span => (#expr_ts) };

    Ok(expr_ts)
}

/// Compiles a block.
///
/// TODO: to avoid issues of `temporary value dropped while borrowed`
/// the return value of a block has the owned type instead of the ref type
/// This might incur some performance overhead.
fn compile_block(ctx: &LocalCtx, block: &Block, unverified: bool) -> Result<TokenStream2, Error> {
    let mut ts = Vec::new();
    let mut ctx = ctx.clone();

    for stmt in &block.stmts {
        match stmt {
            // A local binding
            Stmt::Local(binding) => {
                // Reject `let tracked` / `let ghost` markers instead of
                // silently ignoring them.
                if let Some(tracked_token) = &binding.tracked {
                    return Err(Error::new_spanned(
                        tracked_token,
                        "`let tracked` is not supported by exec_spec: \
                         tracked bindings are proof-mode artifacts with no executable \
                         counterpart",
                    ));
                }
                if let Some(ghost_token) = &binding.ghost {
                    return Err(Error::new_spanned(
                        ghost_token,
                        "`let ghost` is not supported in exec_spec",
                    ));
                }

                let (var, typ) = get_simple_pat(&binding.pat)?;

                if typ.is_some() {
                    return Err(Error::new_spanned(binding, "typed local variables not supported"));
                }

                let Some(local_init) = &binding.init else {
                    return Err(Error::new_spanned(
                        stmt,
                        "unsupported let statement without initializer",
                    ));
                };

                let expr = compile_expr(&ctx, &local_init.expr, VarMode::Owned, unverified)?;

                ctx.add(var.clone(), VarMode::Owned);
                ts.push(quote! { let #var = #expr; });
            }

            // NOTE: this is expected to be the last expression
            Stmt::Expr(expr, ..) => {
                let expr = compile_expr(&ctx, expr, VarMode::Owned, unverified)?;
                ts.push(quote! { #expr });
            }

            _ => return Err(Error::new_spanned(stmt, "unsupported statement")),
        }
    }

    Ok(quote! { { #(#ts)* } })
}

/// Recursively sets the span of all tokens in a token stream to the given one.
fn respan(input: TokenStream2, span: Span) -> TokenStream2 {
    input
        .into_iter()
        .map(|mut tt| {
            if let TokenTree::Group(g) = tt {
                let mut new_g = Group::new(g.delimiter(), respan(g.stream(), span));
                new_g.set_span(span);
                TokenTree::Group(new_g)
            } else {
                tt.set_span(span);
                tt
            }
        })
        .collect()
}

/// Compiles a spec function into an exec function.
fn compile_spec_fn(item_fn: &ItemFn, unverified: bool) -> Result<TokenStream2, Error> {
    if let FnMode::Spec(..) = &item_fn.sig.mode {
    } else {
        return Err(Error::new_spanned(
            item_fn,
            if unverified {
                "The exec_spec_unverified! macro only supports spec functions"
            } else {
                "The exec_spec_verified! macro only supports spec functions"
            },
        ));
    }

    let mut ctx = LocalCtx::new(&item_fn.sig.ident);

    let sig = compile_sig(&mut ctx, &item_fn.sig, &item_fn.vis, None, unverified)?;
    let body = compile_block(&ctx, &item_fn.block, unverified)?;

    // Generate all promised trigger functions
    let trigger_fns = ctx
        .trigger_fns
        .borrow()
        .iter()
        .map(|(name, typ)| {
            Ok(quote! {
                uninterp spec fn #name(x: #typ);
            })
        })
        .collect::<Result<Vec<_>, Error>>()?;

    let span = item_fn.span();
    Ok(quote_spanned! { span =>
        #item_fn

        #(#trigger_fns)*

        #[allow(unused_parens)]
        #[allow(non_shorthand_field_patterns)]
        #[verifier::loop_isolation(false)]
        #sig #body
    })
}

/// Compiles an impl block. Each spec method becomes an exec method on the corresponding
/// `Exec<T>` type. The original impl block is preserved verbatim so verification still
/// sees the original spec methods.
fn compile_impl(item_impl: &ItemImpl, unverified: bool) -> Result<TokenStream2, Error> {
    if !item_impl.generics.params.is_empty() {
        return Err(Error::new_spanned(&item_impl.generics, "generics not supported"));
    }
    if item_impl.trait_.is_some() {
        return Err(Error::new_spanned(
            &item_impl.impl_token,
            "trait impls not supported in exec_spec",
        ));
    }

    // Self type must be a single-segment path naming a user-defined struct/enum.
    let self_ty_ident = match item_impl.self_ty.as_ref() {
        Type::Path(type_path)
            if type_path.qself.is_none() && type_path.path.segments.len() == 1 =>
        {
            type_path.path.segments[0].ident.clone()
        }
        _ => {
            return Err(Error::new_spanned(
                &item_impl.self_ty,
                "exec_spec impl Self type must be a single named type",
            ));
        }
    };
    let exec_self_ty = Ident::new(&format!("Exec{}", self_ty_ident), self_ty_ident.span());

    let mut exec_methods = Vec::new();
    for impl_item in &item_impl.items {
        match impl_item {
            ImplItem::Fn(impl_fn) => {
                if !matches!(impl_fn.sig.mode, FnMode::Spec(..)) {
                    return Err(Error::new_spanned(
                        impl_fn,
                        if unverified {
                            "The exec_spec_unverified! macro only supports spec methods in impl blocks"
                        } else {
                            "The exec_spec_verified! macro only supports spec methods in impl blocks"
                        },
                    ));
                }

                let mut ctx = LocalCtx::new(&impl_fn.sig.ident);
                let sig = compile_sig(
                    &mut ctx,
                    &impl_fn.sig,
                    &impl_fn.vis,
                    Some(&self_ty_ident),
                    unverified,
                )?;
                let body = compile_block(&ctx, &impl_fn.block, unverified)?;

                let trigger_fns = ctx
                    .trigger_fns
                    .borrow()
                    .iter()
                    .map(|(name, typ)| {
                        quote! {
                            uninterp spec fn #name(x: #typ);
                        }
                    })
                    .collect::<Vec<_>>();

                let span = impl_fn.span();
                exec_methods.push(quote_spanned! { span =>
                    #(#trigger_fns)*

                    #[allow(unused_parens)]
                    #[allow(non_shorthand_field_patterns)]
                    #[verifier::loop_isolation(false)]
                    #sig #body
                });
            }
            _ => {
                return Err(Error::new_spanned(
                    impl_item,
                    "only spec method items are supported in exec_spec impl blocks",
                ));
            }
        }
    }

    let span = item_impl.span();
    Ok(quote_spanned! { span =>
        #item_impl

        impl #exec_self_ty {
            #(#exec_methods)*
        }
    })
}

/// Compiles a fn/struct/enum/impl item.
fn compile_item(item: Item, unverified: bool) -> Result<TokenStream2, Error> {
    match item {
        Item::Fn(item_fn) => compile_spec_fn(&item_fn, unverified),
        Item::Struct(item_struct) => compile_struct(&item_struct),
        Item::Enum(item_enum) => compile_enum(&item_enum),
        Item::Impl(item_impl) => compile_impl(&item_impl, unverified),
        _ => Err(Error::new_spanned(item, "unsupported item")),
    }
}

struct ExecSpecTypeInput {
    is_ref: bool,
    typ: Type,
}

impl Parse for ExecSpecTypeInput {
    fn parse(input: ParseStream) -> verus_syn::parse::Result<ExecSpecTypeInput> {
        let is_ref = input.parse::<Option<verus_syn::Token![ref]>>()?.is_some();
        let typ = input.parse()?;
        Ok(ExecSpecTypeInput { is_ref, typ })
    }
}

pub fn exec_spec_type(input: TokenStream) -> TokenStream {
    let ExecSpecTypeInput { is_ref, typ } = parse_macro_input!(input as ExecSpecTypeInput);
    let ctx = if is_ref { TypeKind::Ref } else { TypeKind::Owned };
    match compile_type(&typ, ctx) {
        Ok(ts) => ts.into(),
        Err(err) => err.to_compile_error().into(),
    }
}

/// Parses and compiles a list of items.
pub fn exec_spec(input: TokenStream, unverified: bool) -> TokenStream {
    let items = parse_macro_input!(input as Items);
    let res = items
        .0
        .into_iter()
        .map(|item| match compile_item(item, unverified) {
            Ok(ts) => Ok(ts),
            Err(err) => Err(err.to_compile_error().into()),
        })
        .collect::<Result<Vec<_>, _>>();

    match res {
        Ok(ts) => quote_vstd! { vstd =>
            #vstd::prelude::verus! { #(#ts)* }
        }
        .into(),
        Err(err) => err,
    }
}
