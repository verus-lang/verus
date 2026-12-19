use crate::internal_attrs::VERUS_INTERNAL;
use std::collections::HashMap;

#[cfg(verus_keep_ghost)]
use verus_syn::parse_macro_input;

use verus_syn::{Ident, Item, ItemEnum, spanned::Spanned};

use crate::EraseGhost;

use quote::{quote, quote_spanned};

#[cfg(verus_keep_ghost)]
use quote::TokenStreamExt;

#[cfg(verus_keep_ghost)]
pub(crate) fn attribute_verus_enum_synthesize(
    erase_ghost: &EraseGhost,
    _attr: proc_macro::TokenStream,
    stream: proc_macro::TokenStream,
) -> proc_macro::TokenStream {
    use quote::ToTokens;
    let rejoined_stream = crate::syntax::rejoin_tokens(stream.clone());
    let mut enum_: ItemEnum = parse_macro_input!(rejoined_stream as ItemEnum);

    let mut new_stream = proc_macro2::TokenStream::new();

    let stream: proc_macro2::TokenStream = stream.into();
    new_stream.append_all(stream);
    if let Some(item) = visit_item_enum_synthesize(erase_ghost, &mut enum_) {
        item.to_tokens(&mut new_stream)
    }

    proc_macro::TokenStream::from(new_stream)
}

#[cfg(not(verus_keep_ghost))]
pub(crate) fn attribute_verus_enum_synthesize(
    _erase_ghost: &EraseGhost,
    _attr: proc_macro::TokenStream,
    stream: proc_macro::TokenStream,
) -> proc_macro::TokenStream {
    stream
}

/// The condition under which rustc keeps an item with these attributes after cfg expansion,
/// from its `#[cfg(p)]` (`p`) and `#[cfg_attr(q, .., cfg(p), ..)]` (`any(not(q), p)`: rustc
/// applies the attributes of a `cfg_attr` only if its condition holds), also nested. `None`:
/// the item is always kept. A `cfg_attr` that does not parse is left to rustc to report.
pub(crate) fn cfg_condition(attrs: &[verus_syn::Attribute]) -> Option<proc_macro2::TokenStream> {
    fn meta_condition(meta: &verus_syn::Meta) -> Option<proc_macro2::TokenStream> {
        use verus_syn::parse::{ParseStream, Parser};
        use verus_syn::punctuated::Punctuated;
        use verus_syn::{Meta, Token};
        match meta {
            Meta::List(list) if list.path.is_ident("cfg") => Some(list.tokens.clone()),
            Meta::List(list) if list.path.is_ident("cfg_attr") => {
                let parser = |input: ParseStream| {
                    let mut condition = proc_macro2::TokenStream::new();
                    while !input.peek(Token![,]) {
                        condition.extend([input.parse::<proc_macro2::TokenTree>()?]);
                    }
                    input.parse::<Token![,]>()?;
                    let nested = Punctuated::<Meta, Token![,]>::parse_terminated(input)?;
                    Ok((condition, nested))
                };
                let (condition, nested) = parser.parse2(list.tokens.clone()).ok()?;
                let inner: Vec<_> = nested.iter().filter_map(meta_condition).collect();
                if inner.is_empty() {
                    None
                } else {
                    Some(quote! { any(not(#condition), all(#(#inner),*)) })
                }
            }
            _ => None,
        }
    }
    let conds: Vec<_> = attrs.iter().filter_map(|a| meta_condition(&a.meta)).collect();
    if conds.is_empty() { None } else { Some(quote! { all(#(#conds),*) }) }
}

/// `cfg_condition` for attributes parsed with `syn`
pub(crate) fn cfg_condition_syn(attrs: &[syn::Attribute]) -> Option<proc_macro2::TokenStream> {
    use quote::ToTokens;
    let attrs: Vec<verus_syn::Attribute> = attrs
        .iter()
        .filter_map(|a| {
            let meta = verus_syn::parse2::<verus_syn::Meta>(a.meta.to_token_stream()).ok()?;
            Some(verus_syn::Attribute {
                pound_token: Default::default(),
                style: verus_syn::AttrStyle::Outer,
                bracket_token: Default::default(),
                meta,
            })
        })
        .collect();
    cfg_condition(&attrs)
}

/// The `#[cfg(..)]` for an accessor that exists if any of `conds` holds (each `None`: always)
pub(crate) fn cfg_any(conds: &[Option<proc_macro2::TokenStream>]) -> proc_macro2::TokenStream {
    if conds.iter().any(|c| c.is_none()) {
        return quote! {};
    }
    let conds = conds.iter().map(|c| c.as_ref().unwrap());
    quote! { #[cfg(any(#(#conds),*))] }
}

pub(crate) fn visit_item_enum_synthesize(
    erase_ghost: &EraseGhost,
    enum_: &mut ItemEnum,
) -> Option<Item> {
    let mut allow_inconsistent_fields = false;

    enum_.attrs.retain(|attr| {
        if let verus_syn::AttrStyle::Outer = attr.style {
            match &attr.path().segments.iter().map(|x| &x.ident).collect::<Vec<_>>()[..] {
                #[allow(clippy::cmp_owned)] // There is no other way to compare an Ident
                [attr_name] if attr_name.to_string() == "allow" => match &attr.meta {
                    verus_syn::Meta::List(list)
                        if list.tokens.to_string() == "inconsistent_fields" =>
                    {
                        allow_inconsistent_fields = true;
                        return false;
                    }
                    _ => {}
                },
                _ => (),
            }
        }
        true
    });

    if erase_ghost.erase_all() {
        return None;
    }

    #[derive(PartialEq, Eq, Hash, Debug, Clone)]
    enum FieldName {
        Named(verus_syn::Ident),
        Unnamed(usize),
    }

    #[derive(PartialEq, Eq, Debug, Clone)]
    struct FieldInfo {
        ty: verus_syn::Type,
        vis: verus_syn::Visibility,
    }

    impl FieldInfo {
        fn from(field: &verus_syn::Field) -> FieldInfo {
            FieldInfo { ty: field.ty.clone(), vis: field.vis.clone() }
        }
    }

    // A variant or field under `#[cfg(..)]` may not exist after cfg expansion, and the types it
    // names may not resolve then: each accessor exists exactly when one of the variants (and
    // fields) it reads does (`cfg_condition`).
    type Cond = Option<proc_macro2::TokenStream>;
    let and = |a: &Cond, b: Cond| -> Cond {
        match (a, b) {
            (None, b) => b,
            (Some(a), None) => Some(a.clone()),
            (Some(a), Some(b)) => Some(quote! { all(#a, #b) }),
        }
    };
    let mut direct_fields: HashMap<FieldName, (FieldInfo, Vec<(Ident, Cond)>)> = HashMap::new();
    // emit the methods in declaration order, so the output is deterministic
    let mut field_order: Vec<FieldName> = Vec::new();
    let mut all_fields: Vec<(Ident, FieldName, FieldInfo, Cond)> = Vec::new();
    let mut invalid_fields: Vec<Ident> = Vec::new();
    for variant in &enum_.variants {
        let variant_cond = cfg_condition(&variant.attrs);
        match &variant.fields {
            verus_syn::Fields::Named(named) => {
                for field in &named.named {
                    let ident = field.ident.as_ref().expect("named field").clone();
                    let name = FieldName::Named(ident.clone());
                    let info = FieldInfo::from(field);
                    let cond = and(&variant_cond, cfg_condition(&field.attrs));
                    use std::collections::hash_map::Entry;
                    match direct_fields.entry(name.clone()) {
                        Entry::Occupied(mut occ) => {
                            if occ.get().0 != info {
                                occ.remove_entry();
                                invalid_fields.push(ident);
                            } else {
                                occ.get_mut().1.push((variant.ident.clone(), cond.clone()));
                            }
                        }
                        Entry::Vacant(vac) => {
                            if !field_order.contains(&name) {
                                field_order.push(name.clone());
                            }
                            vac.insert((info.clone(), vec![(variant.ident.clone(), cond.clone())]));
                        }
                    }
                    all_fields.push((variant.ident.clone(), name.clone(), info, cond));
                }
            }
            // The position of a tuple field depends on which fields before it exist, so a tuple
            // variant with a cfg-gated field gets no accessors.
            verus_syn::Fields::Unnamed(unnamed)
                if unnamed.unnamed.iter().any(|f| cfg_condition(&f.attrs).is_some()) => {}
            verus_syn::Fields::Unnamed(unnamed) => {
                for (i, field) in unnamed.unnamed.iter().enumerate() {
                    let name = FieldName::Unnamed(i);
                    let info = FieldInfo::from(field);
                    let cond = variant_cond.clone();
                    use std::collections::hash_map::Entry;
                    match direct_fields.entry(name.clone()) {
                        Entry::Occupied(mut occ) => {
                            if occ.get().0 != info {
                                occ.remove_entry();
                            } else {
                                occ.get_mut().1.push((variant.ident.clone(), cond.clone()));
                            }
                        }
                        Entry::Vacant(vac) => {
                            if !field_order.contains(&name) {
                                field_order.push(name.clone());
                            }
                            vac.insert((info.clone(), vec![(variant.ident.clone(), cond.clone())]));
                        }
                    }
                    all_fields.push((variant.ident.clone(), name.clone(), info, cond));
                }
            }
            verus_syn::Fields::Unit => {}
        }
    }

    #[cfg(verus_keep_ghost)]
    if !erase_ghost.erase() && !allow_inconsistent_fields {
        for invalid_field in invalid_fields {
            proc_macro::Diagnostic::spanned(enum_.span().unwrap(), proc_macro::Level::Warning, {
                format!("field `{}` has inconsistent type or visibility in different variants\n->{} syntax will not be available for this field\nuse #[allow(inconsistent_fields)] on the struct to silence the warnign", invalid_field, invalid_field)
            }).emit();
        }
    }

    let enum_vis_pub = !matches!(enum_.vis, verus_syn::Visibility::Inherited);
    if direct_fields.len() != 0 || all_fields.len() != 0 {
        let enum_ident = &enum_.ident;
        let methods_direct = field_order
            .iter()
            .filter_map(|name| direct_fields.get(name).map(|v| (name, v)))
            .map(|(name, (info, variants))| {
                let method_ident = match name {
                    FieldName::Named(named) => quote::format_ident!("arrow_{}", named),
                    FieldName::Unnamed(unnamed) => {
                        quote::format_ident!("arrow_{}", unnamed)
                    }
                };
                let field_str = match name {
                    FieldName::Named(named) => named.to_string(),
                    FieldName::Unnamed(unnamed) => unnamed.to_string(),
                };
                let ty_ = &info.ty;
                let vis = enum_.vis.clone();

                let publish = if enum_vis_pub {
                    quote! {
                        #[verus::internal(open)]
                    }
                } else {
                    quote! {}
                };

                assert!(!variants.is_empty());
                let single = |variant: &Ident, cfg: proc_macro2::TokenStream| {
                    let variant_ident = variant.to_string();
                    quote_spanned_builtin! { verus_builtin, enum_.span() =>
                        #cfg
                        #[cfg(verus_keep_ghost)]
                        #[allow(non_snake_case)]
                        #[#VERUS_INTERNAL(verus_macro)]
                        #[#VERUS_INTERNAL(spec)]
                        #[verifier::inline]
                        #publish
                        #vis fn #method_ident(self) -> #ty_ {
                            #verus_builtin::recommends([#verus_builtin::is_variant(&self, #variant_ident)]);
                            #verus_builtin::get_variant_field(self, #variant_ident, #field_str)
                        }
                    }
                };
                let many = |cfg: proc_macro2::TokenStream| {
                    quote_spanned! { enum_.span() =>
                        #cfg
                        #[cfg(verus_keep_ghost)]
                        #[allow(non_snake_case)]
                        #[#VERUS_INTERNAL(verus_macro)]
                        #[#VERUS_INTERNAL(spec)]
                        #[#VERUS_INTERNAL(get_field_many_variants)]
                        #[verifier::external]
                        #publish
                        #vis fn #method_ident(self) -> #ty_ {
                            ::core::unimplemented!()
                        }
                    }
                };
                if variants.len() == 1 {
                    single(&variants[0].0, cfg_any(&[variants[0].1.clone()]))
                } else if variants.iter().all(|(_, c)| c.is_none()) {
                    many(quote! {})
                } else {
                    // Which variants exist is known only after cfg expansion: the accessor of the
                    // one variant that exists, or the one for several (`all()` is true)
                    let conds: Vec<proc_macro2::TokenStream> = variants
                        .iter()
                        .map(|(_, c)| c.clone().unwrap_or_else(|| quote! { all() }))
                        .collect();
                    let mut out = proc_macro2::TokenStream::new();
                    for (i, (variant, _)) in variants.iter().enumerate() {
                        let ci = &conds[i];
                        let others = conds.iter().enumerate().filter(|(j, _)| *j != i).map(|(_, c)| c);
                        out.extend(single(variant, quote! { #[cfg(all(#ci, not(any(#(#others),*))))] }));
                    }
                    let mut pairs = Vec::new();
                    for i in 0..conds.len() {
                        for j in i + 1..conds.len() {
                            let (ci, cj) = (&conds[i], &conds[j]);
                            pairs.push(quote! { all(#ci, #cj) });
                        }
                    }
                    out.extend(many(quote! { #[cfg(any(#(#pairs),*))] }));
                    out
                }
            })
            .collect::<proc_macro2::TokenStream>();

        let methods_all = all_fields
            .iter()
            .map(|(variant, name, info, cond)| {
                let method_ident = match name {
                    FieldName::Named(named) => {
                        quote::format_ident!("arrow_{}_{}", variant, named)
                    }
                    FieldName::Unnamed(unnamed) => {
                        quote::format_ident!("arrow_{}_{}", variant, unnamed)
                    }
                };
                let field_str = match name {
                    FieldName::Named(named) => named.to_string(),
                    FieldName::Unnamed(unnamed) => unnamed.to_string(),
                };
                let ty_ = &info.ty;
                let vis = enum_.vis.clone();

                let publish = if enum_vis_pub {
                    quote! {
                        #[verus::internal(open)]
                    }
                } else {
                    quote! {}
                };

                let variant_ident = variant.to_string();
                let cfg = cfg_any(std::slice::from_ref(cond));
                quote_spanned_builtin! { verus_builtin, enum_.span() =>
                    #cfg
                    #[cfg(verus_keep_ghost)]
                    #[allow(non_snake_case)]
                    #[#VERUS_INTERNAL(verus_macro)]
                    #[#VERUS_INTERNAL(spec)]
                    #[verifier::inline]
                    #publish
                    #vis fn #method_ident(self) -> #ty_ {
                        #verus_builtin::recommends([#verus_builtin::is_variant(&self, #variant_ident)]);
                        #verus_builtin::get_variant_field(self, #variant_ident, #field_str)
                    }
                }
            })
            .collect::<proc_macro2::TokenStream>();

        let mut methods = methods_direct;
        methods.extend(methods_all.into_iter());

        let (impl_generics, ty_generics, where_clause) = enum_.generics.split_for_impl();
        // inherit the enum's trust
        let trust_attrs: Vec<_> = enum_
            .attrs
            .iter()
            .filter(|attr| {
                let segs: Vec<String> =
                    attr.path().segments.iter().map(|s| s.ident.to_string()).collect();
                segs == ["verus", "trusted"] || segs == ["verus", "untrusted"]
            })
            .collect();
        // the accessors exist exactly when the enum does
        let enum_cfg = cfg_any(&[cfg_condition(&enum_.attrs)]);
        Some(Item::Verbatim(quote_spanned! { enum_.span() =>
            #(#trust_attrs)*
            #enum_cfg
            #[#VERUS_INTERNAL(verus_macro)]
            impl #impl_generics #enum_ident #ty_generics #where_clause {
                #methods
            }
        }))
    } else {
        None
    }
}
