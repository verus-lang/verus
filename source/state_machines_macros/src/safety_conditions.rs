use crate::ast::{AssertProof, SimplStmt, SplitKind};
use crate::to_relation::emit_match;
use quote::{quote, quote_spanned};
use verus_syn::{Expr, Ident, Type};

// Given a transition, we convert it into a lemma that will create the correct
// verification conditions for its 'assert' statement.
//
// For example, a transition, written in our state machine DSL:
//
//     require(A);
//     assert(B);
//
// would turn into Verus code:
//
//     assume(A);
//     assert(B);
//
// If the resulting sequence of statements passes verification, one can conclude that
// the 'weak' version of the transition is equivalent to the 'strong' version
// (conditional on the invariant holding).
//
// Notably, this wouldn't actually be safe Verus code for a user to produce;
// it doesn't produce a lemma that would be callable as it would be if it had requires/ensures,
// so this only makes sense as long as we're willing to "trust" the macro expansion code.
//
// Still, it's a very easy transformation to do, and doesn't require us to write even
// more weakest-precondition-esque conditions than we already do, so it's what I'm going
// with for now.

pub fn safety_condition_body(sops: &Vec<SimplStmt>) -> Option<Expr> {
    match safety_condition_body_simpl_vec(sops) {
        None => None,
        Some(e) => {
            let mut ids = Vec::new();
            get_assigns_simpl_vec(sops, &mut ids);

            let mut t = proc_macro2::TokenStream::new();
            for (ident, typ) in ids {
                t.extend(quote! { #[allow(unused_mut)] let mut #ident: #typ; });
            }
            t.extend(quote! { #e });
            Some(Expr::Verbatim(t))
        }
    }
}

fn safety_condition_body_simpl_vec(sops: &Vec<SimplStmt>) -> Option<Expr> {
    let mut h = Vec::new();
    for (i, t) in sops.iter().enumerate() {
        let is_last = i == sops.len() - 1;
        if let Some(q) = safety_condition_body_simpl(t, is_last) {
            h.push(q);
        }
    }
    if h.len() > 0 { Some(Expr::Verbatim(quote! { #(#h)* })) } else { None }
}

fn safety_condition_body_simpl(sop: &SimplStmt, let_skip_brace: bool) -> Option<Expr> {
    match sop {
        SimplStmt::Let(span, pat, None, v, child, _) => {
            let t = safety_condition_body_simpl_vec(child);
            if let_skip_brace {
                Some(Expr::Verbatim(quote_spanned! {*span =>
                    let #pat = #v; #t
                }))
            } else {
                Some(Expr::Verbatim(quote_spanned! {*span =>
                    { let #pat = #v; #t }
                }))
            }
        }
        SimplStmt::Let(span, pat, Some(ty), v, child, _) => {
            let t = safety_condition_body_simpl_vec(child);
            if let_skip_brace {
                Some(Expr::Verbatim(quote_spanned! {*span =>
                    let #pat: #ty = #v; #t
                }))
            } else {
                Some(Expr::Verbatim(quote_spanned! {*span =>
                    { let #pat: #ty = #v; #t }
                }))
            }
        }
        SimplStmt::Split(span, split_kind, es, _) => match &**split_kind {
            SplitKind::If(cond) => {
                assert!(es.len() == 2);
                let t1 = safety_condition_body_simpl_vec(&es[0].1);
                let t2 = safety_condition_body_simpl_vec(&es[1].1);
                match (t1, t2) {
                    (None, None) => None,
                    (Some(e), None) => Some(Expr::Verbatim(quote_spanned! {*span =>
                        if #cond {
                            #e
                        }
                    })),
                    (None, Some(e)) => Some(Expr::Verbatim(quote_spanned! {*span =>
                        if #cond {
                        } else {
                            #e
                        }
                    })),
                    (Some(e1), Some(e2)) => Some(Expr::Verbatim(quote_spanned! {*span =>
                        if #cond {
                            #e1
                        } else {
                            #e2
                        }
                    })),
                }
            }
            SplitKind::Match(match_e, arms) => {
                let cases: Vec<Option<Expr>> =
                    es.iter().map(|e| safety_condition_body_simpl_vec(&e.1)).collect();
                if cases.iter().any(|c| c.is_some()) {
                    // Any case which is empty will just look like
                    //      `... => { }`
                    Some(emit_match(*span, match_e, arms, &cases))
                } else {
                    None
                }
            }
            _ => {
                panic!("should SplitKind should have been translated out");
            }
        },
        SimplStmt::Require(span, e) => {
            // Keep the attribute on the macro's call-site span (not the user's `*span`) so
            // `check_no_hand_written_internal_attrs` recognizes it as macro-generated.
            let no_cheating_exempt = quote! { #[verus::internal(no_cheating_exempt)] };
            Some(Expr::Verbatim(quote_spanned_vstd! {vstd, *span =>
                #no_cheating_exempt
                #vstd::prelude::assume_(#e);
            }))
        }
        SimplStmt::PostCondition(_span, _e, _reason) => None,
        SimplStmt::Assert(span, e, AssertProof { proof: None, error_msg }) => {
            let assert_fn = Ident::new(error_msg, *span);
            Some(Expr::Verbatim(quote_spanned_vstd! {vstd, *span =>
                #vstd::state_machine_internal::#assert_fn(#e);
            }))
        }
        SimplStmt::Assert(span, e, AssertProof { proof: Some(proof), error_msg }) => {
            let assert_fn = Ident::new(error_msg, *span);
            Some(Expr::Verbatim(quote_spanned_vstd! {vstd, *span =>
                assert(#e) by {
                    #proof
                    #vstd::state_machine_internal::#assert_fn(#e);
                };
            }))
        }
        SimplStmt::Assign(span, iden, _ty, e, _prelude) => {
            Some(Expr::Verbatim(quote_spanned! {*span =>
                #iden = #e;
            }))
        }
    }
}

/// Returns true if there are any 'assert' statements.
pub fn has_any_assert_simpl_vec(sops: &Vec<SimplStmt>) -> bool {
    for sop in sops.iter() {
        if has_any_assert_simpl(sop) {
            return true;
        }
    }
    false
}

pub fn has_any_assert_simpl(sop: &SimplStmt) -> bool {
    match sop {
        SimplStmt::Let(_, _, _, _, child, _) => has_any_assert_simpl_vec(child),
        SimplStmt::Split(_span, _cond, es, _) => {
            for e in es {
                if has_any_assert_simpl_vec(&e.1) {
                    return true;
                }
            }
            false
        }
        SimplStmt::Require(..) => false,
        SimplStmt::PostCondition(..) => false,
        SimplStmt::Assert(..) => true,
        SimplStmt::Assign(..) => false,
    }
}

fn get_assigns_simpl_vec(sops: &Vec<SimplStmt>, out: &mut Vec<(Ident, Box<Type>)>) {
    for sop in sops.iter() {
        get_assigns_simpl(sop, out);
    }
}

fn get_assigns_simpl(sop: &SimplStmt, out: &mut Vec<(Ident, Box<Type>)>) {
    match sop {
        SimplStmt::Let(_, _, _, _, child, _) => get_assigns_simpl_vec(child, out),
        SimplStmt::Split(_span, _cond, es, _) => {
            for e in es {
                get_assigns_simpl_vec(&e.1, out);
            }
        }
        SimplStmt::Require(..) => {}
        SimplStmt::PostCondition(..) => {}
        SimplStmt::Assert(..) => {}
        SimplStmt::Assign(_span, iden, ty, _e, _prelude) => {
            if out.iter().all(|(i, _)| i != iden) {
                out.push((iden.clone(), (*ty).clone()));
            }
        }
    }
}
