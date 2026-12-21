use super::super::prelude::*;
use super::convert::FromSpec;
use core::convert::Infallible;
use core::ops::ControlFlow;
use core::ops::FromResidual;
use core::ops::Try;

verus! {

#[cfg(not(verus_verify_core))]
#[verifier::external_type_specification]
#[verifier::accept_recursive_types(B)]
#[verifier::reject_recursive_types_in_ground_variants(C)]
pub struct ExControlFlow<B, C>(ControlFlow<B, C>);

// Built under `verus_verify_core` too, since rustlib can't verify this yet:
// when rustlib declares `Residual` (with its `TryType`), Verus reports a cyclic self-reference
// between each `Try` impl's `Residual` and the matching `Residual` impl's `TryType`.
#[verifier::external_trait_specification]
pub trait ExResidual<O>: Sized {
    type ExternalTraitSpecificationFor: core::ops::Residual<O>;
}

/// The result of `?` need not have a canonical representation.
// Built under `verus_verify_core` too, since rustlib can't verify this yet:
// `external_trait_extension` only works on external trait specifications.
#[verifier::external_trait_specification]
#[verifier::external_trait_extension(TrySpec via TrySpecImpl)]
pub trait ExTry: FromResidual<Self::Residual> {
    type ExternalTraitSpecificationFor: Try;

    type Output;

    type Residual: core::ops::Residual<Self::Output>;

    /// Whether `branch` may unwind for this value.
    spec fn may_unwind(&self) -> bool;

    /// The result of `branch` matches its functional spec
    spec fn branch_model_is_valid() -> bool;

    spec fn branch_model(self) -> ControlFlow<Self::Residual, Self::Output> where Self: Sized;

    fn branch(self) -> (ret: ControlFlow<Self::Residual, Self::Output>) where Self: Sized
        ensures
            Self::branch_model_is_valid() ==> ret == Self::branch_model(self),
        no_unwind when !self.may_unwind()
    ;

    fn from_output(output: Self::Output) -> Self where Self: Sized;
}

// Built under `verus_verify_core` too, since rustlib can't verify this yet:
// `external_trait_extension` only works on external trait specifications.
#[verifier::external_trait_specification]
#[verifier::external_trait_extension(FromResidualSpec via FromResidualSpecImpl)]
pub trait ExFromResidual<R> {
    type ExternalTraitSpecificationFor: FromResidual<R>;

    /// Whether converting this residual may unwind.
    spec fn may_unwind(residual: &R) -> bool;

    fn from_residual(residual: R) -> Self where Self: Sized
        no_unwind when !Self::may_unwind(&residual)
    ;
}

/// We can provide stronger guarantees for types that obey these laws
#[verifier::prophetic]
pub open spec fn try_laws<R: Try>() -> bool {
    &&& R::branch_model_is_valid()
    &&& forall|output: R::Output, result: R| #[trigger]
        R::from_output.ensures((output,), result) ==> R::branch_model(result)
            == ControlFlow::Continue(output)
    &&& forall|residual: R::Residual, result: R| #[trigger]
        <R as FromResidual<R::Residual>>::from_residual.ensures((residual,), result)
            ==> R::branch_model(result) == ControlFlow::Break(residual)
}

impl<T> TrySpecImpl for Option<T> {
    open spec fn may_unwind(&self) -> bool {
        false
    }

    open spec fn branch_model_is_valid() -> bool {
        true
    }

    open spec fn branch_model(self) -> ControlFlow<Self::Residual, Self::Output> {
        match self {
            Some(v) => ControlFlow::Continue(v),
            None => ControlFlow::Break(None),
        }
    }
}

impl<T, E> TrySpecImpl for Result<T, E> {
    open spec fn may_unwind(&self) -> bool {
        false
    }

    open spec fn branch_model_is_valid() -> bool {
        true
    }

    open spec fn branch_model(self) -> ControlFlow<Self::Residual, Self::Output> {
        match self {
            Ok(v) => ControlFlow::Continue(v),
            Err(e) => ControlFlow::Break(Err(e)),
        }
    }
}

impl<B, C> TrySpecImpl for ControlFlow<B, C> {
    open spec fn may_unwind(&self) -> bool {
        false
    }

    open spec fn branch_model_is_valid() -> bool {
        true
    }

    open spec fn branch_model(self) -> ControlFlow<Self::Residual, Self::Output> {
        match self {
            ControlFlow::Continue(v) => ControlFlow::Continue(v),
            ControlFlow::Break(e) => ControlFlow::Break(ControlFlow::Break(e)),
        }
    }
}

impl<T> FromResidualSpecImpl<Option<Infallible>> for Option<T> {
    open spec fn may_unwind(residual: &Option<Infallible>) -> bool {
        false
    }
}

impl<B, C> FromResidualSpecImpl<ControlFlow<B, Infallible>> for ControlFlow<B, C> {
    open spec fn may_unwind(residual: &ControlFlow<B, Infallible>) -> bool {
        false
    }
}

impl<T, E, F: From<E>> FromResidualSpecImpl<Result<Infallible, E>> for Result<T, F> {
    open spec fn may_unwind(residual: &Result<Infallible, E>) -> bool {
        // The error conversion may unwind.
        true
    }
}

pub broadcast proof fn lemma_option_try_laws<T>()
    ensures
        #[trigger] try_laws::<Option<T>>(),
{
}

pub broadcast proof fn lemma_result_try_laws<T, E>()
    ensures
        #[trigger] try_laws::<Result<T, E>>(),
{
    broadcast use spec_from_blanket_identity;

}

pub broadcast proof fn lemma_control_flow_try_laws<B, C>()
    ensures
        #[trigger] try_laws::<ControlFlow<B, C>>(),
{
}

#[cfg(not(verus_verify_core))]  // verified in rustlib
pub assume_specification<T, E>[ Result::<T, E>::branch ](result: Result<T, E>) -> (cf: ControlFlow<
    <Result<T, E> as Try>::Residual,
    <Result<T, E> as Try>::Output,
>)
    ensures
        cf == match result {
            Ok(v) => ControlFlow::Continue(v),
            Err(e) => ControlFlow::Break(Err(e)),
        },
;

#[cfg(not(verus_verify_core))]  // verified in rustlib
pub assume_specification<T, E>[ Result::<T, E>::from_output ](
    output: <Result<T, E> as Try>::Output,
) -> (ret: Result<T, E>)
    ensures
        ret == Ok(output),
;

#[cfg(not(verus_verify_core))]  // verified in rustlib
pub assume_specification<T>[ Option::<T>::from_output ](output: <Option<T> as Try>::Output) -> (ret:
    Option<T>)
    ensures
        ret == Some(output),
;

#[cfg(not(verus_verify_core))]  // verified in rustlib
pub assume_specification<B, C>[ ControlFlow::<B, C>::from_output ](
    output: <ControlFlow<B, C> as Try>::Output,
) -> (ret: ControlFlow<B, C>)
    ensures
        ret == ControlFlow::Continue(output),
;

#[cfg(not(verus_verify_core))]  // verified in rustlib
pub assume_specification<B, C>[ ControlFlow::<B, C>::branch ](cf: ControlFlow<B, C>) -> (ret:
    ControlFlow<<ControlFlow<B, C> as Try>::Residual, <ControlFlow<B, C> as Try>::Output>)
    ensures
        ret == match cf {
            ControlFlow::Continue(output) => ControlFlow::Continue(output),
            ControlFlow::Break(residual) => ControlFlow::Break(ControlFlow::Break(residual)),
        },
;

#[cfg(not(verus_verify_core))]  // verified in rustlib
pub assume_specification<T>[ Option::<T>::branch ](option: Option<T>) -> (cf: ControlFlow<
    <Option<T> as Try>::Residual,
    <Option<T> as Try>::Output,
>)
    ensures
        cf == match option {
            Some(v) => ControlFlow::Continue(v),
            None => ControlFlow::Break(None),
        },
;

// The `from_residual` specs below are built under `verus_verify_core` too,
// since rustlib can't verify them yet:
// they rule out the residual's `Some(!)` / `Continue(!)` variant,
// but Verus treats `!` as an inhabited type.
pub assume_specification<T>[ Option::<T>::from_residual ](option: Option<Infallible>) -> (option2:
    Option<T>)
    ensures
        option.is_none(),
        option2.is_none(),
;

pub assume_specification<B, C>[ ControlFlow::<B, C>::from_residual ](
    residual: ControlFlow<B, Infallible>,
) -> (ret: ControlFlow<B, C>)
    ensures
        match residual {
            ControlFlow::Break(value) => ret == ControlFlow::Break(value),
            ControlFlow::Continue(_) => false,
        },
;

pub uninterp spec fn spec_from<S, T>(value: T, ret: S) -> bool;

pub broadcast axiom fn spec_from_blanket_identity<T>(t: T, s: T)
    ensures
        #[trigger] spec_from::<T, T>(t, s) ==> t == s,
;

pub broadcast axiom fn spec_from_from_spec<S: FromSpec<T>, T>(t: T, s: S)
    ensures
        #[trigger] spec_from::<S, T>(t, s) && <S as FromSpec<T>>::obeys_from_spec()
            ==> <S as FromSpec<T>>::from_spec(t) == s,
;

// Built under `verus_verify_core` too, since rustlib can't verify this yet:
// it rules out the residual's `Ok(!)` variant, but Verus treats `!` as an inhabited type,
// and `spec_from` is uninterpreted.
pub assume_specification<T, E, F: From<E>>[ Result::<T, F>::from_residual ](
    result: Result<Infallible, E>,
) -> (result2: Result<T, F>)
    ensures
        match (result, result2) {
            (Err(e), Err(e2)) => spec_from::<F, E>(e, e2) && call_ensures(F::from, (e,), e2),
            _ => false,
        },
;

pub broadcast group group_control_flow_axioms {
    spec_from_blanket_identity,
    spec_from_from_spec,
    lemma_option_try_laws,
    lemma_result_try_laws,
    lemma_control_flow_try_laws,
}

} // verus!
