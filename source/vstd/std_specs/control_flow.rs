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
// `Residual` is a `const trait`, which `verus!` can't parse.
#[verifier::external_trait_specification]
pub trait ExResidual<O>: Sized {
    type ExternalTraitSpecificationFor: core::ops::Residual<O>;
}

/// The result of `?` need not have a canonical representation.
// Built under `verus_verify_core` too: its spec extension `TrySpec` is part of vstd's API,
// used by vstd's specs and its impls for std types, and by rustlib.
#[verifier::external_trait_specification]
#[verifier::external_trait_extension(TrySpec via TrySpecImpl)]
pub trait ExTry: FromResidual<Self::Residual> {
    type ExternalTraitSpecificationFor: Try;

    type Output;

    type Residual: core::ops::Residual<Self::Output>;

    /// Whether `branch` may unwind for this value.
    #[cfg_attr(verus_verify_core, verus::trusted)]
    spec fn may_unwind(&self) -> bool;

    /// The result of `branch` matches its functional spec
    spec fn branch_model_is_valid() -> bool;

    #[cfg_attr(verus_verify_core, verus::trusted)]
    spec fn branch_model(self) -> ControlFlow<Self::Residual, Self::Output> where Self: Sized;

    #[cfg_attr(verus_verify_core, verus::trusted)]
    fn branch(self) -> (ret: ControlFlow<Self::Residual, Self::Output>) where Self: Sized
        ensures
            Self::branch_model_is_valid() ==> ret == Self::branch_model(self),
        no_unwind when !self.may_unwind()
    ;

    #[cfg_attr(verus_verify_core, verus::trusted)]
    fn from_output(output: Self::Output) -> Self where Self: Sized;
}

// Built under `verus_verify_core` too: its spec extension `FromResidualSpec` is part of vstd's API,
// used by vstd's specs and its impls for std types, and by rustlib.
#[verifier::external_trait_specification]
#[verifier::external_trait_extension(FromResidualSpec via FromResidualSpecImpl)]
pub trait ExFromResidual<R> {
    type ExternalTraitSpecificationFor: FromResidual<R>;

    /// Whether converting this residual may unwind.
    spec fn may_unwind(residual: &R) -> bool;

    #[cfg_attr(verus_verify_core, verus::trusted)]
    fn from_residual(residual: R) -> Self where Self: Sized
        no_unwind when !Self::may_unwind(&residual)
    ;
}

/// We can provide stronger guarantees for types that obey these laws
#[cfg_attr(verus_verify_core, verus::trusted)]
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

// The `Try` and `FromResidual` specs below are built under `verus_verify_core` too,
// since rustlib can't verify them yet:
// the `Try` and `FromResidual` impls are `const impl`s, which `verus!` can't parse.
#[cfg_attr(verus_verify_core, verus::trusted)]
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

#[cfg_attr(verus_verify_core, verus::trusted)]
pub assume_specification<T, E>[ Result::<T, E>::from_output ](
    output: <Result<T, E> as Try>::Output,
) -> (ret: Result<T, E>)
    ensures
        ret == Ok(output),
;

#[cfg_attr(verus_verify_core, verus::trusted)]
pub assume_specification<T>[ Option::<T>::from_output ](output: <Option<T> as Try>::Output) -> (ret:
    Option<T>)
    ensures
        ret == Some(output),
;

#[cfg_attr(verus_verify_core, verus::trusted)]
pub assume_specification<B, C>[ ControlFlow::<B, C>::from_output ](
    output: <ControlFlow<B, C> as Try>::Output,
) -> (ret: ControlFlow<B, C>)
    ensures
        ret == ControlFlow::Continue(output),
;

#[cfg_attr(verus_verify_core, verus::trusted)]
pub assume_specification<B, C>[ ControlFlow::<B, C>::branch ](cf: ControlFlow<B, C>) -> (ret:
    ControlFlow<<ControlFlow<B, C> as Try>::Residual, <ControlFlow<B, C> as Try>::Output>)
    ensures
        ret == match cf {
            ControlFlow::Continue(output) => ControlFlow::Continue(output),
            ControlFlow::Break(residual) => ControlFlow::Break(ControlFlow::Break(residual)),
        },
;

#[cfg_attr(verus_verify_core, verus::trusted)]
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

#[cfg_attr(verus_verify_core, verus::trusted)]
pub assume_specification<T>[ Option::<T>::from_residual ](option: Option<Infallible>) -> (option2:
    Option<T>)
    ensures
        option.is_none(),
        option2.is_none(),
;

#[cfg_attr(verus_verify_core, verus::trusted)]
pub assume_specification<B, C>[ ControlFlow::<B, C>::from_residual ](
    residual: ControlFlow<B, Infallible>,
) -> (ret: ControlFlow<B, C>)
    ensures
        match residual {
            ControlFlow::Break(value) => ret == ControlFlow::Break(value),
            ControlFlow::Continue(_) => false,
        },
;

#[cfg_attr(verus_verify_core, verus::trusted)]
pub uninterp spec fn spec_from<S, T>(value: T, ret: S) -> bool;

// `spec_from_blanket_identity` and `spec_from_from_spec` are built under `verus_verify_core` too:
// they're about vstd's uninterpreted `spec_from`, which rustlib can't prove anything about.
#[cfg_attr(verus_verify_core, verus::trusted)]
pub broadcast axiom fn spec_from_blanket_identity<T>(t: T, s: T)
    ensures
        #[trigger] spec_from::<T, T>(t, s) ==> t == s,
;

#[cfg_attr(verus_verify_core, verus::trusted)]
pub broadcast axiom fn spec_from_from_spec<S: FromSpec<T>, T>(t: T, s: S)
    ensures
        #[trigger] spec_from::<S, T>(t, s) && <S as FromSpec<T>>::obeys_from_spec()
            ==> <S as FromSpec<T>>::from_spec(t) == s,
;

// Built under `verus_verify_core` too,
// since rustlib doesn't verify this yet.
#[cfg_attr(verus_verify_core, verus::trusted)]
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
