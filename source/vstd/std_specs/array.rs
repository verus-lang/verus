use super::super::prelude::*;
use super::iter::IteratorSpec;

verus! {

// array == array
#[cfg(not(verus_verify_core))]  // not verified in rustlib yet
pub assume_specification<T: PartialEq<U>, U, const N: usize>[ <[T; N] as PartialEq<[U; N]>>::eq ](
    left: &[T; N],
    right: &[U; N],
) -> bool
;

impl<T, U, const N: usize> super::cmp::PartialEqSpecImpl<[U; N]> for [T; N] where
    T: PartialEq<U> + super::cmp::PartialEqSpec<U>,
 {
    open spec fn obeys_eq_spec() -> bool {
        <T as super::cmp::PartialEqSpec<U>>::obeys_eq_spec()
    }

    open spec fn eq_spec(&self, other: &[U; N]) -> bool {
        forall|i: int|
            #![auto]
            0 <= i < N ==> <T as super::cmp::PartialEqSpec<U>>::eq_spec(&self@[i], &other@[i])
    }
}

// slice ref == array
#[cfg(not(verus_verify_core))]  // not verified in rustlib yet
pub assume_specification<'a, T: PartialEq<U>, U, const N: usize>[ <&'a [T] as PartialEq<
    [U; N],
>>::eq ](left: &&'a [T], right: &[U; N]) -> bool
;

impl<'a, T, U, const N: usize> super::cmp::PartialEqSpecImpl<[U; N]> for &'a [T] where
    T: PartialEq<U> + super::cmp::PartialEqSpec<U>,
 {
    open spec fn obeys_eq_spec() -> bool {
        <T as super::cmp::PartialEqSpec<U>>::obeys_eq_spec()
    }

    open spec fn eq_spec(&self, other: &[U; N]) -> bool {
        &&& (*self)@.len() == other@.len()
        &&& forall|i: int|
            #![auto]
            0 <= i < (*self)@.len() ==> <T as super::cmp::PartialEqSpec<U>>::eq_spec(
                &(*self)@[i],
                &other@[i],
            )
    }
}

// array == slice ref
#[cfg(not(verus_verify_core))]  // not verified in rustlib yet
pub assume_specification<'a, T: PartialEq<U>, U, const N: usize>[ <[T; N] as PartialEq<&[U]>>::eq ](
    left: &[T; N],
    right: &&[U],
) -> bool
;

impl<'a, T, U, const N: usize> super::cmp::PartialEqSpecImpl<&'a [U]> for [T; N] where
    T: PartialEq<U> + super::cmp::PartialEqSpec<U>,
 {
    open spec fn obeys_eq_spec() -> bool {
        <T as super::cmp::PartialEqSpec<U>>::obeys_eq_spec()
    }

    open spec fn eq_spec(&self, other: &&'a [U]) -> bool {
        &&& self@.len() == (*other)@.len()
        &&& forall|i: int|
            #![auto]
            0 <= i < self@.len() ==> <T as super::cmp::PartialEqSpec<U>>::eq_spec(
                &self@[i],
                &(*other)@[i],
            )
    }
}

// slice == array
#[cfg(not(verus_verify_core))]  // not verified in rustlib yet
pub assume_specification<T: PartialEq<U>, U, const N: usize>[ <[T] as PartialEq<[U; N]>>::eq ](
    left: &[T],
    right: &[U; N],
) -> bool
;

impl<T, U, const N: usize> super::cmp::PartialEqSpecImpl<[U; N]> for [T] where
    T: PartialEq<U> + super::cmp::PartialEqSpec<U>,
 {
    open spec fn obeys_eq_spec() -> bool {
        <T as super::cmp::PartialEqSpec<U>>::obeys_eq_spec()
    }

    open spec fn eq_spec(&self, other: &[U; N]) -> bool {
        &&& self@.len() == other@.len()
        &&& forall|i: int|
            #![auto]
            0 <= i < self@.len() ==> <T as super::cmp::PartialEqSpec<U>>::eq_spec(
                &self@[i],
                &other@[i],
            )
    }
}

// array == slice
#[cfg(not(verus_verify_core))]  // not verified in rustlib yet
pub assume_specification<T: PartialEq<U>, U, const N: usize>[ <[T; N] as PartialEq<[U]>>::eq ](
    left: &[T; N],
    right: &[U],
) -> bool
;

impl<T, U, const N: usize> super::cmp::PartialEqSpecImpl<[U]> for [T; N] where
    T: PartialEq<U> + super::cmp::PartialEqSpec<U>,
 {
    open spec fn obeys_eq_spec() -> bool {
        <T as super::cmp::PartialEqSpec<U>>::obeys_eq_spec()
    }

    open spec fn eq_spec(&self, other: &[U]) -> bool {
        &&& self@.len() == other@.len()
        &&& forall|i: int|
            #![auto]
            0 <= i < self@.len() ==> <T as super::cmp::PartialEqSpec<U>>::eq_spec(
                &self@[i],
                &other@[i],
            )
    }
}

// Built under `verus_verify_core` too: we aren't verifying this struct in rustlib yet
#[cfg_attr(verus_verify_core, verus::trusted)]
#[verifier::external_type_specification]
#[verifier::external_body]
#[verifier::accept_recursive_types(T)]
pub struct ExArrayIntoIter<T, const N: usize>(core::array::IntoIter<T, N>);

#[cfg_attr(verus_verify_core, verus::trusted)]
pub uninterp spec fn array_into_iter_elts<T, const N: usize>(
    iter: core::array::IntoIter<T, N>,
) -> Seq<T>;

#[cfg(not(verus_verify_core))]  // not verified in rustlib yet
pub assume_specification<T, const N: usize>[ <[T; N] as IntoIterator>::into_iter ](
    array: [T; N],
) -> (iter: <[T; N] as IntoIterator>::IntoIter)
    ensures
        IteratorSpec::remaining(&iter) == array@,
        IteratorSpec::remaining(&iter).len() == N,
        array_into_iter_elts(iter) == IteratorSpec::remaining(&iter),
        IteratorSpec::decrease(&iter) is Some,
;

impl<T, const N: usize> super::iter::IteratorSpecImpl for core::array::IntoIter<T, N> {
    open spec fn obeys_prophetic_iter_laws(&self) -> bool {
        true
    }

    #[cfg_attr(verus_verify_core, verus::trusted)]
    uninterp spec fn remaining(&self) -> Seq<Self::Item>;

    #[verifier::prophetic]
    open spec fn produces(&self) -> Seq<bool> {
        Seq::new(IteratorSpec::remaining(self).len(), |i: int| true)
    }

    #[cfg_attr(verus_verify_core, verus::trusted)]
    uninterp spec fn decrease(&self) -> Option<nat>;

    open spec fn peek(&self, index: int) -> Option<Self::Item> {
        if 0 <= index < array_into_iter_elts(*self).len() {
            Some(array_into_iter_elts(*self)[index])
        } else {
            None
        }
    }
}

} // verus!
