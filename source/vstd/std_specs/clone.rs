use super::super::prelude::*;
use core::clone::Clone;

verus! {

// Built under `verus_verify_core` too, since rustlib can't verify this yet:
// `Clone` is a `const trait`, which `verus!` can't parse.
#[verifier::external_trait_specification]
pub trait ExClone: Sized {
    type ExternalTraitSpecificationFor: core::clone::Clone;

    #[cfg_attr(verus_verify_core, verus::trusted)]
    fn clone(&self) -> Self;
}

#[cfg(not(verus_verify_core))]
#[verifier::external_trait_specification]
pub trait ExCopy: Clone {
    type ExternalTraitSpecificationFor: core::marker::Copy;
}

// The safety obligation of `TrivialClone` (that `clone` is equivalent to a copy)
// is special-cased internally by Verus:
// for each `TrivialClone` impl, Verus adds `ensures ret == self`
// to the corresponding `Clone::clone` implementation.
// Built under `verus_verify_core` too, since rustlib can't verify this yet:
// `TrivialClone` is a `const trait`, which `verus!` can't parse.
#[verifier::external_trait_specification]
pub unsafe trait ExTrivialClone: Clone {
    type ExternalTraitSpecificationFor: core::clone::TrivialClone;
}

/*
#[verifier::external_fn_specification]
pub fn ex_clone_clone_from<T: Clone>(a: &mut T, b: &T)
{
    a.clone_from(b)
}
*/

#[cfg(not(verus_verify_core))]  // not verified in rustlib yet
pub assume_specification[ <bool as Clone>::clone ](b: &bool) -> (res: bool)
    returns
        b,
;

#[cfg(not(verus_verify_core))]  // not verified in rustlib yet
pub assume_specification[ <char as Clone>::clone ](c: &char) -> (res: char)
    returns
        c,
;

#[cfg(not(verus_verify_core))]  // not verified in rustlib yet
#[allow(suspicious_double_ref_op)]
pub assume_specification<'b, T: core::marker::PointeeSized, 'a>[ <&'b T as Clone>::clone ](
    b: &'a &'b T,
) -> (res: &'b T)
    ensures
        res == b,
;

#[cfg(not(verus_verify_core))]  // not verified in rustlib yet
pub assume_specification<T: Clone, const N: usize>[ <[T; N] as Clone>::clone ](a: &[T; N]) -> (res:
    [T; N])
    ensures
        forall|i| #![all_triggers] 0 <= i < N ==> cloned::<T>(a@[i], res@[i]),
        a@ =~= res@ ==> a@ == res@,
;

/*
#[verifier::external_fn_specification]
pub fn ex_bool_clone_from(dest: &mut bool, source: &bool)
    ensures *dest == source,
{
    dest.clone_from(source)
}
*/

// The `Tracked` and `Ghost` specs are built under `verus_verify_core` too:
// `Tracked` and `Ghost` are `verus_builtin` types, not core items.
// Cloning a Tracked copies the underlying ghost T
#[cfg_attr(verus_verify_core, verus::trusted)]
pub assume_specification<T: Copy>[ <Tracked<T> as Clone>::clone ](b: &Tracked<T>) -> (res: Tracked<
    T,
>)
    ensures
        res == b,
;

#[cfg_attr(verus_verify_core, verus::trusted)]
pub assume_specification<T>[ <Ghost<T> as Clone>::clone ](b: &Ghost<T>) -> (res: Ghost<T>)
    ensures
        res == b,
;

} // verus!
