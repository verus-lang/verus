use super::super::prelude::*;
use core::clone::Clone;

verus! {

#[verifier::external_trait_specification]
pub trait ExClone: Sized {
    type ExternalTraitSpecificationFor: core::clone::Clone;

    fn clone(&self) -> Self;

    fn clone_from(&mut self, source: &Self)
        default_ensures
            call_ensures(Self::clone, (source,), *final(self)),
    ;
}

#[verifier::external_trait_specification]
pub trait ExCopy: Clone {
    type ExternalTraitSpecificationFor: core::marker::Copy;
}

// The safety obligation of `TrivialClone` (that `clone` is equivalent to a copy)
// is special-cased internally by Verus:
// for each `TrivialClone` impl, Verus adds `ensures ret == self`
// to the corresponding `Clone::clone` implementation.
#[verifier::external_trait_specification]
pub unsafe trait ExTrivialClone: Clone {
    type ExternalTraitSpecificationFor: core::clone::TrivialClone;
}

pub assume_specification[ <bool as Clone>::clone ](b: &bool) -> (res: bool)
    returns
        b,
;

pub assume_specification[ <char as Clone>::clone ](c: &char) -> (res: char)
    returns
        c,
;

#[allow(suspicious_double_ref_op)]
pub assume_specification<'b, T: core::marker::PointeeSized, 'a>[ <&'b T as Clone>::clone ](
    b: &'a &'b T,
) -> (res: &'b T)
    ensures
        res == b,
;

pub assume_specification<T: Clone, const N: usize>[ <[T; N] as Clone>::clone ](a: &[T; N]) -> (res:
    [T; N])
    ensures
        forall|i| #![all_triggers] 0 <= i < N ==> cloned::<T>(a@[i], res@[i]),
        a@ =~= res@ ==> a@ == res@,
;

// Elements are updated with T::clone_from, or copied when T: TrivialClone,
// so only the non-strict relation holds.
pub assume_specification<T: Clone, const N: usize>[ <[T; N] as Clone>::clone_from ](
    dest: &mut [T; N],
    source: &[T; N],
)
    ensures
        forall|i|
            #![all_triggers]
            0 <= i < N ==> cloned_from::<T>(source@[i], old(dest)@[i], final(dest)@[i]),
        source@ =~= final(dest)@ ==> source@ == final(dest)@,
;

// Cloning a Tracked copies the underlying ghost T
pub assume_specification<T: Copy>[ <Tracked<T> as Clone>::clone ](b: &Tracked<T>) -> (res: Tracked<
    T,
>)
    ensures
        res == b,
;

pub assume_specification<T>[ <Ghost<T> as Clone>::clone ](b: &Ghost<T>) -> (res: Ghost<T>)
    ensures
        res == b,
;

// The `Clone` impls of tuples are built into the compiler, so they have no item an
// `assume_specification` could name. Verus lowers `Clone::clone` on a tuple whose components
// are not all copies to a call of `clone_tupleN`, which clones component-wise, as rustc's
// clone shim does. The arities (1 to 12) match the ones `fn_call_to_vir.rs` lowers.
pub broadcast group group_clone_tuple_axioms {
    axiom_strictly_cloned_tuple1,
    axiom_strictly_cloned_tuple2,
    axiom_strictly_cloned_tuple3,
    axiom_strictly_cloned_tuple4,
    axiom_strictly_cloned_tuple5,
    axiom_strictly_cloned_tuple6,
    axiom_strictly_cloned_tuple7,
    axiom_strictly_cloned_tuple8,
    axiom_strictly_cloned_tuple9,
    axiom_strictly_cloned_tuple10,
    axiom_strictly_cloned_tuple11,
    axiom_strictly_cloned_tuple12,
}

} // verus!
macro_rules! clone_tuple_impl {
    ($clone_fn:ident, $axiom:ident, $($idx:tt $T:ident, )+) => {
        verus! {

        #[doc(hidden)]
        pub fn $clone_fn<$($T: Clone),+>(x: &($($T,)+)) -> (r: ($($T,)+))
            ensures
                $(super::super::pervasive::strictly_cloned(x.$idx, r.$idx),)+
        {
            ($(x.$idx.clone(),)+)
        }

        // The built-in clone of a tuple clones its components (rustc's clone shim), so a tuple is
        // strictly cloned exactly when each component is. Without this, a nested tuple's clone (a
        // generic `B::clone` inside `clone_tupleN`) says nothing. Not in the default group, since it
        // slows down unrelated proofs: `broadcast use vstd::std_specs::clone::group_clone_tuple_axioms;`
        // where nested tuples are cloned.
        pub broadcast axiom fn $axiom<$($T: Clone),+>(x: ($($T,)+), r: ($($T,)+))
            ensures
                #[trigger] super::super::pervasive::strictly_cloned(x, r) <==> {
                    $(&&& super::super::pervasive::strictly_cloned(x.$idx, r.$idx))+
                },
        ;

        }
    };
}

// `$idx $T,` pairs name each component's index and type parameter.
clone_tuple_impl!(clone_tuple1, axiom_strictly_cloned_tuple1, 0 A,);
clone_tuple_impl!(clone_tuple2, axiom_strictly_cloned_tuple2, 0 A, 1 B,);
clone_tuple_impl!(clone_tuple3, axiom_strictly_cloned_tuple3, 0 A, 1 B, 2 C,);
clone_tuple_impl!(clone_tuple4, axiom_strictly_cloned_tuple4, 0 A, 1 B, 2 C, 3 D,);
clone_tuple_impl!(clone_tuple5, axiom_strictly_cloned_tuple5, 0 A, 1 B, 2 C, 3 D, 4 E,);
clone_tuple_impl!(clone_tuple6, axiom_strictly_cloned_tuple6, 0 A, 1 B, 2 C, 3 D, 4 E, 5 F,);
clone_tuple_impl!(clone_tuple7, axiom_strictly_cloned_tuple7, 0 A, 1 B, 2 C, 3 D, 4 E, 5 F, 6 G,);
clone_tuple_impl!(clone_tuple8, axiom_strictly_cloned_tuple8, 0 A, 1 B, 2 C, 3 D, 4 E, 5 F, 6 G, 7 H,);
clone_tuple_impl!(clone_tuple9, axiom_strictly_cloned_tuple9, 0 A, 1 B, 2 C, 3 D, 4 E, 5 F, 6 G, 7 H, 8 I,);
clone_tuple_impl!(clone_tuple10, axiom_strictly_cloned_tuple10, 0 A, 1 B, 2 C, 3 D, 4 E, 5 F, 6 G, 7 H, 8 I, 9 J,);
clone_tuple_impl!(clone_tuple11, axiom_strictly_cloned_tuple11, 0 A, 1 B, 2 C, 3 D, 4 E, 5 F, 6 G, 7 H, 8 I, 9 J, 10 K,);
clone_tuple_impl!(clone_tuple12, axiom_strictly_cloned_tuple12, 0 A, 1 B, 2 C, 3 D, 4 E, 5 F, 6 G, 7 H, 8 I, 9 J, 10 K, 11 L,);
