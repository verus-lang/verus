use super::super::prelude::*;
use super::super::seq::{
    group_seq_lemmas, lemma_seq_empty, lemma_seq_subrange_index, lemma_seq_subrange_len,
};
use super::control_flow::{TrySpec, try_laws};
use core::iter::{Enumerate, Filter, FromIterator, Iterator, Rev, Skip, Sum, Take, Zip};
use core::num::NonZero;
use core::ops::{ControlFlow, Try};

// Reduce the boilerplate in the definitions below.  We have to use a macro,
// since inside of ExIterator, we don't yet know that `self` is an Iterator.
// We use two macros so that we can convert arguments to Rust-friendly terms
// (e.g., by translating `final(.)` in to `verus_builtin::final_(.)` in `iter_state_preserved`
// before doing the real work in `iter_state_preserved_internal`
#[doc(hidden)]
#[macro_export]
macro_rules! iter_state_preserved_internal {
    ($before:expr, $after:expr $(,)?) => {
        // Dereference explicitly so method resolution uses the underlying
        // iterator, and `final` is consumed through a dereference.
        $crate::vstd::prelude::verus_proof_expr! {{
            &&& (*($after)).obeys_prophetic_iter_laws() == (*($before)).obeys_prophetic_iter_laws()
            &&& (*($before)).obeys_prophetic_iter_laws() ==>
                (*($before)).produces().len() == (*($before)).remaining().len()
            &&& (*($before)).obeys_prophetic_iter_laws() ==>
                ((*($after)).decrease() is Some <==> (*($before)).decrease() is Some)
        }}
    };
}

#[macro_export]
macro_rules! iter_state_preserved {
    ($($args:tt)*) => {
        $crate::vstd::prelude::verus_proof_macro_exprs!($crate::vstd::std_specs::iter::iter_state_preserved_internal!($($args)*))
    };
}

#[doc(hidden)]
pub use iter_state_preserved;
#[doc(hidden)]
pub use iter_state_preserved_internal;

use verus as verus_skip_verusfmt;
verus_skip_verusfmt! {

/********************************************************************************
 * The main Iterator specification
 ********************************************************************************/

// Built under `verus_verify_core` too: its spec extension `IteratorSpec` is part of vstd's API,
// used by vstd's specs and its impls for std types, and by rustlib.
#[cfg_attr(verus_verify_core, verus::trusted)]
#[verifier::external_trait_specification]
#[verifier::external_trait_extension(IteratorSpec via IteratorSpecImpl)]
pub trait ExIterator {
    type ExternalTraitSpecificationFor: Iterator;

    type Item;

    /// This iterator obeys the specifications below, including those on
    /// overridden provided methods, expressed in terms of prophetic spec functions.
    /// Only finite iterators (i.e., those that eventually return None
    /// and then continue to return None) or infinite iterators that
    /// never return None should use this interface.
    #[cfg_attr(verus_verify_core, verus::trusted)]
    spec fn obeys_prophetic_iter_laws(&self) -> bool;

    /// Sequence of all potentially returned items
    #[cfg_attr(verus_verify_core, verus::trusted)]
    #[verifier::prophetic]
    spec fn remaining(&self) -> Seq<Self::Item>;

    /// For each potential item in `remaining()`, does the item actually
    /// get returned, or does the iterator get "stuck" trying to produce it,
    /// e.g., because a client supplied a closure that diverges?
    #[cfg_attr(verus_verify_core, verus::trusted)]
    #[verifier::prophetic]
    spec fn produces(&self) -> Seq<bool>;

    /// Advances the iterator and returns the next value.
    // In rustlib, `next` impls that turn a permission into a reference (`ptr_shr_ref`) need shadow data.
    #[cfg_attr(verus_verify_core, verus::trusted)]
    #[cfg_attr(verus_verify_core, verifier::shadow_data)]
    fn next(&mut self) -> (ret: Option<Self::Item>)
        ensures
            iter_state_preserved!(old(self), final(self)),
            // `next` pops the head of the prophesized remaining(), or returns None
            final(self).obeys_prophetic_iter_laws() ==>
            ({
                if old(self).remaining().len() > 0 {
                    &&& final(self).remaining() == old(self).remaining().drop_first()
                    &&& final(self).produces() == old(self).produces().drop_first()
                    &&& ret == Some(old(self).remaining()[0])
                    &&& old(self).produces()[0]
                } else {
                    &&& final(self).remaining() == old(self).remaining()
                    &&& final(self).produces() == old(self).produces()
                    &&& ret == None
                }
            }),
            // If the iterator isn't done yet, then it successfully decreases its metric (if any)
            final(self).obeys_prophetic_iter_laws() && old(self).remaining().len() > 0 && final(self).decrease() is Some ==>
                decreases_to!(old(self).decrease()->0 => final(self).decrease()->0),
    ;

    /******* Mechanisms that support ergonomic `for` loops *********/

    /// Value used by default for the decreases clause when no explicit decreases clause is provided
    /// (the user can override this with an explicit decreases clause).
    /// If there's no appropriate metric to decrease, this can return None,
    /// and the user will have to provide an explicit decreases clause.
    #[cfg_attr(verus_verify_core, verus::trusted)]
    spec fn decrease(&self) -> Option<nat>;

    // If we can make a useful guess as to what the i-th value will be, return it.
    // Otherwise, return None.
    #[verifier::prophetic]
    spec fn peek(&self, index: int) -> Option<Self::Item>;

    /******* Provided methods (in alphabetical order) *********/
    // For provided method that returns a new iterator (e.g., filter, map, or zip),
    // ideally we would write their postconditions here.  However, this requires
    // a trait bound of `Self: IteratorSpec`, which introduces a cyclic dependency.
    // Hence, we introduce a layer of indirection via an uninterp spec function that
    // describes the postconditions.

    #[cfg_attr(verus_verify_core, verus::trusted)]
    fn advance_by(&mut self, n: usize) -> (ret: Result<(), NonZero<usize>>)
        ensures
            iter_state_preserved!(old(self), final(self)),
            ret matches Err(e) ==> 1 <= e@ <= n,
            ret is Ok ==> ret == Ok(()),
            // Discarded items need not have been produced by an optimized implementation.
            old(self).obeys_prophetic_iter_laws() ==> final(self).produces() ==
                old(self).produces().skip(old(self).remaining().len() - final(self).remaining().len()),
            old(self).obeys_prophetic_iter_laws() ==> match ret {
                Ok(()) => n <= old(self).remaining().len()
                    && final(self).remaining() == old(self).remaining()[n..],
                Err(e) => old(self).remaining().len() < n
                    && e@ == n - old(self).remaining().len()
                    && final(self).remaining() == Seq::empty(),
            },
    ;

    #[cfg_attr(verus_verify_core, verus::trusted)]
    fn all<F>(&mut self, f: F) -> (r: bool)
        where Self: Sized,
            F: FnMut(Self::Item) -> bool
        requires
            self.obeys_prophetic_iter_laws() ==> forall |k| 0 <= k < self.remaining().len() && self.produces()[k] ==> f.requires((#[trigger] self.remaining()[k], )),
            // without the laws, `remaining()` says nothing about the items `f` is called on
            !self.obeys_prophetic_iter_laws() ==> forall |x: Self::Item| #[trigger] f.requires((x, )),
        ensures
            iter_state_preserved!(old(self), final(self)),
            final(self).obeys_prophetic_iter_laws() ==> {
                let num_consumed = old(self).remaining().len() - final(self).remaining().len();
                &&& final(self).remaining().is_suffix_of(old(self).remaining())
                &&& final(self).produces() == old(self).produces().skip(num_consumed)
                &&& old(self).produces().take(num_consumed).all(|p: bool| p)
            },
            // If all returns true, then the iterator has no remaining elements,
            // and the predicate was true for all of the original iterator's elements.
            final(self).obeys_prophetic_iter_laws() && r ==> {
                &&& final(self).remaining().len() == 0
                &&& forall |i| 0 <= i < old(self).remaining().len() ==>
                    f.ensures((#[trigger] old(self).remaining()[i],), true)
            },
            // If all returns false, then there is some element for which the
            // predicate was false, and all previous elements satisfied the predicate.
            final(self).obeys_prophetic_iter_laws() && !r ==> {
                let idx = old(self).remaining().len() - final(self).remaining().len() - 1;
                {
                    // The failing element was consumed, so the remaining sequence strictly shrank
                    &&& final(self).remaining().len() < old(self).remaining().len()
                    &&& f.ensures((old(self).remaining()[idx],), false)
                    &&& forall |i| 0 <= i < idx ==>
                        f.ensures((#[trigger] old(self).remaining()[i],), true)
                }
            };

    #[cfg_attr(verus_verify_core, verus::trusted)]
    fn any<F>(&mut self, f: F) -> (r: bool)
        where Self: Sized,
            F: FnMut(Self::Item) -> bool
        requires
            self.obeys_prophetic_iter_laws() ==> forall |k| 0 <= k < self.remaining().len() && self.produces()[k] ==> f.requires((#[trigger] self.remaining()[k], )),
            // without the laws, `remaining()` says nothing about the items `f` is called on
            !self.obeys_prophetic_iter_laws() ==> forall |x: Self::Item| #[trigger] f.requires((x, )),
        ensures
            iter_state_preserved!(old(self), final(self)),
            final(self).obeys_prophetic_iter_laws() ==> {
                let num_consumed = old(self).remaining().len() - final(self).remaining().len();
                &&& final(self).remaining().is_suffix_of(old(self).remaining())
                &&& final(self).produces() == old(self).produces().skip(num_consumed)
                &&& old(self).produces().take(num_consumed).all(|p: bool| p)
            },
            // If any returns false, then the iterator has no remaining elements,
            // and the predicate was false for all of the original iterator's elements.
            final(self).obeys_prophetic_iter_laws() && !r ==> {
                &&& final(self).remaining().len() == 0
                &&& forall |i| 0 <= i < old(self).remaining().len() ==>
                    f.ensures((#[trigger] old(self).remaining()[i],), false)
            },
            // If any returns true, then there is some element that satisfied the predicate,
            // and all previous elements did not satisfy the predicate.
            final(self).obeys_prophetic_iter_laws() && r ==> {
                let idx = old(self).remaining().len() - final(self).remaining().len() - 1;
                {
                    // The satisfying element was consumed, so the remaining sequence strictly shrank
                    &&& final(self).remaining().len() < old(self).remaining().len()
                    &&& f.ensures((old(self).remaining()[idx],), true)
                    &&& forall |i| 0 <= i < idx ==>
                        f.ensures((#[trigger] old(self).remaining()[i],), false)
                }
            };

    #[cfg_attr(verus_verify_core, verus::trusted)]
    fn collect<B>(self) -> (collection: B)
        where
            B: FromIterator<Self::Item>,
            Self: Sized,
        ensures
            self.obeys_prophetic_iter_laws() ==>
                FromIteratorSpec::from_iter_ensures(self.remaining(), self.produces(), collection),
    ;

    #[cfg_attr(verus_verify_core, verus::trusted)]
    fn enumerate(self) -> (r: Enumerate<Self>)
        where Self: Sized,
        requires
            // std's `Enumerate` keeps its count in a `usize`, so yielding more than `usize::MAX`
            // items overflows it (panicking or wrapping around); without the laws, `remaining()`
            // doesn't bound how many items will be yielded
            self.obeys_prophetic_iter_laws(),
            self.remaining().len() <= usize::MAX as int,
        ensures
            enumerate_post(self, r),
    ;

    #[cfg_attr(verus_verify_core, verus::trusted)]
    fn filter<P>(self, predicate: P) -> (r: core::iter::Filter<Self, P>)
        where
            Self: Sized,
            P: FnMut(&Self::Item) -> bool,
        requires
            // `filter`'s implementation loops over the inner iterator until the predicate accepts an element,
            // so it needs a decreases metric to prove termination.
            self.decrease() is Some,
            self.obeys_prophetic_iter_laws() ==> forall |k| 0 <= k < self.remaining().len() && self.produces()[k] ==> predicate.requires((#[trigger] &self.remaining()[k], )),
            // without the laws, `remaining()` says nothing about the items `predicate` is called on
            !self.obeys_prophetic_iter_laws() ==> forall |x: &Self::Item| #[trigger] predicate.requires((x, )),
        ensures
            self.obeys_prophetic_iter_laws() ==> filter_post(self, predicate, r),
    ;

    #[cfg_attr(verus_verify_core, verus::trusted)]
    fn find<P>(&mut self, predicate: P) -> (r: Option<Self::Item>)
        where Self: Sized,
            P: FnMut(&Self::Item) -> bool
        requires
            self.obeys_prophetic_iter_laws() ==> forall |k| 0 <= k < self.remaining().len() && self.produces()[k] ==> predicate.requires((#[trigger] &self.remaining()[k], )),
            // without the laws, `remaining()` says nothing about the items `predicate` is called on
            !self.obeys_prophetic_iter_laws() ==> forall |x: &Self::Item| #[trigger] predicate.requires((x, )),
        ensures
            iter_state_preserved!(old(self), final(self)),
            final(self).obeys_prophetic_iter_laws() ==> final(self).produces() ==
                old(self).produces().skip(old(self).remaining().len() - final(self).remaining().len()),
            final(self).obeys_prophetic_iter_laws() ==> {
                &&& final(self).remaining().is_suffix_of(old(self).remaining())
                &&& old(self).produces().take(old(self).remaining().len() - final(self).remaining().len()).all(|p: bool| p)
            },
            // If find returns None, then the iterator has no remaining
            // elements, and the predicate was false for all of the original
            // iterator's elements.
            final(self).obeys_prophetic_iter_laws() && r.is_none() ==> {
                &&& final(self).remaining().len() == 0
                &&& forall |i| 0 <= i < old(self).remaining().len() ==>
                    predicate.ensures((#[trigger]&old(self).remaining()[i],), false)
            },
            // If find returns Some, then the returned value satisfies the
            // predicate, and all previous elements did not satisfy the
            // predicate.
            final(self).obeys_prophetic_iter_laws() && r.is_some() ==> {
                let idx = old(self).remaining().len() - final(self).remaining().len() - 1;
                {
                    &&& 0 <= final(self).remaining().len() < old(self).remaining().len()
                    &&& predicate.ensures((&r.unwrap(),), true)
                    &&& old(self).remaining()[idx] == r.unwrap()
                    &&& forall |i| 0 <= i < idx ==>
                        predicate.ensures((#[trigger] &old(self).remaining()[i],), false)
                }
            };

    #[cfg_attr(verus_verify_core, verus::trusted)]
    fn find_map<B, F>(&mut self, f: F) -> (r: Option<B>)
        where Self: Sized,
            F: FnMut(Self::Item) -> Option<B>
        requires
            self.obeys_prophetic_iter_laws() ==> forall |k| 0 <= k < self.remaining().len() && self.produces()[k] ==> f.requires((#[trigger] self.remaining()[k], )),
            // without the laws, `remaining()` says nothing about the items `f` is called on
            !self.obeys_prophetic_iter_laws() ==> forall |x: Self::Item| #[trigger] f.requires((x, )),
        ensures
            iter_state_preserved!(old(self), final(self)),

            final(self).obeys_prophetic_iter_laws() ==> {
                let num_consumed = old(self).remaining().len() - final(self).remaining().len();
                &&& final(self).remaining().is_suffix_of(old(self).remaining())
                &&& final(self).produces() == old(self).produces().skip(num_consumed)
                &&& old(self).produces().take(num_consumed).all(|p: bool| p)
            },
            // If find_map returns None, then the iterator has no remaining
            // elements, and f was None for all of the original
            // iterator's elements.
            final(self).obeys_prophetic_iter_laws() && r.is_none() ==> {
                &&& final(self).remaining().len() == 0
                &&& forall |i| 0 <= i < old(self).remaining().len() ==>
                    f.ensures((#[trigger]old(self).remaining()[i],), None)
            },
            // If find_map returns Some, then the returned value satisfies f,
            // and all previous elements did not satisfy f
            final(self).obeys_prophetic_iter_laws() && r.is_some() ==> {
                let idx = old(self).remaining().len() - final(self).remaining().len() - 1;
                {
                    &&& 0 <= final(self).remaining().len() < old(self).remaining().len()
                    &&& f.ensures((old(self).remaining()[idx],), r)
                    &&& forall |i| 0 <= i < idx ==>
                        f.ensures((#[trigger] old(self).remaining()[i],), None)
                }
            };

    #[cfg_attr(verus_verify_core, verus::trusted)]
    fn fold<B, F>(self, init: B, f: F) -> (ret: B)
        where Self: Sized, F: FnMut(B, Self::Item) -> B,
        requires
            self.obeys_prophetic_iter_laws() ==> fold_requires(self.remaining(), self.produces(), init, f),
            // without the laws, `remaining()` says nothing about the items `f` is called on
            !self.obeys_prophetic_iter_laws() ==> (forall |b: B, x: Self::Item| #[trigger] f.requires((b, x))),
        ensures
            self.obeys_prophetic_iter_laws() ==> fold_post(self.remaining(), self.produces(), init, f, ret),
    ;

    #[cfg_attr(verus_verify_core, verus::trusted)]
    fn for_each<F>(self, f: F)
        where Self: Sized, F: FnMut(Self::Item),
        requires
            self.obeys_prophetic_iter_laws() ==> forall |j: int| 0 <= j < self.remaining().len() && self.produces()[j] ==> f.requires((#[trigger] self.remaining()[j],)),
            // without the laws, `remaining()` says nothing about the items `f` is called on
            !self.obeys_prophetic_iter_laws() ==> (forall |x: Self::Item| #[trigger] f.requires((x, ))),
        ensures
            self.obeys_prophetic_iter_laws() ==> {
                &&& self.produces().len() == self.remaining().len()
                &&& self.produces().all(|p: bool| p)
                &&& forall |j: int| 0 <= j < self.remaining().len() ==> f.ensures((#[trigger] self.remaining()[j],), ())
            },
    ;

    #[cfg_attr(verus_verify_core, verus::trusted)]
    fn map<B, F>(self, f: F) -> (r: core::iter::Map<Self, F>)
        where
            Self: Sized,
            F: FnMut(Self::Item) -> B,
        requires
            self.obeys_prophetic_iter_laws() ==> forall |k| 0 <= k < self.remaining().len() && self.produces()[k] ==> f.requires((#[trigger] self.remaining()[k], )),
            // without the laws, `remaining()` says nothing about the items `f` is called on
            !self.obeys_prophetic_iter_laws() ==> forall |x: Self::Item| #[trigger] f.requires((x, )),
        ensures
            self.obeys_prophetic_iter_laws() ==> map_post(self, f, r),
    ;

    #[cfg_attr(verus_verify_core, verus::trusted)]
    fn nth(&mut self, n: usize) -> (ret: Option<Self::Item>)
        ensures
            iter_state_preserved!(old(self), final(self)),
            old(self).obeys_prophetic_iter_laws() ==> final(self).produces() ==
                old(self).produces().skip(old(self).remaining().len() - final(self).remaining().len()),
            old(self).obeys_prophetic_iter_laws() ==> (
                if n < old(self).remaining().len() {
                    ret == Some(old(self).remaining()[n as int])
                        && old(self).produces()[n as int]
                        && final(self).remaining() == old(self).remaining()[n + 1..]
                } else {
                    ret == None && final(self).remaining() == Seq::empty()
                }),
    ;

    #[cfg_attr(verus_verify_core, verus::trusted)]
    fn position<P>(&mut self, predicate: P) -> (r: Option<usize>)
        where
            Self: Sized,
            P: FnMut(Self::Item) -> bool,
        requires
            // without the laws, `remaining()` bounds neither the count std's `position` keeps
            // (which may overflow) nor the items `predicate` is called on
            self.obeys_prophetic_iter_laws(),
            self.remaining().len() <= usize::MAX as int,
            forall |k| 0 <= k < self.remaining().len() && self.produces()[k] ==> predicate.requires((#[trigger] self.remaining()[k], )),
        ensures
            iter_state_preserved!(old(self), final(self)),
            final(self).obeys_prophetic_iter_laws() ==> {
                let num_consumed = old(self).remaining().len() - final(self).remaining().len();
                &&& final(self).remaining().is_suffix_of(old(self).remaining())
                &&& final(self).produces() == old(self).produces().skip(num_consumed)
                &&& old(self).produces().take(num_consumed).all(|p: bool| p)
            },
            // If position returns None, then the iterator has no remaining
            // elements, and the predicate was false for all of the original
            // iterator's elements.
            final(self).obeys_prophetic_iter_laws() && r.is_none() ==> {
                &&& final(self).remaining().len() == 0
                &&& forall |i| 0 <= i < old(self).remaining().len() ==>
                    predicate.ensures((#[trigger] old(self).remaining()[i],), false)
            },
            // If position returns Some, then the returned index whose value satisfies the
            // predicate, and all previous elements did not satisfy the predicate.
            final(self).obeys_prophetic_iter_laws() && r.is_some() ==> {
                let index = r.unwrap();
                {
                    &&& index as int == (old(self).remaining().len() - final(self).remaining().len() - 1)
                    &&& 0 <= final(self).remaining().len() < old(self).remaining().len()
                    &&& predicate.ensures((#[trigger] old(self).remaining()[index as int],), true)
                    &&& forall |i| 0 <= i < index as int ==>
                        predicate.ensures((#[trigger] old(self).remaining()[i],), false)
                }
            };

    #[cfg_attr(verus_verify_core, verus::trusted)]
    fn rev(self) -> (r: Rev<Self>)
        where Self: Sized,
        ensures
            self.obeys_prophetic_iter_laws() ==> rev_post(self, r),
    ;

    #[cfg_attr(verus_verify_core, verus::trusted)]
    fn size_hint(&self) -> ((lower, upper): (usize, Option<usize>))
        ensures
            self.obeys_prophetic_iter_laws() ==>
                lower <= self.remaining().len() && (upper matches Some(b) ==> self.remaining().len() <= b),
        default_ensures
            (lower, upper) == (0usize, None),
    ;

    #[cfg_attr(verus_verify_core, verus::trusted)]
    fn skip(self, n: usize) -> (s: Skip<Self>)
        where Self: Sized,
        ensures
            self.obeys_prophetic_iter_laws() ==> skip_post(self, n, s),
    ;

    #[cfg_attr(verus_verify_core, verus::trusted)]
    fn sum<S>(self) -> (sum: S)
        where
            Self: Sized,
            S: Sum<Self::Item>,
        requires
            self.obeys_prophetic_iter_laws(),
            <S as SumSpec<Self::Item>>::sum_requires(self.remaining(), self.produces()),
        ensures
            <S as SumSpec<Self::Item>>::sum_ensures(self.remaining(), sum),
            <S as SumSpec<Self::Item>>::sum_consumes_all() ==> {
                &&& self.produces().len() == self.remaining().len()
                &&& self.produces().all(|p: bool| p)
            },
    ;

    #[cfg_attr(verus_verify_core, verus::trusted)]
    fn take(self, n: usize) -> (t: Take<Self>)
        where Self: Sized,
        ensures
            self.obeys_prophetic_iter_laws() ==> take_post(self, n, t),
    ;

    #[cfg_attr(verus_verify_core, verus::trusted)]
    fn try_fold<B, F, R>(&mut self, init: B, f: F) -> (ret: R)
        where Self: Sized, F: FnMut(B, Self::Item) -> R, R: Try<Output = B>,
        requires
            self.obeys_prophetic_iter_laws() && try_laws::<R>() ==>
                try_fold_requires(self.remaining(), self.produces(), init, f),
            // without the laws, `remaining()` says nothing about the items `f` is called on
            !(self.obeys_prophetic_iter_laws() && try_laws::<R>()) ==>
                forall |b: B, x: Self::Item| #[trigger] f.requires((b, x)),
        ensures
            iter_state_preserved!(old(self), final(self)),
            old(self).obeys_prophetic_iter_laws() ==> {
                let num_consumed = old(self).remaining().len() - final(self).remaining().len();
                &&& final(self).remaining().is_suffix_of(old(self).remaining())
                &&& try_fold_post(old(self).remaining(), old(self).produces(), init, f, ret,
                    num_consumed, final(self).produces())
            },
    ;

    #[cfg_attr(verus_verify_core, verus::trusted)]
    #[verifier::impls_cannot_extend_spec]
    fn zip<U>(self, other: U) -> (r: Zip<Self, <U as IntoIterator>::IntoIter>)
        where
            Self: Sized,
            U: IntoIterator,
        ensures
            self.obeys_prophetic_iter_laws() ==> zip_post(self, other, r),
    ;

    #[cfg_attr(verus_verify_core, verus::trusted)]
    fn count(self) -> (ret: usize)
        where Self: Sized,
        requires
            // without the laws, `remaining()` doesn't bound how many elements are counted
            self.obeys_prophetic_iter_laws(),
            // counting more than `usize::MAX` elements overflows,
            // which panics with overflow checks and otherwise wraps `ret` around.
            self.remaining().len() <= usize::MAX,
            // On an infinite iterator, `count` either loops forever (the default implementation)
            // or panics (e.g., `Repeat::count`), so here we rule out infinite iterators
            self.decrease() is Some,
        ensures
            ret == self.remaining().len(),
    ;

    #[cfg_attr(verus_verify_core, verus::trusted)]
    fn last(self) -> (ret: Option<Self::Item>)
        where Self: Sized,
        requires
            self.obeys_prophetic_iter_laws(),
            // On an infinite iterator, `last` either loops forever (the default implementation)
            // or panics (e.g., `Repeat::last`), so here we rule out infinite iterators
            self.decrease() is Some,
        ensures
            ret == if self.remaining().len() == 0 { None } else { Some(self.remaining().last()) },
    ;

    // Gated behind `verus_verify_core` bc this is unstable
    #[cfg_attr(verus_verify_core, verus::trusted)]
    #[cfg(verus_verify_core)]
    fn next_chunk<const N: usize>(&mut self) -> (ret: Result<[Self::Item; N], core::array::IntoIter<Self::Item, N>>)
        where Self: Sized,
        ensures
            iter_state_preserved!(old(self), final(self)),
            old(self).obeys_prophetic_iter_laws() ==> match ret {
                Ok(a) => {
                    &&& old(self).remaining().len() >= N
                    &&& a@ == old(self).remaining().take(N as int)
                    &&& forall |k| 0 <= k < N ==> #[trigger] old(self).produces()[k]
                    &&& final(self).remaining() == old(self).remaining().skip(N as int)
                    &&& final(self).produces() == old(self).produces().skip(N as int)
                },
                Err(it) => {
                    &&& old(self).remaining().len() < N
                    &&& super::array::array_into_iter_elts(it) == old(self).remaining()
                    &&& forall |k| 0 <= k < old(self).remaining().len() ==> #[trigger] old(self).produces()[k]
                    &&& final(self).remaining() == Seq::<Self::Item>::empty()
                },
            },
    ;
}

// Built under `verus_verify_core` too: its spec extension `DoubleEndedIteratorSpec` is part of vstd's API,
// used by vstd's specs and its impls for std types, and by rustlib.
#[cfg_attr(verus_verify_core, verus::trusted)]
#[verifier::external_trait_specification]
#[verifier::external_trait_extension(DoubleEndedIteratorSpec via DoubleEndedIteratorSpecImpl)]
pub trait ExDoubleEndedIterator : Iterator {
    type ExternalTraitSpecificationFor: DoubleEndedIterator;

    // In the specs below, we write out the type parameters explicitly, rather than using the more concise form,
    // e.g., `final(self).obeys_prophetic_iter_laws()`.  If we use the latter, then Rust elaborates it to
    // `(&final(self)).obeys_prophetic_iter_laws()`, which means the type of the argument is `& &mut Self`,
    // which means the type argument inferred for `obeys_prophetic_iter_laws` is `&mut Self`.
    // This happens because of the existing Rust [trait impl](https://doc.rust-lang.org/std/iter/trait.Iterator.html#impl-Iterator-for-%26mut+I):
    // ```
    // impl<I> Iterator for &mut I
    // where
    //     I: Iterator + ?Sized,[4:21 AM]
    // ```
    #[cfg_attr(verus_verify_core, verus::trusted)]
    fn next_back(&mut self) -> (ret: Option<<Self as core::iter::Iterator>::Item>)
        ensures
            iter_state_preserved!(old(self), final(self)),
            // `next_back` pops the tail of the prophesized remaining(), or returns None
            <Self as IteratorSpec>::obeys_prophetic_iter_laws(final(self)) ==>
            ({
                if <Self as IteratorSpec>::remaining(old(self)).len() > 0 {
                    &&& <Self as IteratorSpec>::remaining(final(self)) == <Self as IteratorSpec>::remaining(old(self)).drop_last()
                    &&& <Self as IteratorSpec>::produces(final(self)) == <Self as IteratorSpec>::produces(old(self)).drop_last()
                    &&& ret == Some(<Self as IteratorSpec>::remaining(old(self)).last())
                    &&& <Self as IteratorSpec>::produces(old(self)).last()
                } else {
                    &&& <Self as IteratorSpec>::remaining(final(self)) == <Self as IteratorSpec>::remaining(old(self))
                    &&& <Self as IteratorSpec>::produces(final(self)) == <Self as IteratorSpec>::produces(old(self))
                    &&& ret == None
                }
            }),
            // If the iterator isn't done yet, then it successfully decreases its metric (if any)
            <Self as IteratorSpec>::obeys_prophetic_iter_laws(final(self)) && <Self as IteratorSpec>::remaining(old(self)).len() > 0 && <Self as IteratorSpec>::decrease(final(self)) is Some ==>
                <Self as IteratorSpec>::decrease(old(self))->0 > <Self as IteratorSpec>::decrease(final(self))->0,
    ;

    /******* Mechanisms that support ergonomic `for` loops *********/

    // If we can make a useful guess as to what the i-th value from the back will be, return it.
    // Otherwise, return None.
    #[verifier::prophetic]
    spec fn peek_back(&self, index: int) -> Option<Self::Item>;

    /******* Provided methods (in alphabetical order) *********/
    #[cfg_attr(verus_verify_core, verus::trusted)]
    fn advance_back_by(&mut self, n: usize) -> (ret: Result<(), NonZero<usize>>)
        ensures
            iter_state_preserved!(old(self), final(self)),
            ret matches Err(e) ==> 1 <= e@ <= n,
            ret is Ok ==> ret == Ok(()),
            // Discarded items need not have been produced by an optimized implementation.
            <Self as IteratorSpec>::obeys_prophetic_iter_laws(old(self)) ==>
                <Self as IteratorSpec>::produces(final(self)) ==
                    <Self as IteratorSpec>::produces(old(self)).take(<Self as IteratorSpec>::remaining(final(self)).len() as int),
            <Self as IteratorSpec>::obeys_prophetic_iter_laws(old(self)) ==> match ret {
                Ok(()) => n <= <Self as IteratorSpec>::remaining(old(self)).len()
                    && <Self as IteratorSpec>::remaining(final(self)) ==
                        <Self as IteratorSpec>::remaining(old(self))[.. <Self as IteratorSpec>::remaining(old(self)).len() - n],
                Err(e) => <Self as IteratorSpec>::remaining(old(self)).len() < n
                    && e@ == n - <Self as IteratorSpec>::remaining(old(self)).len()
                    && <Self as IteratorSpec>::remaining(final(self)) == Seq::empty(),
            },
    ;

    #[cfg_attr(verus_verify_core, verus::trusted)]
    fn nth_back(&mut self, n: usize) -> (ret: Option<Self::Item>)
        ensures
            iter_state_preserved!(old(self), final(self)),
            <Self as IteratorSpec>::obeys_prophetic_iter_laws(old(self)) ==>
                <Self as IteratorSpec>::produces(final(self)) ==
                    <Self as IteratorSpec>::produces(old(self)).take(<Self as IteratorSpec>::remaining(final(self)).len() as int),
            <Self as IteratorSpec>::obeys_prophetic_iter_laws(old(self)) ==> (
                if n < <Self as IteratorSpec>::remaining(old(self)).len() {
                    let idx = <Self as IteratorSpec>::remaining(old(self)).len() - n - 1;
                    ret == Some(<Self as IteratorSpec>::remaining(old(self))[idx])
                    && <Self as IteratorSpec>::produces(old(self))[idx]
                    && <Self as IteratorSpec>::remaining(final(self)) ==
                        <Self as IteratorSpec>::remaining(old(self))[..idx]
                } else {
                    ret == None && <Self as IteratorSpec>::remaining(final(self)) == Seq::empty()
                }),
    ;

    #[cfg_attr(verus_verify_core, verus::trusted)]
    fn rfind<P>(&mut self, predicate: P) -> (ret: Option<Self::Item>)
        where Self: Sized, P: FnMut(&Self::Item) -> bool,
        requires
            <Self as IteratorSpec>::obeys_prophetic_iter_laws(self) ==>
                forall |j: int| 0 <= j < <Self as IteratorSpec>::remaining(self).len()
                    && <Self as IteratorSpec>::produces(self)[j] ==>
                    predicate.requires((#[trigger] &<Self as IteratorSpec>::remaining(self)[j],)),
            // without the laws, `remaining()` says nothing about the items `predicate` is called on
            !<Self as IteratorSpec>::obeys_prophetic_iter_laws(self) ==>
                forall |x: &Self::Item| #[trigger] predicate.requires((x,)),
        ensures
            iter_state_preserved!(old(self), final(self)),
            <Self as IteratorSpec>::obeys_prophetic_iter_laws(old(self)) ==> {
                let num_remaining = <Self as IteratorSpec>::remaining(final(self)).len() as int;
                &&& <Self as IteratorSpec>::remaining(final(self)).is_prefix_of(<Self as IteratorSpec>::remaining(old(self)))
                &&& <Self as IteratorSpec>::produces(final(self)) ==
                    <Self as IteratorSpec>::produces(old(self)).take(num_remaining)
                &&& <Self as IteratorSpec>::produces(old(self)).skip(num_remaining).all(|p: bool| p)
            },
            <Self as IteratorSpec>::obeys_prophetic_iter_laws(old(self)) ==> (
                if ret is None {
                    <Self as IteratorSpec>::remaining(final(self)) == Seq::empty()
                    && forall |j: int| 0 <= j < <Self as IteratorSpec>::remaining(old(self)).len() ==>
                        predicate.ensures((#[trigger] &<Self as IteratorSpec>::remaining(old(self))[j],), false)
                } else {
                    let k = <Self as IteratorSpec>::remaining(final(self)).len() as int;
                    &&& k < <Self as IteratorSpec>::remaining(old(self)).len()
                    &&& ret == Some(<Self as IteratorSpec>::remaining(old(self))[k])
                    &&& predicate.ensures((&ret.unwrap(),), true)
                    &&& <Self as IteratorSpec>::remaining(final(self)) == <Self as IteratorSpec>::remaining(old(self))[..k]
                    &&& forall |j: int| k < j < <Self as IteratorSpec>::remaining(old(self)).len() ==>
                        predicate.ensures((#[trigger] &<Self as IteratorSpec>::remaining(old(self))[j],), false)
                }),
    ;

    #[cfg_attr(verus_verify_core, verus::trusted)]
    fn rfold<B, F>(self, init: B, f: F) -> (ret: B)
        where Self: Sized, F: FnMut(B, Self::Item) -> B,
        requires
            <Self as IteratorSpec>::obeys_prophetic_iter_laws(&self) ==>
                fold_requires(<Self as IteratorSpec>::remaining(&self).reverse(), <Self as IteratorSpec>::produces(&self).reverse(), init, f),
            // without the laws, `remaining()` says nothing about the items `f` is called on
            !<Self as IteratorSpec>::obeys_prophetic_iter_laws(&self) ==>
                forall |b: B, x: Self::Item| #[trigger] f.requires((b, x)),
        ensures
            <Self as IteratorSpec>::obeys_prophetic_iter_laws(&self) ==>
                fold_post(<Self as IteratorSpec>::remaining(&self).reverse(), <Self as IteratorSpec>::produces(&self).reverse(), init, f, ret),
    ;

    #[cfg_attr(verus_verify_core, verus::trusted)]
    fn try_rfold<B, F, R>(&mut self, init: B, f: F) -> (ret: R)
        where Self: Sized, F: FnMut(B, Self::Item) -> R, R: Try<Output = B>,
        requires
            <Self as IteratorSpec>::obeys_prophetic_iter_laws(self) && try_laws::<R>() ==>
                try_fold_requires(<Self as IteratorSpec>::remaining(self).reverse(), <Self as IteratorSpec>::produces(self).reverse(), init, f),
            // without the laws, `remaining()` says nothing about the items `f` is called on
            !(<Self as IteratorSpec>::obeys_prophetic_iter_laws(self) && try_laws::<R>()) ==>
                forall |b: B, x: Self::Item| #[trigger] f.requires((b, x)),
        ensures
            iter_state_preserved!(old(self), final(self)),
            <Self as IteratorSpec>::obeys_prophetic_iter_laws(old(self)) ==> {
                let num_consumed = <Self as IteratorSpec>::remaining(old(self)).len() - <Self as IteratorSpec>::remaining(final(self)).len();
                &&& <Self as IteratorSpec>::remaining(final(self)).is_prefix_of(<Self as IteratorSpec>::remaining(old(self)))
                &&& try_fold_post(<Self as IteratorSpec>::remaining(old(self)).reverse(), <Self as IteratorSpec>::produces(old(self)).reverse(), init, f, ret,
                    num_consumed, <Self as IteratorSpec>::produces(final(self)).reverse())
            },
    ;

}

// Built under `verus_verify_core` too: its spec extension `ExactSizeIteratorSpec` is part of vstd's API,
// used by vstd's specs and its impls for std types, and by rustlib.
#[verifier::external_trait_specification]
#[verifier::external_trait_extension(ExactSizeIteratorSpec via ExactSizeIteratorSpecImpl)]
pub trait ExExactSizeIterator: Iterator {
    type ExternalTraitSpecificationFor: ExactSizeIterator;

    // An `ExactSizeIterator` can specify its length non-prophetically,
    // i.e., without using `self.remaining().len()`.  This is a hint used by `peek_back`.
    spec fn exact_len(&self) -> usize;

    #[cfg_attr(verus_verify_core, verus::trusted)]
    fn len(&self) -> (len: usize)
        ensures
            self.obeys_prophetic_iter_laws() ==> len == self.remaining().len() == self.produces().len(),
    ;
}

/********************************************************************************
 * Definitions for `IntoIterator` and `FromIterator``
 ********************************************************************************/
// Built under `verus_verify_core` too,
// since rustlib doesn't verify this yet.
#[verifier::external_trait_specification]
pub trait ExIntoIterator {
    type ExternalTraitSpecificationFor: core::iter::IntoIterator;

    type Item;
    type IntoIter: Iterator<Item = Self::Item>;

    #[cfg_attr(verus_verify_core, verus::trusted)]
    fn into_iter(self) -> Self::IntoIter;
}

pub open spec fn iter_into_iter_spec<I: Iterator>(i: I) -> I {
    i
}

// Built under `verus_verify_core` too,
// since rustlib doesn't verify this yet.
#[cfg_attr(verus_verify_core, verus::trusted)]
#[verifier::when_used_as_spec(iter_into_iter_spec)]
pub assume_specification<I: Iterator>[ <I as IntoIterator>::into_iter ](i: I) -> (r: I)
    ensures
        r == i,
;

// Built under `verus_verify_core` too: its spec extension `FromIteratorSpec` is part of vstd's API,
// used by vstd's specs and its impls for std types, and by rustlib.
#[verifier::external_trait_specification]
#[verifier::external_trait_extension(FromIteratorSpec via FromIteratorSpecImpl)]
pub trait ExFromIterator<A>: Sized {
    type ExternalTraitSpecificationFor: FromIterator<A>;

    // `produces` indicates whether the items at indices in `remaining` are actually computed
    #[cfg_attr(verus_verify_core, verus::trusted)]
    spec fn from_iter_ensures(remaining: Seq<A>, produces: Seq<bool>, s: Self) -> bool;

    // from_iter may be nondeterministic, which we represent with an existential
    #[cfg_attr(verus_verify_core, verus::trusted)]
    #[verifier::impls_cannot_extend_spec]
    fn from_iter<T>(iter: T) -> (s: Self)
       where T: IntoIterator<Item = A>
        ensures
            exists |initial: T::IntoIter|
                #[trigger] (T::into_iter).ensures((iter,), initial)
                && (initial.obeys_prophetic_iter_laws() ==>
                    Self::from_iter_ensures(initial.remaining(), initial.produces(), s)),
    ;
}

/********************************************************************************
 * Definitions for `Sum`
 ********************************************************************************/

// Built under `verus_verify_core` too: its spec extension `SumSpec` is part of vstd's API,
// used by vstd's specs and its impls for std types, and by rustlib.
#[verifier::external_trait_specification]
#[verifier::external_trait_extension(SumSpec via SumSpecImpl)]
pub trait ExSum<A>: Sized {
    type ExternalTraitSpecificationFor: Sum<A>;

    #[cfg_attr(verus_verify_core, verus::trusted)]
    spec fn sum_requires(remaining: Seq<A>, produces: Seq<bool>) -> bool;

    #[cfg_attr(verus_verify_core, verus::trusted)]
    spec fn sum_ensures(remaining: Seq<A>, sum: Self) -> bool;

    #[cfg_attr(verus_verify_core, verus::trusted)]
    spec fn sum_consumes_all() -> bool;

    #[cfg_attr(verus_verify_core, verus::trusted)]
    #[verifier::impls_cannot_extend_spec]
    fn sum<I>(iter: I) -> (sum: Self)
        where
            I: Iterator<Item = A>,
        requires
            iter.obeys_prophetic_iter_laws(),
            Self::sum_requires(iter.remaining(), iter.produces()),
        ensures
            Self::sum_ensures(iter.remaining(), sum),
            Self::sum_consumes_all() ==> {
                &&& iter.produces().len() == iter.remaining().len()
                &&& iter.produces().all(|p: bool| p)
            },
    ;
}

/********************************************************************************
 * Definitions for `&mut I`
 ********************************************************************************/
// Forwarding spec impl for the Rust-supplied blanket `impl<I> Iterator for &mut I`.
// Without this, bare method-call syntax on a `i: &mut I` receiver (e.g. `i.remaining()`)
// resolves to these (otherwise uninterpreted) functions on `&mut I` rather than on `I`,
// silently disconnecting clients from `I`'s actual specs.
impl <I> IteratorSpecImpl for &mut I
    where I: Iterator {
    open spec fn obeys_prophetic_iter_laws(&self) -> bool {
        <I as IteratorSpec>::obeys_prophetic_iter_laws(*self)
    }

    #[verifier::prophetic]
    open spec fn remaining(&self) -> Seq<Self::Item> {
        <I as IteratorSpec>::remaining(*self)
    }

    #[verifier::prophetic]
    open spec fn produces(&self) -> Seq<bool> {
        <I as IteratorSpec>::produces(*self)
    }

    open spec fn decrease(&self) -> Option<nat> {
        <I as IteratorSpec>::decrease(*self)
    }

    #[verifier::prophetic]
    open spec fn peek(&self, index: int) -> Option<Self::Item> {
        <I as IteratorSpec>::peek(*self, index)
    }
}

/********************************************************************************
 * Definitions for `enumerate()`
 ********************************************************************************/
#[cfg(not(verus_verify_core))]
#[verifier::external_body]
#[verifier::external_type_specification]
#[verifier::reject_recursive_types(I)]
pub struct ExEnumerate<I>(Enumerate<I>);

// Ghost accessor for the inner iterator
#[cfg_attr(verus_verify_core, verus::trusted)]
pub uninterp spec fn enumerate_iter<I>(e: Enumerate<I>) -> I;

// Define Iter::enumerate's postcondition
#[cfg_attr(verus_verify_core, verus::trusted)]
pub uninterp spec fn enumerate_post<I>(i: I, e: Enumerate<I>) -> bool;

// The count starts at 0, and `enumerate`'s precondition bounds the number of items
// by `usize::MAX`, so the count never overflows and `k as usize` is exact.
// Built under `verus_verify_core` too, since rustlib can't prove this yet:
// `enumerate_post` and `enumerate_iter` are uninterpreted, so they aren't connected to rustlib's `Enumerate` fields.
#[cfg_attr(verus_verify_core, verus::trusted)]
pub broadcast axiom fn enumerate_postcondition<I: IteratorSpec>(i: I, r: Enumerate<I>)
    requires
        i.obeys_prophetic_iter_laws(),
        #[trigger] enumerate_post(i, r),
    ensures
        IteratorSpec::remaining(&r).len() == i.remaining().len(),
        forall|k: int|
            #![trigger IteratorSpec::remaining(&r)[k]]
            #![trigger i.remaining()[k]]
            0 <= k < i.remaining().len() ==> IteratorSpec::remaining(&r)[k] == (k as usize, i.remaining()[k]),
        IteratorSpec::produces(&r) == i.produces(),
        enumerate_iter(r) == i,
        IteratorSpec::decrease(&r) is Some == i.decrease() is Some,
;

impl <I> IteratorSpecImpl for Enumerate<I>
    where I: Iterator {
    open spec fn obeys_prophetic_iter_laws(&self) -> bool {
        enumerate_iter(*self).obeys_prophetic_iter_laws()
    }

    #[cfg_attr(verus_verify_core, verus::trusted)]
    #[verifier::prophetic]
    uninterp spec fn remaining(&self) -> Seq<Self::Item>;

    #[cfg_attr(verus_verify_core, verus::trusted)]
    #[verifier::prophetic]
    uninterp spec fn produces(&self) -> Seq<bool>;

    #[cfg_attr(verus_verify_core, verus::trusted)]
    uninterp spec fn decrease(&self) -> Option<nat>;

    #[verifier::prophetic]
    open spec fn peek(&self, index: int) -> Option<Self::Item> {
        match enumerate_iter(*self).peek(index) {
            Some(x) => Some((index as usize, x)),
            None => None,
        }
    }
}

/********************************************************************************
 * Definitions for `filter()`
 ********************************************************************************/
#[cfg(not(verus_verify_core))]
#[verifier::external_body]
#[verifier::external_type_specification]
#[verifier::reject_recursive_types(I)]
#[verifier::reject_recursive_types(F)]
pub struct ExFilter<I, F>(Filter<I, F>);

// Ghost accessor for the inner iterator
#[cfg_attr(verus_verify_core, verus::trusted)]
pub uninterp spec fn filter_iter<I, F>(r: Filter<I, F>) -> I;

// Ghost accessor for the inner predicate
#[cfg_attr(verus_verify_core, verus::trusted)]
pub uninterp spec fn filter_fun<I, F>(r: Filter<I, F>) -> F;

// Ghost accessor for the decisions at every inner position.
#[cfg_attr(verus_verify_core, verus::trusted)]
#[verifier::prophetic]
pub uninterp spec fn filter_keep<I, F>(r: Filter<I, F>) -> Seq<bool>;

// Define Iter::filter's postcondition
#[cfg_attr(verus_verify_core, verus::trusted)]
pub uninterp spec fn filter_post<I, F>(i: I, f: F, r: Filter<I, F>) -> bool;

// See examples/iterators/map_and_filter.rs for a verified version of this interface.
// Any changes here should first be verified over there.
// Built under `verus_verify_core` too, since rustlib can't prove this yet:
// `filter_post` is uninterpreted, so it isn't connected to rustlib's `Filter` fields.
#[cfg_attr(verus_verify_core, verus::trusted)]
pub broadcast axiom fn filter_postcondition<I, F>(i: I, f: F, r: core::iter::Filter<I, F>)
    where
        I: IteratorSpec,
        F: FnMut(&I::Item) -> bool,
    requires
        #[trigger] filter_post(i, f, r),
    ensures
        {
            let keep = filter_keep(r);
            {
            // Discarding a position requires producing its value and a false predicate result.
            // A position that gets stuck is retained, with a false production flag.
            &&& keep.len() == i.remaining().len()
            &&& forall |j| 0 <= j < keep.len() && !(#[trigger] keep[j]) ==>
                i.produces()[j] && f.ensures((&i.remaining()[j],), false)
            &&& forall |j| 0 <= j < keep.len() && #[trigger] keep[j] ==> {
                let k = i.remaining()[..j].filter_index(|idx: int| keep[idx]).len() as int;
                IteratorSpec::produces(&r)[k] ==>
                    i.produces()[j] && f.ensures((&i.remaining()[j],), true)
            }
            // Completeness: Every inner element the predicate keeps is retained and in order.
            &&& IteratorSpec::remaining(&r) == i.remaining().filter_index(|j: int| keep[j])
            // Expose the size bound and source positions directly for convenience.
            &&& IteratorSpec::produces(&r).len() == IteratorSpec::remaining(&r).len()
            &&& IteratorSpec::remaining(&r).len() <= i.remaining().len()
            &&& forall |k| #![trigger IteratorSpec::remaining(&r)[k]] 0 <= k < IteratorSpec::remaining(&r).len() ==>
                    exists |j| 0 <= j < i.remaining().len()
                        && IteratorSpec::remaining(&r)[k] == #[trigger] i.remaining()[j]
                        && keep[j]
                        && k == i.remaining()[..j].filter_index(|idx: int| keep[idx]).len()
                        && (IteratorSpec::produces(&r)[k] ==>
                            i.produces()[j] && f.ensures((&i.remaining()[j],), true))
            &&& IteratorSpec::decrease(&r) is Some == i.decrease() is Some
            &&& filter_iter(r) == i
            &&& filter_fun(r) == f
            }
        },
;

impl <I, P> IteratorSpecImpl for core::iter::Filter<I, P>
    where
        I: Iterator + IteratorSpec,
        P: FnMut(&I::Item) -> bool,
{
    open spec fn obeys_prophetic_iter_laws(&self) -> bool {
        filter_iter(*self).obeys_prophetic_iter_laws()
    }

    #[cfg_attr(verus_verify_core, verus::trusted)]
    #[verifier::prophetic]
    uninterp spec fn remaining(&self) -> Seq<Self::Item>;

    #[cfg_attr(verus_verify_core, verus::trusted)]
    #[verifier::prophetic]
    uninterp spec fn produces(&self) -> Seq<bool>;

    #[cfg_attr(verus_verify_core, verus::trusted)]
    uninterp spec fn decrease(&self) -> Option<nat>;

    // `filter` cannot make a useful static guess about which element will be returned at a given index,
    // since that depends on prophetic evaluations of the predicate.
    open spec fn peek(&self, index: int) -> Option<Self::Item> {
        None
    }
}

/********************************************************************************
 * Definitions for fold and try_fold
 ********************************************************************************/

#[cfg_attr(verus_verify_core, verus::trusted)]
#[verifier::prophetic]
pub open spec fn fold_prefix<A, B, F: FnMut(B, A) -> B>(
    items: Seq<A>, produces: Seq<bool>, init: B, f: F, bs: Seq<B>,
) -> bool {
    &&& 1 <= bs.len() <= items.len() + 1
    &&& bs[0] == init
    &&& produces.take(bs.len() - 1).all(|p: bool| p)
    &&& forall |j: int| 0 <= j < bs.len() - 1 ==>
        f.requires((bs[j], #[trigger] items[j]))
        && f.ensures((bs[j], items[j]), bs[j + 1])
}

#[cfg_attr(verus_verify_core, verus::trusted)]
#[verifier::prophetic]
pub open spec fn fold_requires<A, B, F: FnMut(B, A) -> B>(
    items: Seq<A>, produces: Seq<bool>, init: B, f: F,
) -> bool {
    forall |bs: Seq<B>| (
        // If all of the intermediate computations succeed,
        #[trigger] fold_prefix(items, produces, init, f, bs)
            // and we produce the next item
            && bs.len() - 1 < items.len()
            && produces[bs.len() - 1]) ==>
            // then we can call f on the last set of inputs
            f.requires((bs.last(), items[bs.len() - 1]))
}

#[cfg_attr(verus_verify_core, verus::trusted)]
#[verifier::prophetic]
pub open spec fn fold_post<A, B, F: FnMut(B, A) -> B>(
    items: Seq<A>, produces: Seq<bool>, init: B, f: F, result: B,
) -> bool {
    &&& produces.len() == items.len()
    &&& produces.all(|p: bool| p)
    &&& exists |bs: Seq<B>| #![trigger bs.len()] #![trigger bs.last()] fold_prefix(items, produces, init, f, bs)
        && bs.len() == items.len() + 1 && result == bs.last()
}

#[cfg_attr(verus_verify_core, verus::trusted)]
#[verifier::prophetic]
pub open spec fn try_fold_prefix<A, B, R: Try<Output = B>, F: FnMut(B, A) -> R>(
    items: Seq<A>, produces: Seq<bool>, init: B, f: F, bs: Seq<B>, results: Seq<R>,
) -> bool {
    &&& bs.len() == results.len() + 1
    &&& results.len() <= items.len()
    &&& bs[0] == init
    &&& produces.take(results.len() as int).all(|p: bool| p)
    &&& forall |j: int| #![trigger results[j]] #![trigger items[j]] 0 <= j < results.len() ==>
        f.requires((bs[j], items[j]))
        && f.ensures((bs[j], items[j]), results[j])
        && results[j].branch_model() == ControlFlow::Continue(bs[j + 1])
}

#[cfg_attr(verus_verify_core, verus::trusted)]
#[verifier::prophetic]
pub open spec fn try_fold_requires<A, B, R: Try<Output = B>, F: FnMut(B, A) -> R>(
    items: Seq<A>, produces: Seq<bool>, init: B, f: F,
) -> bool {
    forall |bs: Seq<B>, results: Seq<R>| (
        // If all of the intermediate computations succeed,
        #[trigger] try_fold_prefix(items, produces, init, f, bs, results)
            // and we produce the next item
            && results.len() < items.len()
            && produces[results.len() as int]) ==>
            // then we can call f on the last set of inputs
            f.requires((bs.last(), items[results.len() as int]))
}

/// `consumed` counts items up to and including the failing item
#[cfg_attr(verus_verify_core, verus::trusted)]
#[verifier::prophetic]
pub open spec fn try_fold_post<A, B, R: Try<Output = B>, F: FnMut(B, A) -> R>(
    items: Seq<A>, produces: Seq<bool>, init: B, f: F, result: R, consumed: int,
    remaining_produces: Seq<bool>,
) -> bool {
    &&& remaining_produces == produces.skip(consumed)
    &&& produces.take(consumed).all(|p: bool| p)
    &&& try_laws::<R>() ==> match result.branch_model() {
        ControlFlow::Continue(output) =>
            consumed == items.len()
            && exists |bs: Seq<B>, results: Seq<R>|
                #[trigger] try_fold_prefix(items, produces, init, f, bs, results)
                && results.len() == items.len() && output == bs.last(),
        ControlFlow::Break(residual) =>
            1 <= consumed <= items.len()
            && exists |bs: Seq<B>, results: Seq<R>, failed: R|
                try_fold_prefix(items, produces, init, f, bs, results)
                && results.len() == consumed - 1
                && results.len() < items.len()
                && {
                    produces[results.len() as int]
                    && f.requires((bs.last(), items[results.len() as int]))
                    && #[trigger] f.ensures((bs.last(), items[results.len() as int]), failed)
                    && failed.branch_model() == ControlFlow::Break(residual)
                },
    }
}

/********************************************************************************
 * Definitions for `map()`
 ********************************************************************************/
#[cfg(not(verus_verify_core))]
#[verifier::external_body]
#[verifier::external_type_specification]
#[verifier::reject_recursive_types(I)]
#[verifier::reject_recursive_types(F)]
pub struct ExMap<I, F>(core::iter::Map<I, F>);

// Ghost accessor for the inner iterator
#[cfg_attr(verus_verify_core, verus::trusted)]
pub uninterp spec fn map_iter<I, F>(r: core::iter::Map<I, F>) -> I;

// Ghost accessor for the inner function
#[cfg_attr(verus_verify_core, verus::trusted)]
pub uninterp spec fn map_fun<I, F>(r: core::iter::Map<I, F>) -> F;

// Define Iter::map's postcondition
#[cfg_attr(verus_verify_core, verus::trusted)]
pub uninterp spec fn map_post<I, F>(i: I, f: F, r: core::iter::Map<I, F>) -> bool;

// See examples/iterators/map_and_filter.rs for a verified version of this interface.
// Any changes here should first be verified over there.
// Built under `verus_verify_core` too, since rustlib can't prove this yet:
// `map_post` is uninterpreted, so it isn't connected to rustlib's `Map` fields.
#[cfg_attr(verus_verify_core, verus::trusted)]
pub broadcast axiom fn map_postcondition<I, F>(i: I, f: F, r: core::iter::Map<I, F>)
    where
        I: IteratorSpec,
        F: FnMut<(I::Item,)>,
    requires
        #[trigger] map_post(i, f, r),
    ensures
        IteratorSpec::remaining(&r).len() == i.remaining().len(),
        IteratorSpec::produces(&r).len() == IteratorSpec::remaining(&r).len(),
        forall |k| #![trigger IteratorSpec::remaining(&r)[k]] #![trigger IteratorSpec::produces(&r)[k]]
            0 <= k < IteratorSpec::remaining(&r).len() && IteratorSpec::produces(&r)[k] ==>
            i.produces()[k] && f.ensures((i.remaining()[k],), IteratorSpec::remaining(&r)[k]),
        IteratorSpec::decrease(&r) is Some == i.decrease() is Some,
        map_iter(r) == i,
        map_fun(r) == f,
;

impl <B, I, F> IteratorSpecImpl for core::iter::Map<I, F>
    where
        I: Iterator + IteratorSpec,
        F: FnMut(I::Item) -> B,
{

    open spec fn obeys_prophetic_iter_laws(&self) -> bool {
        map_iter(*self).obeys_prophetic_iter_laws()
    }

    #[cfg_attr(verus_verify_core, verus::trusted)]
    #[verifier::prophetic]
    uninterp spec fn remaining(&self) -> Seq<B>;

    #[cfg_attr(verus_verify_core, verus::trusted)]
    #[verifier::prophetic]
    uninterp spec fn produces(&self) -> Seq<bool>;

    #[cfg_attr(verus_verify_core, verus::trusted)]
    uninterp spec fn decrease(&self) -> Option<nat>;

    #[verifier::prophetic]
    open spec fn peek(&self, index: int) -> Option<B> {
        match map_iter(*self).peek(index) {
            Some(v) => {
                let x = choose |x| map_fun(*self).ensures((v,), x);
                Some(x)
            }
            None => None,
        }
    }
}

impl <B, I, F> DoubleEndedIteratorSpecImpl for core::iter::Map<I, F>
    where I: DoubleEndedIterator + IteratorSpec,
          F: FnMut(I::Item) -> B,
{
    #[verifier::prophetic]
    open spec fn peek_back(&self, index: int) -> Option<B> {
        match map_iter(*self).peek_back(index) {
            Some(v) => {
                let x = choose |x| map_fun(*self).ensures((v,), x);
                Some(x)
            }
            None => None,
        }
    }
}

/********************************************************************************
 * Definitions for `rev()`
 ********************************************************************************/
#[cfg(not(verus_verify_core))]
#[verifier::external_body]
#[verifier::external_type_specification]
#[verifier::reject_recursive_types(I)]
pub struct ExRev<I>(Rev<I>);

// Ghost accessor for the inner iterator
#[cfg_attr(verus_verify_core, verus::trusted)]
pub uninterp spec fn rev_iter<I>(r: Rev<I>) -> I;

// Define Iter::rev's postcondition
#[cfg_attr(verus_verify_core, verus::trusted)]
pub uninterp spec fn rev_post<I>(i: I, r: Rev<I>) -> bool;

// Built under `verus_verify_core` too, since rustlib can't prove this yet:
// `rev_post` is uninterpreted, so it isn't connected to rustlib's `Rev` fields.
#[cfg_attr(verus_verify_core, verus::trusted)]
pub broadcast axiom fn rev_postcondition<I: DoubleEndedIteratorSpec>(i: I, r: Rev<I>)
    requires
        #[trigger] rev_post(i, r),
    ensures
        IteratorSpec::remaining(&r) == IteratorSpec::remaining(&i).reverse(),
        IteratorSpec::produces(&r) == i.produces().reverse(),
        IteratorSpec::decrease(&r) is Some == i.decrease() is Some,
;

impl <I> IteratorSpecImpl for Rev<I>
    where I: DoubleEndedIterator + DoubleEndedIteratorSpec {
    open spec fn obeys_prophetic_iter_laws(&self) -> bool {
        rev_iter(*self).obeys_prophetic_iter_laws()
    }

    #[verifier::prophetic]
    closed spec fn remaining(&self) -> Seq<Self::Item> {
        rev_iter(*self).remaining().reverse()
    }

    #[verifier::prophetic]
    closed spec fn produces(&self) -> Seq<bool> {
        rev_iter(*self).produces().reverse()
    }

    closed spec fn decrease(&self) -> Option<nat> {
        rev_iter(*self).decrease()
    }

    #[verifier::prophetic]
    open spec fn peek(&self, index: int) -> Option<Self::Item> {
        rev_iter(*self).peek_back(index)
    }
}

impl <I> DoubleEndedIteratorSpecImpl for Rev<I>
    where I: DoubleEndedIterator + IteratorSpec {

    #[verifier::prophetic]
    open spec fn peek_back(&self, index: int) -> Option<Self::Item> {
        rev_iter(*self).peek(index)
    }
}

/********************************************************************************
 * Definitions for `skip()`
 ********************************************************************************/
#[cfg(not(verus_verify_core))]
#[verifier::external_body]
#[verifier::external_type_specification]
#[verifier::reject_recursive_types(I)]
pub struct ExSkip<I>(Skip<I>);

// Ghost accessor for the inner iterator
#[cfg_attr(verus_verify_core, verus::trusted)]
pub uninterp spec fn skip_iter<I>(s: Skip<I>) -> I;

// Ghost accessor for the initial count of items to skip
#[cfg_attr(verus_verify_core, verus::trusted)]
pub uninterp spec fn skip_init_n<I>(s: Skip<I>) -> usize;

// Define Iter::skip's postcondition
#[cfg_attr(verus_verify_core, verus::trusted)]
pub uninterp spec fn skip_post<I>(i: I, n: usize, s: Skip<I>) -> bool;

// Built under `verus_verify_core` too, since rustlib can't prove this yet:
// `skip_post` is uninterpreted, so it isn't connected to rustlib's `Skip` fields.
#[cfg_attr(verus_verify_core, verus::trusted)]
pub broadcast axiom fn skip_postcondition<I: IteratorSpec>(i: I, n: usize, r: Skip<I>)
    requires
        i.obeys_prophetic_iter_laws(),
        #[trigger] skip_post(i, n, r),
    ensures
        IteratorSpec::remaining(&r) == if i.remaining().len() < n { Seq::empty() } else { i.remaining()[n..] },
        IteratorSpec::produces(&r) == if i.remaining().len() < n { Seq::empty() } else { i.produces()[n..] },
        skip_iter(r) == i,
        skip_init_n(r) == n,
        IteratorSpec::decrease(&r) is Some == i.decrease() is Some,
;

impl <I> IteratorSpecImpl for Skip<I>
    where I: Iterator {
    open spec fn obeys_prophetic_iter_laws(&self) -> bool {
        skip_iter(*self).obeys_prophetic_iter_laws()
    }

    #[cfg_attr(verus_verify_core, verus::trusted)]
    #[verifier::prophetic]
    uninterp spec fn remaining(&self) -> Seq<Self::Item>;

    #[cfg_attr(verus_verify_core, verus::trusted)]
    #[verifier::prophetic]
    uninterp spec fn produces(&self) -> Seq<bool>;

    #[cfg_attr(verus_verify_core, verus::trusted)]
    uninterp spec fn decrease(&self) -> Option<nat>;

    #[verifier::prophetic]
    open spec fn peek(&self, index: int) -> Option<Self::Item> {
        skip_iter(*self).peek(skip_init_n(*self) + index)
    }
}

impl <I> DoubleEndedIteratorSpecImpl for Skip<I>
    where I: DoubleEndedIteratorSpec + ExactSizeIteratorSpec
{
    #[verifier::prophetic]
    open spec fn peek_back(&self, index: int) -> Option<Self::Item> {
        // Skip only drops elements from the front, so the back of the skipped
        // sequence coincides with the back of the inner iterator, as long as
        // `index` stays within the (un-skipped) remaining elements.
        let len = skip_iter(*self).exact_len();
        if len < skip_init_n(*self) || index >= len - skip_init_n(*self) {
            None
        } else {
            skip_iter(*self).peek_back(index)
        }
    }
}

/********************************************************************************
 * Definitions for `take()`
 ********************************************************************************/
#[cfg(not(verus_verify_core))]
#[verifier::external_body]
#[verifier::external_type_specification]
#[verifier::reject_recursive_types(I)]
pub struct ExTake<I>(Take<I>);

// Ghost accessor for the inner iterator
#[cfg_attr(verus_verify_core, verus::trusted)]
pub uninterp spec fn take_iter<I>(r: Take<I>) -> I;

// Ghost accessor for the count
#[cfg_attr(verus_verify_core, verus::trusted)]
pub uninterp spec fn take_count<I>(r: Take<I>) -> usize;

// Define Iter::take's postcondition
#[cfg_attr(verus_verify_core, verus::trusted)]
pub uninterp spec fn take_post<I>(i: I, n: usize, t: Take<I>) -> bool;

// See examples/iterators/take.rs for a verified version of this interface.
// Any changes here should first be verified over there.
// Built under `verus_verify_core` too, since rustlib can't prove this yet:
// `take_post` is uninterpreted, so it isn't connected to rustlib's `Take` fields.
#[cfg_attr(verus_verify_core, verus::trusted)]
pub broadcast axiom fn take_postcondition<I: IteratorSpec>(i: I, n: usize, r: Take<I>)
    requires
        i.obeys_prophetic_iter_laws(),
        #[trigger] take_post(i, n, r),
    ensures
        IteratorSpec::remaining(&r) == if i.remaining().len() < n { i.remaining() } else { i.remaining()[..n] },
        IteratorSpec::produces(&r) == if i.remaining().len() < n { i.produces() } else { i.produces()[..n] },
        take_iter(r) == i,
        take_count(r) == n,
        IteratorSpec::decrease(&r) is Some,
;

impl <I> IteratorSpecImpl for Take<I>
    where I: Iterator {
    open spec fn obeys_prophetic_iter_laws(&self) -> bool {
        take_iter(*self).obeys_prophetic_iter_laws()
    }

    #[cfg_attr(verus_verify_core, verus::trusted)]
    #[verifier::prophetic]
    uninterp spec fn remaining(&self) -> Seq<Self::Item>;

    #[cfg_attr(verus_verify_core, verus::trusted)]
    #[verifier::prophetic]
    uninterp spec fn produces(&self) -> Seq<bool>;

    #[cfg_attr(verus_verify_core, verus::trusted)]
    uninterp spec fn decrease(&self) -> Option<nat>;

    #[verifier::prophetic]
    open spec fn peek(&self, index: int) -> Option<Self::Item> {
        take_iter(*self).peek(index)
    }
}

impl <I> DoubleEndedIteratorSpecImpl for Take<I>
    where I: DoubleEndedIteratorSpec + ExactSizeIteratorSpec
{
    #[verifier::prophetic]
    open spec fn peek_back(&self, index: int) -> Option<Self::Item> {
        let len = take_iter(*self).exact_len();
        if len < take_count(*self) {
            None
        } else {
            take_iter(*self).peek_back(len - take_count(*self) - index - 1)
        }
    }
}

/********************************************************************************
 * Definitions for `zip()`
 ********************************************************************************/
#[cfg(not(verus_verify_core))]
#[verifier::external_body]
#[verifier::external_type_specification]
#[verifier::reject_recursive_types(A)]
#[verifier::reject_recursive_types(B)]
pub struct ExZip<A, B>(Zip<A, B>);

// Ghost accessor for the first inner iterator
#[cfg_attr(verus_verify_core, verus::trusted)]
pub uninterp spec fn zip_iter_fst<A, B>(z: Zip<A, B>) -> A;

// Ghost accessor for the second inner iterator
#[cfg_attr(verus_verify_core, verus::trusted)]
pub uninterp spec fn zip_iter_snd<A, B>(z: Zip<A, B>) -> B;

impl<A, B> IteratorSpecImpl for Zip<A, B>
    where A: Iterator + IteratorSpec, B: Iterator + IteratorSpec
{
    open spec fn obeys_prophetic_iter_laws(&self) -> bool {
        &&& zip_iter_fst(*self).obeys_prophetic_iter_laws()
        &&& zip_iter_snd(*self).obeys_prophetic_iter_laws()
    }

    #[verifier::prophetic]
    closed spec fn remaining(&self) -> Seq<Self::Item> {
        zip_iter_fst(*self).remaining().zip_truncate(zip_iter_snd(*self).remaining())
    }

    #[verifier::prophetic]
    closed spec fn produces(&self) -> Seq<bool> {
        zip_iter_fst(*self).produces().zip_truncate(zip_iter_snd(*self).produces()).map_values(|p: (bool, bool)| p.0 && p.1)
    }

    closed spec fn decrease(&self) -> Option<nat> {
        match (zip_iter_fst(*self).decrease(), zip_iter_snd(*self).decrease()) {
            (Some(a), Some(b)) => if a <= b { Some(a) } else { Some(b) },
            (Some(a), None) => Some(a),
            (None, Some(b)) => Some(b),
            (None, None) => None,
        }
    }

    #[verifier::prophetic]
    open spec fn peek(&self, index: int) -> Option<Self::Item> {
        match (zip_iter_fst(*self).peek(index), zip_iter_snd(*self).peek(index)) {
            (Some(a), Some(b)) => Some((a, b)),
            _ => None,
        }
    }
}

// Define Iter::zip's postcondition
#[cfg_attr(verus_verify_core, verus::trusted)]
pub uninterp spec fn zip_post<I, U, Z>(i: I, other: U, r: Z) -> bool;

// Built under `verus_verify_core` too, since rustlib can't prove this yet:
// `zip_post` is uninterpreted, so it isn't connected to rustlib's `Zip` fields.
#[cfg_attr(verus_verify_core, verus::trusted)]
pub broadcast axiom fn zip_postcondition<I, U>(i: I, other: U, r: Zip<I, <U as IntoIterator>::IntoIter>)
    where
            I: Sized + IteratorSpec,
            U: IntoIterator, //Spec,
    requires
        i.obeys_prophetic_iter_laws(),
        #[trigger] zip_post(i, other, r),
    ensures
        (U::into_iter).ensures((other,), zip_iter_snd(r)),
        zip_iter_fst(r) == i,
        IteratorSpec::remaining(&r) == i.remaining().zip_truncate(zip_iter_snd(r).remaining()),
        IteratorSpec::produces(&r) == i.produces().zip_truncate(zip_iter_snd(r).produces()).map_values(|p: (bool, bool)| p.0 && p.1),
        IteratorSpec::decrease(&r) is Some == (i.decrease() is Some || zip_iter_snd(r).decrease() is Some),
;

/********************************************************************************
 * Defines a convenient wrapper type that bundles state and invariants needed
 * for ergonomic for-loop support.
 ********************************************************************************/

pub struct VerusForLoopWrapper<I: Iterator> {
    pub index: Ghost<int>,
    pub snapshot: Ghost<I>,
    pub iter: I,
    pub history: Ghost<Seq<I::Item>>,
}

impl <I: Iterator> VerusForLoopWrapper<I> {
    #[verifier::prophetic]
    pub open spec fn seq(self) -> Seq<I::Item> {
        self.snapshot@.remaining()
    }

    // Keep the interface for history and seq the same
    pub open spec fn history(self) -> Seq<I::Item> {
        self.history@
    }

    pub open spec fn index(self) -> int {
        self.index@
    }

    /// These properties help maintain the properties in wf,
    /// but they don't need to be exposed to the client
    #[verifier::prophetic]
    pub closed spec fn wf_inner(self) -> bool {
        &&& self.iter.remaining().len() == self.seq().len() - self.index()
        &&& forall |i| 0 <= i < self.iter.remaining().len() ==> #[trigger] self.iter.remaining()[i] == self.seq()[self.index() + i]
        &&& self.index() <= self.snapshot@.produces().len()
        &&& self.iter.produces() == self.snapshot@.produces().skip(self.index())
    }

    /// These properties are needed for the client code to verify
    #[verifier::prophetic]
    pub open spec fn wf(self) -> bool {
        &&& 0 <= self.index() <= self.seq().len()
        &&& self.wf_inner()
        &&& self.iter.obeys_prophetic_iter_laws() ==> {
                &&& self.history@.len() == self.index()
                &&& forall |i| 0 <= i < self.index() ==> #[trigger] self.history@[i] == self.seq()[i]
                &&& self.snapshot@.produces().take(self.index()).all(|p: bool| p)
            }
    }

    /// Bundle the real iterator with its ghost state and loop invariants
    pub fn new(iter: I) -> (s: Self)
        ensures
            s.index == 0,
            s.snapshot == iter,
            s.iter == iter,
            s.history@ == Seq::<I::Item>::empty(),
            s.wf(),
    {
        broadcast use group_seq_lemmas;
        proof {
            assert(iter.produces().skip(0) =~= iter.produces());
        }
        VerusForLoopWrapper {
            index: Ghost(0),
            snapshot: Ghost(iter),
            iter,
            history: Ghost(Seq::empty()),
        }
    }

    /// Advance the underlying (real) iterator and prove
    /// that the loop invariants are preserved.
    pub fn next(&mut self) -> (ret: Option<I::Item>)
        requires
            old(self).wf(),
        ensures
            final(self).seq() == old(self).seq(),
            final(self).index() == old(self).index() + if ret is Some { 1int } else { 0 },
            final(self).snapshot == old(self).snapshot,
            final(self).iter.obeys_prophetic_iter_laws() ==> final(self).wf(),
            final(self).iter.obeys_prophetic_iter_laws() && ret is None ==>
                final(self).index() == final(self).seq().len()
                    && final(self).snapshot@.produces().all(|p: bool| p),
            final(self).iter.obeys_prophetic_iter_laws() ==> (ret matches Some(r) ==>
                r == old(self).seq()[old(self).index()] && old(self).snapshot@.produces()[old(self).index()]),
            // History updates always hold
            ret matches Some(i) ==> final(self).history@ == old(self).history@.push(i),
            ret is None ==> final(self).history@ == old(self).history@,
            // All of the standard Iterator::next guarantees still hold
            exists |m: &mut I| #![auto] (I::next).ensures((m,), ret) && *m == old(self).iter && *final(m) == final(self).iter,
            // The facts the loop's default `decreases` needs, stated directly:
            // in rustlib's core, `Iterator::next` has shadow data,
            // so `(I::next).ensures` above gives the caller nothing.
            iter_state_preserved!(&old(self).iter, &final(self).iter),
            old(self).iter.obeys_prophetic_iter_laws() && ret is Some && final(self).iter.decrease() is Some ==>
                decreases_to!(old(self).iter.decrease()->0 => final(self).iter.decrease()->0),
    {
        let ghost old_history = self.history@;
        let ret = self.iter.next();
        if ret.is_some() {
            self.history = Ghost(old_history.push(ret->0));
        }
        proof {
            broadcast use group_seq_lemmas;
            if ret.is_some() {
                self.index@ = self.index@ + 1;
            }
            if self.iter.obeys_prophetic_iter_laws() {
                assert(self.snapshot@.produces().len() == self.seq().len());
                assert(self.iter.produces() =~= self.snapshot@.produces().skip(self.index()));
                if ret.is_none() {
                    assert(self.snapshot@.produces().take(self.index()) =~= self.snapshot@.produces());
                }
            }
        }
        ret
    }
}

// Artificial function used when we desguar a for loop.
// It helps bring the definition of `peek` into scope,
// resulting in better automation for some proofs.
pub open spec fn trigger_peek_implications<T>(x: T) -> bool { true }

/********************************************************************************
 * Definitions for the Step trait
 ********************************************************************************/
// Built under `verus_verify_core` too: its spec extension `StepSpec` is part of vstd's API,
// used by vstd's specs and its impls for std types, and by rustlib.
#[verifier::external_trait_specification]
#[verifier::external_trait_extension(StepSpec via StepSpecImpl)]
pub trait ExIterStep: Clone + PartialOrd + Sized {
    type ExternalTraitSpecificationFor: core::iter::Step;

    // REVIEW: it would be nice to be able to use SpecOrd::spec_lt (not yet supported)
    // TODO: We should now be able to use cmp_spec or partial_cmp_spec here.
    #[cfg_attr(verus_verify_core, verus::trusted)]
    spec fn spec_is_lt(self, other: Self) -> bool;

    spec fn spec_steps_between(self, end: Self) -> Option<usize>;

    spec fn spec_steps_between_int(self, end: Self) -> int;

    #[cfg_attr(verus_verify_core, verus::trusted)]
    spec fn spec_forward_checked(self, count: usize) -> Option<Self>;

    spec fn spec_forward_checked_int(self, count: int) -> Option<Self>;

    spec fn spec_backward_checked(self, count: usize) -> Option<Self>;

    spec fn spec_backward_checked_int(self, count: int) -> Option<Self>;
}


/********************************************************************************
 * Collect our broadcast definitions
 ********************************************************************************/

pub broadcast group group_iter_axioms {
    enumerate_postcondition,
    rev_postcondition,
    zip_postcondition,
    filter_postcondition,
    take_postcondition,
    skip_postcondition,
    map_postcondition,
}

} // verus!

/********************************************************************************
 * Concrete `Sum` models for the primitive integer types
 ********************************************************************************/

macro_rules! int_sum_spec {
    (by_ref $t:ty) => {
        verus_skip_verusfmt! {

        impl<'a> SumSpecImpl<&'a $t> for $t {
            open spec fn sum_requires(remaining: Seq<&'a $t>, produces: Seq<bool>) -> bool {
                <$t as SumSpec<$t>>::sum_requires(remaining.unref(), produces)
            }

            open spec fn sum_ensures(remaining: Seq<&'a $t>, sum: Self) -> bool {
                <$t as SumSpec<$t>>::sum_ensures(remaining.unref(), sum)
            }

            open spec fn sum_consumes_all() -> bool {
                <$t as SumSpec<$t>>::sum_consumes_all()
            }
        }

        } // verus_skip_verusfmt!
    };

    ($t:ty, $sum_fn:ident, $max:expr) => {
        int_sum_spec!(by_ref $t);
        verus_skip_verusfmt! {

        pub open spec fn $sum_fn(remaining: Seq<$t>) -> int {
            remaining.fold_left(0, |sum: int, value: $t| sum + value)
        }

        impl SumSpecImpl<$t> for $t {
            open spec fn sum_requires(remaining: Seq<$t>, produces: Seq<bool>) -> bool {
                // Callers with a bound on the unsigned total can skip the quantified prefix proof.
                $sum_fn(remaining) <= $max || (forall |i: int|
                    0 < i <= remaining.len() && produces.take(i).all(|p: bool| p) ==>
                        #[trigger] $sum_fn(remaining.take(i)) <= $max)
            }

            open spec fn sum_ensures(remaining: Seq<$t>, sum: Self) -> bool {
                sum as int == $sum_fn(remaining)
            }

            open spec fn sum_consumes_all() -> bool {
                true
            }
        }

        } // verus_skip_verusfmt!
    };

    ($t:ty, $sum_fn:ident, $min:expr, $max:expr) => {
        int_sum_spec!(by_ref $t);
        verus_skip_verusfmt! {

        pub open spec fn $sum_fn(remaining: Seq<$t>) -> int {
            remaining.fold_left(0, |sum: int, value: $t| sum + value)
        }

        impl SumSpecImpl<$t> for $t {
            open spec fn sum_requires(remaining: Seq<$t>, produces: Seq<bool>) -> bool {
                forall |i: int| 0 < i <= remaining.len() && produces.take(i).all(|p: bool| p) ==>
                    $min <= #[trigger] $sum_fn(remaining.take(i)) <= $max
            }

            open spec fn sum_ensures(remaining: Seq<$t>, sum: Self) -> bool {
                sum as int == $sum_fn(remaining)
            }

            open spec fn sum_consumes_all() -> bool {
                true
            }
        }

        } // verus_skip_verusfmt!
    };
}

int_sum_spec!(u8, u8_sum, u8::MAX);
int_sum_spec!(u16, u16_sum, u16::MAX);
int_sum_spec!(u32, u32_sum, u32::MAX);
int_sum_spec!(u64, u64_sum, u64::MAX);
int_sum_spec!(u128, u128_sum, u128::MAX);
int_sum_spec!(usize, usize_sum, usize::MAX);
int_sum_spec!(i8, i8_sum, i8::MIN, i8::MAX);
int_sum_spec!(i16, i16_sum, i16::MIN, i16::MAX);
int_sum_spec!(i32, i32_sum, i32::MIN, i32::MAX);
int_sum_spec!(i64, i64_sum, i64::MIN, i64::MAX);
int_sum_spec!(i128, i128_sum, i128::MIN, i128::MAX);
int_sum_spec!(isize, isize_sum, isize::MIN, isize::MAX);
