#![feature(rustc_attrs)]
#![allow(unused_imports)]

use super::prelude::*;
#[cfg(verus_keep_ghost)]
use super::std_specs::pin::PinAdditionalSpecFns;
use core::future::*;
use core::pin::Pin;
use core::task::{Context, Poll};

verus! {

#[verifier::external_trait_specification]
#[verifier::external_trait_extension(FutureSpec via FutureSpecImpl)]
pub trait ExFuture {
    type ExternalTraitSpecificationFor: core::future::Future;

    type Output;

    /// Whether this future obeys the specification below on `poll`,
    /// so that awaiting it returns `view()`.
    spec fn obeys_future_laws(&self) -> bool;

    /// The value that awaiting this future will return.
    #[verifier::prophetic]
    spec fn view(&self) -> Self::Output;

    fn poll(self: Pin<&mut Self>, cx: &mut Context<'_>) -> (r: Poll<Self::Output>)
        ensures
            ({
                let m = self.mut_ref();
                &&& m.future.value().obeys_future_laws() == m.current.obeys_future_laws()
                &&& m.current.obeys_future_laws() ==> match r {
                    Poll::Ready(v) => v == m.current.view() && future_awaited(m.current),
                    Poll::Pending => {
                        &&& m.future.value().view() == m.current.view()
                        &&& future_awaited(m.future.value()) ==> future_awaited(m.current)
                    },
                }
            }),
    ;
}

#[verifier::external_trait_specification]
pub trait ExIntoFuture {
    type ExternalTraitSpecificationFor: core::future::IntoFuture;

    type Output;

    type IntoFuture: Future<Output = Self::Output>;

    fn into_future(self) -> Self::IntoFuture;
}

pub assume_specification<F: Future>[ <F as IntoFuture>::into_future ](f: F) -> (r:
    <F as IntoFuture>::IntoFuture)
    ensures
        r == f,
;

pub trait FutureAdditionalSpecFns<T>: Future<Output = T> {
    #[verifier::prophetic]
    spec fn awaited(&self) -> bool;
}

impl<V, T: Future<Output = V>> FutureAdditionalSpecFns<V> for T {
    #[verifier::prophetic]
    open spec fn awaited(&self) -> bool {
        future_awaited(self)
    }
}

/// The definition of `FutureAdditionalSpecFns::awaited`. This has no `Future` bound,
/// so that it can be used in the specification of `Future::poll` above.
#[doc(hidden)]
#[verifier::prophetic]
pub uninterp spec fn future_awaited<F: ?Sized>(f: &F) -> bool;

/// Loop invariant for the `loop` in the desugaring of `.await`,
/// where `init` is the future being awaited and `cur` is its current state.
/// Do not use this directly.
#[doc(hidden)]
#[verifier::prophetic]
pub open spec fn await_loop_invariant<F: Future>(init: F, cur: F) -> bool {
    &&& cur.obeys_future_laws() == init.obeys_future_laws()
    &&& init.obeys_future_laws() ==> {
        &&& cur@ == init@
        &&& future_awaited(&cur) ==> future_awaited(&init)
    }
}

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExResumeTy(core::future::ResumeTy);

pub assume_specification<'a, 'b>[ core::future::get_context ](cx: core::future::ResumeTy) -> &'a mut Context<'b>;

// Do not call this function. This models the `yield` in the desugaring of the `await` keyword.
#[verifier::external_body]
fn exec_yield<Y, R>(
    #[allow(unused_variables)]
    y: Y,
) -> R
    opens_invariants any
{
    unimplemented!()
}

} // verus!
