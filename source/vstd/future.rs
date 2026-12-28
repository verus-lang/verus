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

    /// Whether this future will be awaited, i.e., polled until it returns `Ready`.
    #[verifier::prophetic]
    spec fn awaited(&self) -> bool;

    fn poll(self: Pin<&mut Self>, cx: &mut Context<'_>) -> (r: Poll<Self::Output>)
        ensures
            ({
                let m = self.mut_ref();
                &&& m.future.value().obeys_future_laws() == m.current.obeys_future_laws()
                &&& m.current.obeys_future_laws() ==> match r {
                    Poll::Ready(v) => v == m.current.view() && m.current.awaited(),
                    Poll::Pending => {
                        &&& m.future.value().view() == m.current.view()
                        &&& m.future.value().awaited() ==> m.current.awaited()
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

/// The loop invariant of the `loop` in the desugaring of `.await`.
///
/// Rust desugars `e.await` into a loop that polls the future until it returns `Ready`,
/// yielding back to the caller of the enclosing async function each time `poll` returns
/// `Pending`. Verus translates this desugaring as-is, but adds a ghost snapshot `init`
/// of the future before the loop, and uses this invariant to relate the current state
/// of the future, `cur`, to `init`:
///
/// ```rust,ignore
/// match IntoFuture::into_future(e) {
///     mut __awaitee => {
///         let ghost __awaitee_init = __awaitee;
///         loop
///             invariant_except_break
///                 await_loop_invariant(__awaitee_init, __awaitee),
///         {
///             match unsafe {
///                 Future::poll(Pin::new_unchecked(&mut __awaitee), get_context(_task_context))
///             } {
///                 Poll::Ready(result) => break result,
///                 Poll::Pending => {}
///             }
///             _task_context = yield ();
///         }
///     }
/// }
/// ```
///
/// (The loop also uses `loop_isolation(false)`, so facts known before the `.await`
/// remain available after it.)
///
/// The invariant holds initially because `cur == init`, and the specification of
/// [`Future::poll`] preserves it each time `poll` returns `Pending`. When `poll` finally
/// returns `Ready(result)`, the invariant and the specification of `poll` together give
/// `result == init@` and `init.awaited()`, provided that `init.obeys_future_laws()`.
/// This is what makes the postconditions of an async function, which are guarded by
/// `awaited()`, available to the caller after the `.await`.
///
/// Verus handles this internally, so users typically should not need to use this.
#[verifier::prophetic]
pub open spec fn await_loop_invariant<F: Future>(init: F, cur: F) -> bool {
    &&& cur.obeys_future_laws() == init.obeys_future_laws()
    &&& init.obeys_future_laws() ==> {
        &&& cur@ == init@
        &&& cur.awaited() ==> init.awaited()
    }
}

// `ResumeTy` and `get_context` are unstable (`gen_future`), which is only enabled with
// `verus_keep_ghost`.
#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExResumeTy(core::future::ResumeTy);

#[cfg(verus_keep_ghost)]
pub assume_specification<'a, 'b>[ core::future::get_context ](
    cx: core::future::ResumeTy,
) -> &'a mut Context<'b>
;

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
