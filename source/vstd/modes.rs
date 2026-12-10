#[allow(unused_imports)]
use super::pervasive::*;
#[allow(unused_imports)]
use super::prelude::*;

verus! {

#[cfg_attr(verus_verify_core, verus::trusted)]
#[verifier::tracked_swap_primitive]
pub axiom fn tracked_swap<V>(tracked a: &mut V, tracked b: &mut V)
    ensures
        *final(a) == *old(b),
        *final(b) == *old(a),
;

/// Converts a `tracked` borrowed value to a borrowed `Tracked` of that value.
#[cfg_attr(verus_verify_core, verus::trusted)]
pub axiom fn tracked_ref<'a, T: ?Sized>(tracked t: &'a T) -> (tracked out: &'a Tracked<T>)
    ensures
        &**out == t,
;

/// Make any tracked object permanently shared and get a reference to it.
///
/// Tip: If you try to use this and run into problems relating to the introduction
/// of a lifetime variable, you want to try [`Shared`](crate::shared::Shared) instead.
pub proof fn tracked_static_ref<V>(tracked v: V) -> (tracked res: &'static V)
    ensures
        res == v,
{
    tracked_static_mut_ref(v)
}

/// Make any tracked object permanently mutably borrowed.
#[cfg_attr(verus_verify_core, verus::trusted)]
pub axiom fn tracked_static_mut_ref<V>(tracked v: V) -> (tracked res: &'static mut V)
    ensures
        *res == v,
;

/// Makes a spec integer tracked, since it owns no resources.
#[cfg_attr(verus_verify_core, verus::trusted)]
pub axiom fn tracked_from_spec<T: Integer>(v: T) -> (tracked out: T)
    ensures
        out == v,
;

/// Makes a spec slice of integers tracked, since it owns no resources.
// Returns `Tracked<[T]>` rather than `tracked [T]`, since `[T]` is unsized and can't be returned by value.
#[cfg_attr(verus_verify_core, verus::trusted)]
pub axiom fn tracked_from_spec_slice<T: Integer>(v: &[T]) -> (tracked out: Tracked<[T]>)
    ensures
        &*out == v,
;

/// Coerce the executable value to a tracked value. Equivalent to [`core::mem::forget`](https://doc.rust-lang.org/std/mem/fn.forget.html).
#[cfg_attr(verus_verify_core, verus::trusted)]
#[verifier::external_body]
pub fn forget<T>(t: T) -> Tracked<T>
    returns
        t,
{
    core::mem::forget(t);
    Tracked::assume_new()
}

} // verus!
