use super::super::prelude::*;
use super::super::raw_ptr::TypedValue;
use core::mem::MaybeUninit;

use verus as verus_skip_verusfmt;
verus_skip_verusfmt! {

// `ExMaybeUninit` and the `new`, `uninit` and `assume_init(_ref/_mut)` specs below
// are built under `verus_verify_core` too, since rustlib can't verify them yet:
// `MaybeUninit` is a union, and `mem_contents` is uninterpreted, so it isn't connected to the union's fields.
#[cfg_attr(verus_verify_core, verus::trusted)]
#[verifier::external_type_specification]
#[verifier::external_body]
#[verifier::accept_recursive_types(T)]
pub struct ExMaybeUninit<T>(MaybeUninit<T>);

pub trait MaybeUninitAdditionalSpecFns<T> {
    #[cfg_attr(verus_verify_core, verus::trusted)]
    spec fn mem_contents(self) -> TypedValue<T>;
    spec fn as_option(self) -> Option<T>;
}

impl<T> MaybeUninitAdditionalSpecFns<T> for MaybeUninit<T> {
    #[cfg_attr(verus_verify_core, verus::trusted)]
    uninterp spec fn mem_contents(self) -> TypedValue<T>;

    open spec fn as_option(self) -> Option<T> {
        match self.mem_contents() {
            TypedValue::Valid(v) => Some(*v),
            TypedValue::Empty => None,
        }
    }
}

#[cfg_attr(verus_verify_core, verus::trusted)]
pub assume_specification<T>[ MaybeUninit::<T>::new ](val: T) -> (res: MaybeUninit<T>)
    ensures
        res.mem_contents().is_valid(),
        res.mem_contents().value() == val,
    opens_invariants none
    no_unwind;

#[cfg_attr(verus_verify_core, verus::trusted)]
pub assume_specification<T>[ MaybeUninit::<T>::uninit ]() -> (res: MaybeUninit<T>)
    ensures res.mem_contents() == TypedValue::Empty,
    opens_invariants none
    no_unwind;

#[cfg_attr(verus_verify_core, verus::trusted)]
pub assume_specification<T>[ MaybeUninit::<T>::assume_init ](m: MaybeUninit<T>) -> T
    requires m.mem_contents().is_valid(),
    returns m.mem_contents().value(),
    opens_invariants none
    no_unwind;

#[cfg_attr(verus_verify_core, verus::trusted)]
pub assume_specification<T>[ MaybeUninit::<T>::assume_init_ref ](m: &MaybeUninit<T>) -> (ret: &T)
    requires m.mem_contents().is_valid(),
    ensures ret == m.mem_contents().value(),
    opens_invariants none
    no_unwind;

#[cfg_attr(verus_verify_core, verus::trusted)]
pub assume_specification<T>[ MaybeUninit::<T>::assume_init_mut ](m: &mut MaybeUninit<T>) -> (ret: &mut T)
    requires m.mem_contents().is_valid(),
    ensures *ret == old(m).mem_contents().value(),
        final(m).mem_contents().is_valid(),
        final(m).mem_contents().value() == *final(ret),
    opens_invariants none
    no_unwind;

#[cfg(not(verus_verify_core))] // not verified in rustlib yet
pub assume_specification<T>[ MaybeUninit::<T>::write ](m: &mut MaybeUninit<T>, val: T) -> (ret: &mut T)
    ensures *ret == val,
        final(m).mem_contents().is_valid(),
        final(m).mem_contents().value() == *final(ret),
    opens_invariants none
    no_unwind;

#[cfg(not(verus_verify_core))] // not verified in rustlib yet
pub assume_specification<T, const N: usize>[ MaybeUninit::<T>::array_assume_init ](
    array: [MaybeUninit<T>; N],
) -> (ret: [T; N])
    requires
        forall|i: int| #![auto] 0 <= i < N ==> array@[i].mem_contents().is_valid(),
    ensures
        forall|i: int| #![auto] 0 <= i < N ==> ret@[i] == array@[i].mem_contents().value(),
    opens_invariants none
    no_unwind;

}
