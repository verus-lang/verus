#![allow(unused_imports)]

use super::super::prelude::*;
use core::mem::ManuallyDrop;
use core::ops::Deref;

verus! {

#[cfg(not(verus_verify_core))]
#[verifier::external_type_specification]
#[verifier::external_body]
#[verifier::reject_recursive_types_in_ground_variants(V)]
pub struct ExManuallyDrop<V: ?Sized>(ManuallyDrop<V>);

pub trait ManuallyDropAdditionalFns<T: ?Sized> {
    #[cfg_attr(verus_verify_core, verus::trusted)]
    spec fn view_ref(&self) -> &T;
}

impl<T: ?Sized> ManuallyDropAdditionalFns<T> for ManuallyDrop<T> {
    #[cfg_attr(verus_verify_core, verus::trusted)]
    uninterp spec fn view_ref(&self) -> &T;
}

impl<T> View for ManuallyDrop<T> {
    type V = T;

    open spec fn view(&self) -> Self::V {
        *self.view_ref()
    }
}

// Built under `verus_verify_core` too, since rustlib can't verify this yet:
// vstd's view of a `ManuallyDrop` is uninterpreted, so it isn't connected to rustlib's field.
#[cfg_attr(verus_verify_core, verus::trusted)]
pub assume_specification<T>[ ManuallyDrop::<T>::new ](value: T) -> (res: ManuallyDrop<T>)
    ensures
        res@ == value,
;

#[cfg(not(verus_verify_core))]  // not verified in rustlib yet
pub assume_specification<T>[ ManuallyDrop::<T>::into_inner ](m: ManuallyDrop<T>) -> T
    returns
        m@,
;

#[cfg(not(verus_verify_core))]  // not verified in rustlib yet
pub assume_specification<T: Clone + ?Sized>[ <ManuallyDrop<T> as Clone>::clone ](
    m: &ManuallyDrop<T>,
) -> (res: ManuallyDrop<T>)
    ensures
        cloned(m@, res@),
;

#[cfg(not(verus_verify_core))]  // not verified in rustlib yet
pub assume_specification<T: ?Sized>[ <ManuallyDrop<T> as Deref>::deref ](
    m: &ManuallyDrop<T>,
) -> (res: &T)
    returns
        m.view_ref(),
;

// Built under `verus_verify_core` too, since rustlib can't prove this yet:
// vstd's view of a `ManuallyDrop` is uninterpreted, so it isn't connected to rustlib's field.
#[cfg_attr(verus_verify_core, verus::trusted)]
pub broadcast axiom fn axiom_manually_drop_has_resolved<T: ?Sized>(m: &ManuallyDrop<T>)
    ensures
        #[trigger] has_resolved_unsized::<ManuallyDrop<T>>(m) ==> has_resolved_unsized::<T>(
            m.view_ref(),
        ),
;

pub broadcast group group_manually_drop_axioms {
    axiom_manually_drop_has_resolved,
}

} // verus!
