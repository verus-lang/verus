//! This module contains the exec mirror of [`crate::raw_ptr::TypedValue`],
//! the typed memory contents behind a `PointsTo` permission
//! (e.g. `raw_ptr::PointsTo::typed_value()`, `simple_pptr::PointsTo::mem_contents()`).
//!
//! Unlike `Option<T>` (whose exec mirror is itself), `TypedValue` needs a
//! distinct exec type: it is a `tracked enum`, so its constructors don't
//! exist in exec code under `cargo verus verify`.
//! Its `Valid` variant holds a `Tracked<T>`;
//! the mirror holds the `T` itself,
//! so `TypedValue::Valid(Tracked(e))` compiles to `ExecTypedValue::Valid(e)`,
//! and a `v@` on a bound `Tracked<T>` compiles to `v`.
use crate::contrib::exec_spec::*;
use crate::prelude::*;
use crate::raw_ptr::TypedValue;

verus! {

/// `TypedValue<T>` is compiled to `ExecTypedValue<T>`
// TODO: remove the `#[verifier::external_derive(PartialEq)]`
// which is currently needed because of https://github.com/verus-lang/verus/issues/3177
#[verifier::external_derive(PartialEq)]
#[derive(Eq, Hash, PartialEq, Debug)]
pub enum ExecTypedValue<T> {
    /// Mirror of [`TypedValue::Empty`]
    Empty,
    /// Mirror of [`TypedValue::Valid`]
    Valid(T),
}

#[allow(non_snake_case)]
impl<T: DeepView> ExecTypedValue<T> {
    #[inline(always)]
    pub fn exec_is_Valid(&self) -> (res: bool)
        ensures
            res == self.deep_view() is Valid,
    {
        match self {
            ExecTypedValue::Valid(_) => true,
            ExecTypedValue::Empty => false,
        }
    }

    #[inline(always)]
    pub fn exec_is_Empty(&self) -> (res: bool)
        ensures
            res == self.deep_view() is Empty,
    {
        match self {
            ExecTypedValue::Empty => true,
            ExecTypedValue::Valid(_) => false,
        }
    }

    #[inline(always)]
    pub fn exec_arrow_Valid_0(&self) -> (res: &T)
        requires
            self.deep_view() is Valid,
        ensures
            res.deep_view() == self.deep_view()->Valid_0@,
    {
        match self {
            ExecTypedValue::Valid(t) => t,
            ExecTypedValue::Empty => crate::pervasive::unreached(),
        }
    }

    #[inline(always)]
    pub fn exec_arrow_0(&self) -> (res: &T)
        requires
            self.deep_view() is Valid,
        ensures
            res.deep_view() == self.deep_view()->0@,
    {
        match self {
            ExecTypedValue::Valid(t) => t,
            ExecTypedValue::Empty => crate::pervasive::unreached(),
        }
    }
}

/// Implementations for shared traits
impl<T: DeepView> DeepView for ExecTypedValue<T> {
    type V = TypedValue<<T as DeepView>::V>;

    open spec fn deep_view(&self) -> Self::V {
        match self {
            ExecTypedValue::Empty => TypedValue::Empty,
            ExecTypedValue::Valid(t) => TypedValue::Valid(Tracked(t.deep_view())),
        }
    }
}

impl<'a, T: DeepView> ToRef<&'a ExecTypedValue<T>> for &'a ExecTypedValue<T> {
    #[inline(always)]
    fn get_ref(self) -> &'a ExecTypedValue<T> {
        self
    }
}

impl<'a, T: DeepView + DeepViewClone> ToOwned<ExecTypedValue<T>> for &'a ExecTypedValue<T> {
    #[inline(always)]
    fn get_owned(self) -> ExecTypedValue<T> {
        self.deep_clone()
    }
}

impl<T: DeepViewClone> DeepViewClone for ExecTypedValue<T> {
    #[inline(always)]
    fn deep_clone(&self) -> Self {
        match self {
            ExecTypedValue::Empty => ExecTypedValue::Empty,
            ExecTypedValue::Valid(t) => ExecTypedValue::Valid(t.deep_clone()),
        }
    }
}

#[cfg(verus_keep_ghost)]
impl<T: ObeysDeepEq> crate::std_specs::cmp::PartialEqSpecImpl for ExecTypedValue<T> {
    open spec fn obeys_eq_spec() -> bool {
        true
    }

    open spec fn eq_spec(&self, other: &Self) -> bool {
        self.deep_view() == other.deep_view()
    }
}

impl<T: ObeysDeepEq> ObeysDeepEq for ExecTypedValue<T> {
    proof fn lemma_obeys_deep_eq() {
        reveal(crate::laws_eq::obeys_deep_eq);
    }
}

/// Traits for TypedValue methods
/// Spec for executable versions of [`TypedValue::is_valid`],
/// [`TypedValue::is_empty`], and [`TypedValue::value`].
pub trait ExecSpecTypedValue<'a>: Sized + DeepView {
    type Elem: DeepView + DeepViewClone;

    spec fn is_valid_spec(&self) -> bool;

    fn exec_is_valid(self) -> bool;

    fn exec_is_empty(self) -> bool;

    fn exec_value(self) -> Self::Elem
        requires
            self.is_valid_spec(),
    ;
}

/// Impls for TypedValue methods
impl<'a, T> ExecSpecTypedValue<'a> for &'a ExecTypedValue<T> where T: DeepView + DeepViewClone {
    type Elem = T;

    open spec fn is_valid_spec(&self) -> bool {
        self.deep_view() is Valid
    }

    #[inline(always)]
    fn exec_is_valid(self) -> (res: bool)
        ensures
            res == self.deep_view().is_valid(),
    {
        match self {
            ExecTypedValue::Valid(_) => true,
            ExecTypedValue::Empty => false,
        }
    }

    #[inline(always)]
    fn exec_is_empty(self) -> (res: bool)
        ensures
            res == self.deep_view().is_empty(),
    {
        match self {
            ExecTypedValue::Empty => true,
            ExecTypedValue::Valid(_) => false,
        }
    }

    #[inline(always)]
    fn exec_value(self) -> (res: Self::Elem)
        ensures
            res.deep_view() == self.deep_view().value(),
    {
        match self {
            ExecTypedValue::Valid(t) => t.deep_clone(),
            ExecTypedValue::Empty => {
                // Unreachable under the `is_valid_spec` requires.
                crate::pervasive::unreached()
            },
        }
    }
}

} // verus!
