use super::super::prelude::*;
use core::marker::PointeeSized;

use verus as verus_skip_verusfmt;
verus_skip_verusfmt! {

#[cfg(not(verus_verify_core))]
#[verifier::external_trait_specification]
pub trait ExTuple {
    type ExternalTraitSpecificationFor: core::marker::Tuple;
}

// Built under `verus_verify_core` too, since rustlib can't verify these yet:
// `FnOnce`, `FnMut` and `Fn` are `const trait`s, which `verus!` can't parse.
#[verifier::external_trait_specification]
pub trait ExFnOnce<Args: core::marker::Tuple> {
    type ExternalTraitSpecificationFor: core::ops::FnOnce<Args>;

    type Output;
}

#[verifier::external_trait_specification]
pub trait ExFnMut<Args: core::marker::Tuple>: FnOnce<Args> {
    type ExternalTraitSpecificationFor: core::ops::FnMut<Args>;
}

#[verifier::external_trait_specification]
pub trait ExFn<Args: core::marker::Tuple>: FnMut<Args> {
    type ExternalTraitSpecificationFor: core::ops::Fn<Args>;
}

#[cfg(not(verus_verify_core))]
#[verifier::external_trait_specification]
pub trait ExDeref: PointeeSized {
    type ExternalTraitSpecificationFor: core::ops::Deref;

    type Target: ?Sized;

    fn deref(&self) -> &Self::Target;
}

#[cfg(not(verus_verify_core))]
#[verifier::external_trait_specification]
pub trait ExDerefMut: core::ops::Deref + PointeeSized {
    type ExternalTraitSpecificationFor: core::ops::DerefMut;

    fn deref_mut(&mut self) -> &mut Self::Target;
}
}

#[cfg(not(verus_verify_core))]
verus_skip_verusfmt! {

#[verifier::external_trait_specification]
#[verifier::external_trait_extension(IndexSpec via IndexSpecImpl)]
pub trait ExIndex<Idx> where Idx: ?Sized {
    type ExternalTraitSpecificationFor: core::ops::Index<Idx>;

    type Output: ?Sized;

    // NOTE: this used as a precondition for both `Index` and `IndexMut`,
    // since both share the same `s[i]` syntax.
    spec fn index_req(&self, index: &Idx) -> bool;

    fn index(&self, index: Idx) -> (output: &Self::Output) where Idx: Sized
        requires
            self.index_req(&index),
    ;
}

#[verifier::external_trait_specification]
pub trait ExIndexMut<Idx>: core::ops::Index<Idx> where Idx: ?Sized {
    type ExternalTraitSpecificationFor: core::ops::IndexMut<Idx>;

    fn index_mut(&mut self, index: Idx) -> (output: &mut Self::Output) where Idx: Sized
        requires
            self.index_req(&index),
    ;
}
}

verus_skip_verusfmt! {
// `ExInteger` and `ExSpecOrd` are built under `verus_verify_core` too:
// `Integer` and `SpecOrd` are `verus_builtin` traits, not core items.
#[verifier::external_trait_specification]
pub trait ExInteger: Copy {
    type ExternalTraitSpecificationFor: Integer;
}

#[verifier::external_trait_specification]
pub trait ExSpecOrd<Rhs> {
    type ExternalTraitSpecificationFor: SpecOrd<Rhs>;
}

#[cfg(not(verus_verify_core))]
#[verifier::external_trait_specification]
pub trait ExAllocator {
    type ExternalTraitSpecificationFor: core::alloc::Allocator;
}

#[cfg(not(verus_verify_core))]
#[verifier::external_trait_specification]
pub trait ExAllocatorClone: core::alloc::Allocator + Clone {
    type ExternalTraitSpecificationFor: core::alloc::AllocatorClone;
}

// Built under `verus_verify_core` too, since rustlib can't verify this yet:
// `Freeze` is an `auto trait`, which `verus!` can't parse.
#[verifier::external_trait_specification]
pub trait ExFreeze: PointeeSized {
    type ExternalTraitSpecificationFor: core::marker::Freeze;
}

// Declaring the methods means an impl of `Hasher` cannot add a `requires` clause, which
// std's callers (such as the `Hash` impls) would not satisfy. The unstable `write_str` and
// `write_length_prefix` are not declared.
// Built under `verus_verify_core` too, since rustlib doesn't verify this yet:
// wrapping `Hasher` in `verus!` would bring in its default method bodies (e.g. `write_u8`).
#[verifier::external_trait_specification]
pub trait ExHasher {
    type ExternalTraitSpecificationFor: core::hash::Hasher;

    #[cfg_attr(verus_verify_core, verus::trusted)]
    fn finish(&self) -> u64;

    #[cfg_attr(verus_verify_core, verus::trusted)]
    fn write(&mut self, bytes: &[u8]);

    #[cfg_attr(verus_verify_core, verus::trusted)]
    fn write_u8(&mut self, i: u8);

    #[cfg_attr(verus_verify_core, verus::trusted)]
    fn write_u16(&mut self, i: u16);

    #[cfg_attr(verus_verify_core, verus::trusted)]
    fn write_u32(&mut self, i: u32);

    #[cfg_attr(verus_verify_core, verus::trusted)]
    fn write_u64(&mut self, i: u64);

    #[cfg_attr(verus_verify_core, verus::trusted)]
    fn write_u128(&mut self, i: u128);

    #[cfg_attr(verus_verify_core, verus::trusted)]
    fn write_usize(&mut self, i: usize);

    #[cfg_attr(verus_verify_core, verus::trusted)]
    fn write_i8(&mut self, i: i8);

    #[cfg_attr(verus_verify_core, verus::trusted)]
    fn write_i16(&mut self, i: i16);

    #[cfg_attr(verus_verify_core, verus::trusted)]
    fn write_i32(&mut self, i: i32);

    #[cfg_attr(verus_verify_core, verus::trusted)]
    fn write_i64(&mut self, i: i64);

    #[cfg_attr(verus_verify_core, verus::trusted)]
    fn write_i128(&mut self, i: i128);

    #[cfg_attr(verus_verify_core, verus::trusted)]
    fn write_isize(&mut self, i: isize);
}

// Declaring the methods means an impl of `Hash` cannot add a `requires` clause, which
// std's callers (such as `HashMap::insert`) would not satisfy.
// Built under `verus_verify_core` too, since rustlib doesn't verify this yet:
// wrapping `Hash` in `verus!` would bring in its default `hash_slice` body.
#[verifier::external_trait_specification]
pub trait ExHash: PointeeSized {
    type ExternalTraitSpecificationFor: core::hash::Hash;

    #[cfg_attr(verus_verify_core, verus::trusted)]
    fn hash<H: core::hash::Hasher>(&self, state: &mut H);

    #[cfg_attr(verus_verify_core, verus::trusted)]
    fn hash_slice<H: core::hash::Hasher>(data: &[Self], state: &mut H) where Self: Sized;
}

// Built under `verus_verify_core` too, since rustlib can't verify this yet:
// wrapping `Pointee` in `verus!` breaks the lifetime check,
// which states its `Metadata` bounds as where-clauses on `<Self as Pointee>::Metadata`.
#[verifier::external_trait_specification]
pub trait ExPtrPointee: PointeeSized {
    type ExternalTraitSpecificationFor: core::ptr::Pointee;

    type Metadata:
        Copy + Send + Sync + Ord + core::hash::Hash + Unpin + core::fmt::Debug + Sized + core::marker::Freeze;
}

// Built under `verus_verify_core` too, since rustlib can't verify this yet:
// `Thin` is a trait alias, which `verus!` can't declare.
#[verifier::external_trait_specification]
pub trait ExThin: core::ptr::Pointee<Metadata = ()> + PointeeSized {
    type ExternalTraitSpecificationFor: core::ptr::Thin;
}

#[cfg(not(verus_verify_core))] // not verified in rustlib yet
#[verifier::external_trait_specification]
pub trait ExBorrow<Borrowed> where Borrowed: ?Sized {
    type ExternalTraitSpecificationFor: core::borrow::Borrow<Borrowed>;
}

// Built under `verus_verify_core` too: `Structural` is a `verus_builtin` trait, not a core item.
#[verifier::external_trait_specification]
pub trait ExStructural {
    type ExternalTraitSpecificationFor: Structural;
}

// Since this trait involves the unstable library feature `const_destruct`,
// we only enable it when verifying core.
// rustlib can't declare it yet: `Destruct` is a `const trait`, which `verus!` can't parse.
#[cfg(verus_verify_core)]
#[verifier::external_trait_specification]
trait ExDestruct: PointeeSized {
    type ExternalTraitSpecificationFor: core::marker::Destruct;
}

#[cfg(not(verus_verify_core))]
#[verifier::external_trait_specification]
pub trait ExMetaSized {
    type ExternalTraitSpecificationFor: core::marker::MetaSized;
}

// Built under `verus_verify_core` too, since rustlib can't verify this yet:
// `swap`'s body calls `intrinsics::typed_swap_nonoverlapping`, which has no spec.
#[cfg_attr(verus_verify_core, verus::trusted)]
pub assume_specification<T>[ core::mem::swap::<T> ](a: &mut T, b: &mut T)
    ensures
        *final(a) == *old(b),
        *final(b) == *old(a),
    opens_invariants none
    no_unwind
;

#[cfg(not(verus_verify_core))]
#[verifier::external_type_specification]
pub struct ExOrdering(core::cmp::Ordering);

#[verifier::external_type_specification]
#[verifier::accept_recursive_types(V)]
#[verifier::ext_equal]
#[cfg(not(verus_verify_core))]
pub struct ExOption<V>(core::option::Option<V>);

#[verifier::external_type_specification]
#[verifier::accept_recursive_types(T)]
#[verifier::reject_recursive_types_in_ground_variants(E)]
#[cfg(not(verus_verify_core))]
pub struct ExResult<T, E>(core::result::Result<T, E>);

// I don't really expect this to be particularly useful;
// this is mostly here because I wanted an easy way to test
// the combination of external_type_specification & external_body
// in a cross-crate context.
#[cfg(not(verus_verify_core))] // not verified in rustlib yet
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExDuration(core::time::Duration);

#[cfg(not(verus_verify_core))]
#[verifier::external_type_specification]
#[verifier::accept_recursive_types(V)]
pub struct ExPhantomData<V: PointeeSized>(core::marker::PhantomData<V>);

#[cfg(not(verus_verify_core))]
pub assume_specification[ core::intrinsics::likely ](b: bool) -> (c: bool)
    ensures
        c == b,
;

#[cfg(not(verus_verify_core))]
pub assume_specification[ core::intrinsics::unlikely ](b: bool) -> (c: bool)
    ensures
        c == b,
;

#[cfg(not(verus_verify_core))]
pub assume_specification[ core::intrinsics::unreachable ]() -> !
    requires
        false,
;

#[cfg(not(verus_verify_core))] // not verified in rustlib yet
pub assume_specification<T, F: FnOnce() -> T>[ bool::then ](b: bool, f: F) -> (ret: Option<T>)
    requires
        b ==> f.requires(()),
    ensures
        if b {
            ret.is_some() && f.ensures((), ret.unwrap())
        } else {
            ret.is_none()
        },
;

#[cfg(not(verus_verify_core))] // not verified in rustlib yet
pub assume_specification<T> [core::hint::must_use] (value: T) -> (ret: T)
    ensures
        ret == value,
;

#[cfg(not(verus_verify_core))] // not verified in rustlib yet
pub assume_specification [core::panicking::panic](s: &'static str) -> !
    requires
        false,
;

#[cfg(not(verus_verify_core))] // not verified in rustlib yet
pub assume_specification [core::panicking::panic_fmt] (s: core::fmt::Arguments<'_>) -> !
    requires
        false,
;

// Called by `assert_eq!` and `assert_ne!`; not external_body, since the macros construct an `AssertKind`
#[cfg(not(verus_verify_core))] // not verified in rustlib yet
#[verifier::external_type_specification]
pub struct ExAssertKind(core::panicking::AssertKind);

#[cfg(not(verus_verify_core))] // not verified in rustlib yet
pub assume_specification<T, U>[ core::panicking::assert_failed::<T, U> ](
    kind: core::panicking::AssertKind,
    left: &T,
    right: &U,
    args: Option<core::fmt::Arguments<'_>>,
) -> !
    where
        T: core::fmt::Debug + ?Sized,
        U: core::fmt::Debug + ?Sized,
    requires
        false,
;

} // verus!

#[cfg(not(verus_verify_core))]
#[verifier::external_type_specification]
#[verifier::external_body]
#[verifier::accept_recursive_types(T)]
pub struct ExAssertParamIsClone<T: Clone + PointeeSized>(core::clone::AssertParamIsClone<T>);
