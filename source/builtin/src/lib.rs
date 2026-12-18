#![cfg_attr(not(verus_verify_core), no_std)]
#![allow(internal_features)]
#![cfg_attr(
    verus_keep_ghost,
    feature(rustc_attrs),
    feature(negative_impls),
    feature(unboxed_closures),
    feature(fn_traits),
    feature(tuple_trait)
)]
#![cfg_attr(
    // register_tool is only allowed at crate root. Disable this trait during `test_is_core`:
    all(verus_keep_ghost, not(verus_verify_core)),
    feature(register_tool),
    register_tool(verus),
    register_tool(verifier)
)]

#[cfg(verus_keep_ghost)]
use core::future::Future;
use core::marker::PhantomData;

#[cfg(verus_keep_ghost)]
#[rustc_diagnostic_item = "verus::verus_builtin::admit"]
#[verifier::proof]
pub fn admit() {
    unimplemented!();
}

// Can only appear at beginning of function body
#[cfg(verus_keep_ghost)]
#[rustc_diagnostic_item = "verus::verus_builtin::no_method_body"]
#[verifier::proof]
pub fn no_method_body() -> ! {
    unimplemented!()
}

// Can only appear at beginning of function body
#[cfg(verus_keep_ghost)]
#[rustc_diagnostic_item = "verus::verus_builtin::requires"]
#[verifier::proof]
pub fn requires<A>(_a: A) {
    unimplemented!();
}

// Can only appear at beginning of function body
#[cfg(verus_keep_ghost)]
#[rustc_diagnostic_item = "verus::verus_builtin::ensures"]
#[verifier::proof]
pub fn ensures<A>(_a: A) {
    unimplemented!();
}

// Can only appear at beginning of function body
#[cfg(verus_keep_ghost)]
#[rustc_diagnostic_item = "verus::verus_builtin::atomic_spec"]
#[verifier::proof]
pub fn atomic_spec<A>(_a: A) {
    unimplemented!();
}

// Can only appear at beginning of function body
#[cfg(verus_keep_ghost)]
#[rustc_diagnostic_item = "verus::verus_builtin::returns"]
#[verifier::proof]
pub fn returns<A>(_a: A) {
    unimplemented!();
}

// Can only appear at beginning of spec function body
#[cfg(verus_keep_ghost)]
#[rustc_diagnostic_item = "verus::verus_builtin::recommends"]
#[verifier::proof]
pub fn recommends<A>(_a: A) {
    unimplemented!();
}

// Can only appear at beginning of loop body
#[cfg(verus_keep_ghost)]
#[rustc_diagnostic_item = "verus::verus_builtin::invariant_except_break"]
#[verifier::proof]
pub fn invariant_except_break<A>(_a: A) {
    unimplemented!();
}

// Can only appear at beginning of loop body
#[cfg(verus_keep_ghost)]
#[rustc_diagnostic_item = "verus::verus_builtin::invariant"]
#[verifier::proof]
pub fn invariant<A>(_a: A) {
    unimplemented!();
}

// Can only appear at beginning of loop body
#[cfg(verus_keep_ghost)]
#[rustc_diagnostic_item = "verus::verus_builtin::atomic_call_loop"]
#[verifier::proof]
pub fn atomic_call_loop() {
    unimplemented!();
}

// Can only appear at beginning of function body
#[cfg(verus_keep_ghost)]
#[rustc_diagnostic_item = "verus::verus_builtin::decreases"]
#[verifier::proof]
pub fn decreases<A>(_a: A) {
    unimplemented!();
}

// Can only appear at beginning of function body
// decrease_when is automatically added to list of recommends
#[cfg(verus_keep_ghost)]
#[verifier::proof]
#[rustc_diagnostic_item = "verus::verus_builtin::decreases_when"]
pub fn decreases_when(_b: bool) {
    unimplemented!();
}

// Can only appear at beginning of function body
#[cfg(verus_keep_ghost)]
#[rustc_diagnostic_item = "verus::verus_builtin::decreases_by"]
#[verifier::proof]
pub fn decreases_by<F>(_f: F) {
    unimplemented!();
}

// Can only appear at beginning of function body
#[cfg(verus_keep_ghost)]
#[rustc_diagnostic_item = "verus::verus_builtin::recommends_by"]
#[verifier::proof]
pub fn recommends_by<F>(_f: F) {
    unimplemented!();
}

// Can only appear at beginning of function body
#[cfg(verus_keep_ghost)]
#[rustc_diagnostic_item = "verus::verus_builtin::extra_dependency"]
#[verifier::proof]
pub fn extra_dependency<F>(_f: F) {
    unimplemented!();
}

// Can only appear at beginning of function body
#[cfg(verus_keep_ghost)]
#[rustc_diagnostic_item = "verus::verus_builtin::opens_invariant_mask"]
#[verifier::proof]
pub fn opens_invariant_mask(_inv_mask: ()) {
    unimplemented!();
}

#[cfg(verus_keep_ghost)]
#[rustc_diagnostic_item = "verus::verus_builtin::no_unwind"]
#[verifier::proof]
pub fn no_unwind() {
    unimplemented!();
}

#[cfg(verus_keep_ghost)]
#[rustc_diagnostic_item = "verus::verus_builtin::no_unwind_when"]
#[verifier::proof]
pub fn no_unwind_when(_b: bool) {
    unimplemented!();
}

#[cfg(verus_keep_ghost)]
#[rustc_diagnostic_item = "verus::verus_builtin::reveal_hide"]
#[verifier::proof]
pub const fn reveal_hide_(_f: fn(), _n: u32) {}

#[cfg(verus_keep_ghost)]
#[rustc_diagnostic_item = "verus::verus_builtin::reveal_hide_internal_path"]
pub fn reveal_hide_internal_path_<A>(_x: A) {
    unimplemented!();
}

/// Mark an ensures clause in a trait as applying just to the default implementation,
/// not the trait declaration in general
#[cfg(verus_keep_ghost)]
#[rustc_diagnostic_item = "verus::verus_builtin::default_ensures"]
#[verifier::spec]
pub fn default_ensures(_b: bool) -> bool {
    unimplemented!();
}

#[cfg(verus_keep_ghost)]
#[rustc_diagnostic_item = "verus::verus_builtin::imply"]
#[verifier::spec]
pub fn imply(_b1: bool, _b2: bool) -> bool {
    unimplemented!();
}

#[cfg(verus_keep_ghost)]
#[rustc_diagnostic_item = "verus::verus_builtin::forall"]
#[verifier::spec]
pub fn forall<A>(_a: A) -> bool {
    unimplemented!();
}

#[cfg(verus_keep_ghost)]
#[rustc_diagnostic_item = "verus::verus_builtin::exists"]
#[verifier::spec]
pub fn exists<A>(_a: A) -> bool {
    unimplemented!();
}

// choose(|x: t| P(x))
#[cfg(verus_keep_ghost)]
#[rustc_diagnostic_item = "verus::verus_builtin::choose"]
#[verifier::spec]
pub fn choose<A, F: Fn(A) -> bool>(_f: F) -> A {
    unimplemented!()
}

// let (x1, ..., xn): (t1, ..., tn) = choose_tuple(|x1: t1, ..., xn: tn| P(x1, ..., xn));
#[cfg(verus_keep_ghost)]
#[rustc_diagnostic_item = "verus::verus_builtin::choose_tuple"]
#[verifier::spec]
pub fn choose_tuple<A, F>(_f: F) -> A {
    unimplemented!()
}

// used by with_triggers! macro
// example: forall with three triggers [f(x), g(y)], [h(x, y)], [m(y, x)]:
//   forall( |x: int, y: int| with_triggers(  ( (f(x), g(y)), (h(x, y),), (m(y, x),) )  ,  body  ) )
#[cfg(verus_keep_ghost)]
#[rustc_diagnostic_item = "verus::verus_builtin::with_triggers"]
#[verifier::spec]
pub fn with_triggers<A, B>(_triggers_tuples: A, body: B) -> B {
    body
}

#[cfg(verus_keep_ghost)]
#[rustc_diagnostic_item = "verus::verus_builtin::constrain_type"]
#[verifier::spec]
pub fn constrain_type<T>(_x: T, _y: T) -> bool {
    true
}

#[cfg(verus_keep_ghost)]
#[rustc_diagnostic_item = "verus::verus_builtin::get_future_output_type"]
#[verifier::spec]
pub fn get_future_output_type<T>(_x: impl Future<Output = T>) -> T {
    unimplemented!()
}

// Used internally by `proof_with!` on a call to a `#[verus_spec(with ...)]` function.
// In the verification run, `proof_with!{..} f(args)` becomes
// `proof_with_callee(_VERUS_VERIFIED_f(args, ghost_args), f(args))`
// (the first argument may also be wrapped by `=>` outputs and `|=` follows).
// The second argument is the call as it appears in the compiled program;
// it is never evaluated or verified, and rust_verify only uses it to check
// that it resolves to the `f` declared with #[verus_spec(with ...)]
// together with the verified callee `_VERUS_VERIFIED_f`.
// The argument types tie the two calls' return types together for type inference.
// Both traits are sealed, so user impls cannot affect this inference.
#[cfg(verus_keep_ghost)]
#[doc(hidden)]
pub trait ProofWithVerifiedResult<C>: proof_with_sealed::Sealed<C> {}

#[cfg(verus_keep_ghost)]
mod proof_with_sealed {
    pub trait Sealed<C> {}
    pub trait SealedOutput {}
}

#[cfg(verus_keep_ghost)]
impl<C> proof_with_sealed::Sealed<C> for C {}

#[cfg(verus_keep_ghost)]
impl<C> ProofWithVerifiedResult<C> for C {}

// The verified expression has an extra ghost/tracked output (`|=`, or an ignored `->` output)
#[cfg(verus_keep_ghost)]
impl<C, O: ProofWithGhostOutput> proof_with_sealed::Sealed<C> for (C, O) {}

#[cfg(verus_keep_ghost)]
impl<C, O: ProofWithGhostOutput> ProofWithVerifiedResult<C> for (C, O) {}

// Ghost/tracked outputs: Ghost, Tracked, and tuples of them
#[cfg(verus_keep_ghost)]
#[doc(hidden)]
pub trait ProofWithGhostOutput: proof_with_sealed::SealedOutput {}

#[cfg(verus_keep_ghost)]
impl<T> proof_with_sealed::SealedOutput for Ghost<T> {}

#[cfg(verus_keep_ghost)]
impl<T> ProofWithGhostOutput for Ghost<T> {}

#[cfg(verus_keep_ghost)]
impl<T> proof_with_sealed::SealedOutput for Tracked<T> {}

#[cfg(verus_keep_ghost)]
impl<T> ProofWithGhostOutput for Tracked<T> {}

// Tuples up to arity 12, like impl_structural_tuples! below
// (not `()`, which would make an exec result `(C, ())` ambiguous)
macro_rules! impl_proof_with_ghost_output_tuples {
    () => {};
    ($T:ident $($U:ident)*) => {
        #[cfg(verus_keep_ghost)]
        impl<$T: ProofWithGhostOutput, $($U: ProofWithGhostOutput),*>
            proof_with_sealed::SealedOutput for ($T, $($U,)*)
        {
        }
        #[cfg(verus_keep_ghost)]
        impl<$T: ProofWithGhostOutput, $($U: ProofWithGhostOutput),*> ProofWithGhostOutput
            for ($T, $($U,)*)
        {
        }
        impl_proof_with_ghost_output_tuples!($($U)*);
    };
}

impl_proof_with_ghost_output_tuples!(A B C D E F G H I J K L);

#[cfg(verus_keep_ghost)]
#[rustc_diagnostic_item = "verus::verus_builtin::proof_with_callee"]
pub fn proof_with_callee<V: ProofWithVerifiedResult<C>, C>(verified: V, _compiled: C) -> V {
    verified
}

// example: forall with three triggers [f(x), g(y)], [h(x, y)], [m(y, x)]:
//   forall(|x: int, y: int| with_triggers!([f(x), g(y)], [h(x, y)], [m(y, x)] => body))
#[macro_export]
macro_rules! with_triggers {
    ( $([ $($term:expr),* ]),* => $body:expr) => {
        {
            with_triggers(( $( ( $( $term, )* ), )* ), $body)
        }
    }
}

#[cfg(verus_keep_ghost)]
#[rustc_diagnostic_item = "verus::verus_builtin::equal"]
#[verifier::spec]
pub fn equal<A>(_: A, _: A) -> bool {
    unimplemented!();
}

#[cfg(verus_keep_ghost)]
#[rustc_diagnostic_item = "verus::verus_builtin::ext_equal"]
#[verifier::spec]
pub fn ext_equal<A>(_: A, _: A) -> bool {
    unimplemented!()
}

#[cfg(verus_keep_ghost)]
#[rustc_diagnostic_item = "verus::verus_builtin::ext_equal_deep"]
#[verifier::spec]
pub fn ext_equal_deep<A>(_: A, _: A) -> bool {
    unimplemented!()
}

#[cfg(verus_keep_ghost)]
#[rustc_diagnostic_item = "verus::verus_builtin::old"]
#[verifier::spec]
pub fn old<A: ?Sized>(_: &mut A) -> &mut A {
    unimplemented!();
}

/// Used internally (e.g., by state machine macros) to mark expressions that are
/// not allowed to depend on prophecies. The `reason` string literal is used in the
/// error message: "prophetic expression not allowed in {reason}".
#[cfg(verus_keep_ghost)]
#[rustc_diagnostic_item = "verus::verus_builtin::force_pure_and_nonprophetic"]
#[verifier::spec]
pub fn force_pure_and_nonprophetic<A>(_reason: &str, _a: A) -> A {
    unimplemented!();
}

#[cfg(verus_keep_ghost)]
#[rustc_diagnostic_item = "verus::verus_builtin::is_variant"]
#[verifier::spec]
pub fn is_variant<Adt>(_a: Adt, _variant: &str) -> bool {
    unimplemented!();
}

#[cfg(verus_keep_ghost)]
#[rustc_diagnostic_item = "verus::verus_builtin::get_variant_field"]
#[verifier::spec]
pub fn get_variant_field<Adt, Field>(_a: Adt, _variant: &str, _field: &str) -> Field {
    unimplemented!();
}

#[cfg(verus_keep_ghost)]
#[rustc_diagnostic_item = "verus::verus_builtin::get_union_field"]
#[verifier::spec]
pub fn get_union_field<Adt, Field>(_a: Adt, _field: &str) -> Field {
    unimplemented!();
}

#[cfg(verus_keep_ghost)]
#[rustc_diagnostic_item = "verus::verus_builtin::inv_mask_none"]
#[verifier::proof]
pub fn inv_mask_none<A>() -> A {
    unimplemented!()
}

#[cfg(verus_keep_ghost)]
#[rustc_diagnostic_item = "verus::verus_builtin::inv_mask_any"]
#[verifier::proof]
pub fn inv_mask_any<A>() -> A {
    unimplemented!()
}

#[cfg(verus_keep_ghost)]
#[rustc_diagnostic_item = "verus::verus_builtin::inv_mask_list"]
#[verifier::proof]
pub fn inv_mask_list<A, E>(_e: E) -> A {
    unimplemented!()
}

#[cfg(verus_keep_ghost)]
#[rustc_diagnostic_item = "verus::verus_builtin::inv_mask_list_compl"]
#[verifier::proof]
pub fn inv_mask_list_compl<A, E>(_e: E) -> A {
    unimplemented!()
}

#[cfg(verus_keep_ghost)]
#[rustc_diagnostic_item = "verus::verus_builtin::inv_mask_set"]
#[verifier::proof]
pub fn inv_mask_set<A, E>(_e: E) -> A {
    unimplemented!()
}

#[cfg(verus_keep_ghost)]
#[rustc_diagnostic_item = "verus::verus_builtin::assume_"]
#[verifier::proof]
pub fn assume_(_: bool) {
    unimplemented!();
}

#[cfg(verus_keep_ghost)]
#[rustc_diagnostic_item = "verus::verus_builtin::assert_"]
#[verifier::proof]
pub fn assert_(_: bool) {
    unimplemented!();
}

#[cfg(verus_keep_ghost)]
#[rustc_diagnostic_item = "verus::verus_builtin::assert_by"]
#[verifier::proof]
pub fn assert_by(_: bool, _: ()) {
    unimplemented!();
}

#[cfg(verus_keep_ghost)]
#[rustc_diagnostic_item = "verus::verus_builtin::assert_by_compute"]
#[verifier::proof]
pub fn assert_by_compute(_: bool) {
    unimplemented!();
}

#[cfg(verus_keep_ghost)]
#[rustc_diagnostic_item = "verus::verus_builtin::assert_by_compute_only"]
#[verifier::proof]
pub fn assert_by_compute_only(_: bool) {
    unimplemented!();
}

#[cfg(verus_keep_ghost)]
#[rustc_diagnostic_item = "verus::verus_builtin::assert_nonlinear_by"]
#[verifier::proof]
pub fn assert_nonlinear_by(_: ()) {
    unimplemented!();
}

#[cfg(verus_keep_ghost)]
#[rustc_diagnostic_item = "verus::verus_builtin::assert_bitvector_by"]
#[verifier::proof]
pub fn assert_bitvector_by(_: ()) {
    unimplemented!();
}

#[cfg(verus_keep_ghost)]
#[rustc_diagnostic_item = "verus::verus_builtin::assert_forall_by"]
#[verifier::proof]
pub fn assert_forall_by<A>(_a: A) {
    unimplemented!();
}

#[cfg(verus_keep_ghost)]
#[rustc_diagnostic_item = "verus::verus_builtin::assert_bit_vector"]
#[verifier::proof]
pub fn assert_bit_vector(_: bool) {
    unimplemented!();
}

#[cfg(verus_keep_ghost)]
#[rustc_diagnostic_item = "verus::verus_builtin::use_type_invariant"]
#[verifier::proof]
pub fn use_type_invariant<A>(_a: A) {
    unimplemented!();
}

//
// Ghost, Tracked
//

#[cfg_attr(verus_keep_ghost, rustc_diagnostic_item = "verus::verus_builtin::Ghost")]
#[cfg_attr(verus_keep_ghost, verifier::external_body)]
#[cfg_attr(verus_keep_ghost, verifier::reject_recursive_types_in_ground_variants(A))]
pub struct Ghost<A> {
    phantom: PhantomData<A>,
}

#[cfg_attr(verus_keep_ghost, rustc_diagnostic_item = "verus::verus_builtin::Tracked")]
#[cfg_attr(verus_keep_ghost, verifier::external_body)]
#[cfg_attr(verus_keep_ghost, verifier::reject_recursive_types_in_ground_variants(A))]
pub struct Tracked<A: ?Sized> {
    phantom: PhantomData<A>,
}

impl<A: ?Sized> core::fmt::Debug for Tracked<A> {
    fn fmt(&self, _: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        Ok(())
    }
}

/// Dereferencing a `Ghost<A>` returns a reference to a ghost-mode location.
///
/// Note: This special behavior requires support from Verus,
/// and this trait impl cannot be used generically.
#[cfg(verus_keep_ghost)]
impl<A> core::ops::Deref for Ghost<A> {
    type Target = A;
    #[rustc_diagnostic_item = "verus::verus_builtin::Ghost::deref"]
    fn deref(&self) -> &Self::Target {
        unimplemented!();
    }
}

/// Dereferencing a `Ghost<A>` returns a reference to a ghost-mode location.
///
/// Note: This special behavior requires support from Verus,
/// and this trait impl cannot be used generically.
#[cfg(verus_keep_ghost)]
impl<A> core::ops::DerefMut for Ghost<A> {
    #[rustc_diagnostic_item = "verus::verus_builtin::Ghost::deref_mut"]
    fn deref_mut(&mut self) -> &mut Self::Target {
        unimplemented!();
    }
}

/// Dereferencing a `Tracked<A>` returns a reference to a tracked-mode location.
///
/// Note: This special behavior requires support from Verus,
/// and this trait impl cannot be used generically.
#[cfg(all(verus_keep_ghost, not(verus_verify_core)))]
impl<A: ?Sized> core::ops::Deref for Tracked<A> {
    type Target = A;
    #[rustc_diagnostic_item = "verus::verus_builtin::Tracked::deref"]
    fn deref(&self) -> &Self::Target {
        unimplemented!();
    }
}

/// Dereferencing a `Tracked<A>` returns a reference to a tracked-mode location.
///
/// Note: This special behavior requires support from Verus,
/// and this trait impl cannot be used generically.
#[cfg(all(verus_keep_ghost, not(verus_verify_core)))]
impl<A: ?Sized> core::ops::DerefMut for Tracked<A> {
    #[rustc_diagnostic_item = "verus::verus_builtin::Tracked::deref_mut"]
    fn deref_mut(&mut self) -> &mut Self::Target {
        unimplemented!();
    }
}

impl<A> Ghost<A> {
    #[cfg(verus_keep_ghost)]
    #[rustc_diagnostic_item = "verus::verus_builtin::Ghost::view"]
    #[verifier::spec]
    #[allow(clippy::uninit_assumed_init)]
    pub fn view(self) -> A {
        // SAFETY: this is never called in an execution, so it's safe to do
        unsafe { core::mem::MaybeUninit::uninit().assume_init() }
    }

    #[cfg(verus_keep_ghost)]
    #[rustc_diagnostic_item = "verus::verus_builtin::Ghost::new"]
    #[verifier::spec]
    #[verifier::external_body]
    pub const fn new(_a: A) -> Ghost<A> {
        core::mem::forget(_a);
        Ghost { phantom: PhantomData }
    }

    #[doc(hidden)]
    #[cfg_attr(verus_keep_ghost, verifier::external)]
    #[inline(always)]
    pub const fn assume_new() -> Self {
        Ghost { phantom: PhantomData }
    }

    // The argument here is used as part of a trick to avoid
    // type inference errors when erasing code.

    #[doc(hidden)]
    #[cfg_attr(verus_keep_ghost, verifier::external)]
    #[inline(always)]
    pub const fn assume_new_fallback(_: fn() -> A) -> Self {
        Ghost { phantom: PhantomData }
    }

    // note that because we return #[verifier::spec], not #[verifier::exec], we do not implement the Borrow trait
    #[cfg(verus_keep_ghost)]
    #[rustc_diagnostic_item = "verus::verus_builtin::Ghost::borrow"]
    #[verifier::spec]
    #[verifier::external_body]
    pub fn borrow(&self) -> &A {
        #[allow(deref_nullptr)]
        unsafe {
            &*(0 as *const A)
        }
    }

    // note that because we return #[verifier::spec], not #[verifier::exec], we do not implement the BorrowMut trait
    #[cfg(verus_keep_ghost)]
    #[rustc_diagnostic_item = "verus::verus_builtin::Ghost::borrow_mut"]
    #[verifier::proof]
    #[verifier::external]
    pub fn borrow_mut(#[verifier::proof] &mut self) -> &mut A {
        #[allow(deref_nullptr)]
        unsafe {
            &mut *(0 as *mut A)
        }
    }
}

impl<A> Tracked<A> {
    #[cfg(verus_keep_ghost)]
    #[rustc_diagnostic_item = "verus::verus_builtin::Tracked::view"]
    #[verifier::spec]
    #[allow(clippy::uninit_assumed_init)]
    pub fn view(self) -> A {
        // SAFETY: this is never called in an execution, so it's safe to do
        unsafe { core::mem::MaybeUninit::uninit().assume_init() }
    }

    #[cfg(verus_keep_ghost)]
    #[rustc_diagnostic_item = "verus::verus_builtin::Tracked::new"]
    #[verifier::proof]
    #[verifier::external_body]
    pub const fn new(#[verifier::proof] _a: A) -> Tracked<A> {
        core::mem::forget(_a);
        Tracked { phantom: PhantomData }
    }

    #[doc(hidden)]
    #[cfg_attr(verus_keep_ghost, verifier::external)]
    #[inline(always)]
    pub const fn assume_new() -> Self {
        Tracked { phantom: PhantomData }
    }

    #[doc(hidden)]
    #[cfg_attr(verus_keep_ghost, verifier::external)]
    #[inline(always)]
    pub const fn assume_new_fallback(_: fn() -> A) -> Self {
        Tracked { phantom: PhantomData }
    }

    #[cfg(verus_keep_ghost)]
    #[rustc_diagnostic_item = "verus::verus_builtin::Tracked::get"]
    #[verifier::proof]
    #[verifier::external_body]
    #[verifier::returns(proof)]
    #[allow(clippy::uninit_assumed_init)]
    pub const fn get(#[verifier::proof] self) -> A {
        // SAFETY: this is never called in an execution, so it's safe to do
        unsafe { core::mem::MaybeUninit::uninit().assume_init() }
    }

    // note that because we return #[verifier::proof], not #[verifier::exec], we do not implement the Borrow trait
    #[cfg(verus_keep_ghost)]
    #[rustc_diagnostic_item = "verus::verus_builtin::Tracked::borrow"]
    #[verifier::proof]
    #[verifier::external_body]
    #[verifier::returns(proof)]
    pub fn borrow(#[verifier::proof] &self) -> &A {
        #[allow(deref_nullptr)]
        unsafe {
            &*(0 as *const A)
        }
    }

    // note that because we return #[verifier::proof], not #[verifier::exec], we do not implement the BorrowMut trait
    #[cfg(verus_keep_ghost)]
    #[rustc_diagnostic_item = "verus::verus_builtin::Tracked::borrow_mut"]
    #[verifier::proof]
    #[verifier::external_body]
    #[verifier::returns(proof)]
    pub fn borrow_mut(#[verifier::proof] &mut self) -> &mut A {
        #[allow(deref_nullptr)]
        unsafe {
            &mut *(0 as *mut A)
        }
    }
}

impl<A> Clone for Ghost<A> {
    #[cfg_attr(verus_keep_ghost, verifier::external_body)]
    #[inline(always)]
    fn clone(&self) -> Self {
        *self
    }
}

impl<A> Copy for Ghost<A> {}
impl<A: Copy> Clone for Tracked<A> {
    #[cfg_attr(verus_keep_ghost, verifier::external_body)]
    #[inline(always)]
    fn clone(&self) -> Self {
        *self
    }
}

impl<A: Copy> Copy for Tracked<A> {}

// `Ghost` and `Tracked` values hold no data at run time, so these impls behave as an absent
// field would in a derived impl: all values equal, nothing hashed or printed (so std's derives
// compile for a struct with a ghost or tracked field). They give verified code no
// information: Verus does not lower an executable comparison of such values to their spec
// equality or order (`rust_to_vir_base::ty_pair_has_smt_equality`, `is_smt_arith`), no
// specification states their results, and `Tracked` has no `Default` (its value would be a
// tracked resource made from nothing).
macro_rules! no_data_impls {
    ($t:ident, [$($bound:tt)*]) => {
        impl<A: $($bound)*> PartialEq for $t<A> {
            #[cfg_attr(verus_keep_ghost, verifier::external_body)]
            #[inline(always)]
            fn eq(&self, _other: &Self) -> bool {
                true
            }
        }

        impl<A: $($bound)*> Eq for $t<A> {}

        impl<A: $($bound)*> PartialOrd for $t<A> {
            #[cfg_attr(verus_keep_ghost, verifier::external_body)]
            #[inline(always)]
            fn partial_cmp(&self, other: &Self) -> Option<core::cmp::Ordering> {
                Some(self.cmp(other))
            }
        }

        impl<A: $($bound)*> Ord for $t<A> {
            #[cfg_attr(verus_keep_ghost, verifier::external_body)]
            #[inline(always)]
            fn cmp(&self, _other: &Self) -> core::cmp::Ordering {
                core::cmp::Ordering::Equal
            }
        }

        impl<A: $($bound)*> core::hash::Hash for $t<A> {
            #[cfg_attr(verus_keep_ghost, verifier::external_body)]
            #[inline(always)]
            fn hash<H: core::hash::Hasher>(&self, _state: &mut H) {}
        }
    };
}

no_data_impls!(Ghost, [Sized]);
no_data_impls!(Tracked, [?Sized]);

impl<A> core::fmt::Debug for Ghost<A> {
    fn fmt(&self, _: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        Ok(())
    }
}

impl<A> Default for Ghost<A> {
    #[cfg_attr(verus_keep_ghost, verifier::external_body)]
    #[inline(always)]
    fn default() -> Self {
        Ghost { phantom: PhantomData }
    }
}

/// `Ghost` structs are always `Send`, since they are spec mode.
unsafe impl<A> Send for Ghost<A> {}

/// `Ghost` structs are always `Sync`, since they are spec mode.
unsafe impl<A> Sync for Ghost<A> {}

#[cfg(verus_keep_ghost)]
#[rustc_diagnostic_item = "verus::verus_builtin::ghost_exec"]
#[verifier::external_body]
pub const fn ghost_exec<A>(#[verifier::spec] _a: A) -> Ghost<A> {
    core::mem::forget(_a);
    Ghost::assume_new()
}

#[cfg(verus_keep_ghost)]
#[rustc_diagnostic_item = "verus::verus_builtin::tracked_exec"]
#[verifier::external_body]
pub const fn tracked_exec<A>(#[verifier::proof] _a: A) -> Tracked<A> {
    core::mem::forget(_a);
    Tracked::assume_new()
}

#[cfg(verus_keep_ghost)]
#[rustc_diagnostic_item = "verus::verus_builtin::tracked_exec_borrow"]
#[verifier::external_body]
pub fn tracked_exec_borrow<'a, A>(#[verifier::proof] _a: &'a A) -> &'a Tracked<A> {
    // TODO: implement this (using unsafe) or mark function as ghost (if supported by Rust)
    unimplemented!();
}

//
// int and nat
//

#[cfg_attr(verus_keep_ghost, rustc_diagnostic_item = "verus::verus_builtin::int")]
#[allow(non_camel_case_types)]
#[derive(Clone, Copy)]
pub struct int;

// TODO: we should eventually be able to remove this and other int/nat ops,
// since we now have SpecAdd, etc.
impl core::ops::Add for int {
    type Output = Self;
    fn add(self, _other: Self) -> Self::Output {
        unimplemented!()
    }
}

impl core::ops::Sub for int {
    type Output = Self;
    fn sub(self, _other: Self) -> Self::Output {
        unimplemented!()
    }
}

impl core::ops::Mul for int {
    type Output = Self;
    fn mul(self, _other: Self) -> Self::Output {
        unimplemented!()
    }
}

impl core::ops::Div for int {
    type Output = Self;
    fn div(self, _other: Self) -> Self::Output {
        unimplemented!()
    }
}

impl core::ops::Rem for int {
    type Output = Self;
    fn rem(self, _other: Self) -> Self::Output {
        unimplemented!()
    }
}

impl core::ops::Neg for int {
    type Output = Self;
    fn neg(self) -> Self::Output {
        unimplemented!()
    }
}

impl PartialEq for int {
    fn eq(&self, _other: &Self) -> bool {
        unimplemented!()
    }
}

impl Eq for int {}

// int is a ghost type, so this is never run in exec
#[allow(clippy::non_canonical_partial_ord_impl)]
impl core::cmp::PartialOrd for int {
    fn partial_cmp(&self, _other: &Self) -> Option<core::cmp::Ordering> {
        unimplemented!()
    }
}

impl core::cmp::Ord for int {
    fn cmp(&self, _other: &Self) -> core::cmp::Ordering {
        unimplemented!()
    }
}

#[cfg_attr(verus_keep_ghost, rustc_diagnostic_item = "verus::verus_builtin::nat")]
#[allow(non_camel_case_types)]
#[derive(Clone, Copy)]
pub struct nat;

impl core::ops::Add for nat {
    type Output = Self;
    fn add(self, _other: Self) -> Self::Output {
        unimplemented!()
    }
}

impl core::ops::Sub for nat {
    type Output = Self;
    fn sub(self, _other: Self) -> Self::Output {
        unimplemented!()
    }
}

impl core::ops::Mul for nat {
    type Output = Self;
    fn mul(self, _other: Self) -> Self::Output {
        unimplemented!()
    }
}

impl core::ops::Div for nat {
    type Output = Self;
    fn div(self, _other: Self) -> Self::Output {
        unimplemented!()
    }
}

impl core::ops::Rem for nat {
    type Output = Self;
    fn rem(self, _other: Self) -> Self::Output {
        unimplemented!()
    }
}

impl PartialEq for nat {
    fn eq(&self, _other: &Self) -> bool {
        unimplemented!()
    }
}

impl Eq for nat {}

// nat is a ghost type, so this is never run in exec
#[allow(clippy::non_canonical_partial_ord_impl)]
impl core::cmp::PartialOrd for nat {
    fn partial_cmp(&self, _other: &Self) -> Option<core::cmp::Ordering> {
        unimplemented!()
    }
}

impl core::cmp::Ord for nat {
    fn cmp(&self, _other: &Self) -> core::cmp::Ordering {
        unimplemented!()
    }
}

#[cfg_attr(verus_keep_ghost, rustc_diagnostic_item = "verus::verus_builtin::real")]
#[allow(non_camel_case_types)]
#[derive(Clone, Copy)]
pub struct real;

impl real {
    /// Returns the largest integer less than or equal to `self` (i.e., floor function).
    /// This is equivalent to `self as int` when casting from real to int.
    #[cfg(verus_keep_ghost)]
    #[rustc_diagnostic_item = "verus::verus_builtin::real::floor"]
    #[verifier::spec]
    pub fn floor(self) -> int {
        int::CONST_DEFAULT
    }
}

//
// Structural
//

/// derive(Structural) means that exec-mode == and ghost == always yield the same result.
/// derive(Structural) is only allowed when all the fields of a type are also Structural.
/// derive(StructuralEq) means derive(Structural) and also implement PartialEqSpec,
/// setting eq_spec to == and obeys_eq_spec to true.
#[cfg_attr(verus_keep_ghost, rustc_diagnostic_item = "verus::verus_builtin::Structural")]
pub unsafe trait Structural {
    #[doc(hidden)]
    fn assert_receiver_is_structural(&self) -> () {}
}

unsafe impl<S: Structural + ?Sized> Structural for &S {
    #[doc(hidden)]
    fn assert_receiver_is_structural(&self) -> () {
        S::assert_receiver_is_structural(self)
    }
}

#[doc(hidden)]
pub struct AssertParamIsStructural<T: Structural + ?Sized> {
    _field: core::marker::PhantomData<T>,
}

macro_rules! impl_structural {
    ($($t:ty)*) => {
        $(
            unsafe impl Structural for $t { }
        )*
    }
}

impl_structural! {
    int nat
    usize u8 u16 u32 u64 u128
    isize i8 i16 i32 i64 i128
    // TODO: support f32 f64 ?
    bool char
}

unsafe impl<T: Structural> Structural for Option<T> {}

unsafe impl<T: Structural, E: Structural> Structural for core::result::Result<T, E> {}

unsafe impl<T: Structural, const N: usize> Structural for [T; N] {}

// Mirrors core's own tuple_impls! (library/core/src/tuple.rs), which provides
// PartialEq for tuples up to arity 12.
macro_rules! impl_structural_tuple {
    ($($T:ident)*) => {
        unsafe impl<$($T: Structural),*> Structural for ($($T,)*) {}
    }
}

macro_rules! impl_structural_tuples {
    () => {
        impl_structural_tuple!();
    };
    ($T:ident $($U:ident)*) => {
        impl_structural_tuple!($T $($U)*);
        impl_structural_tuples!($($U)*);
    };
}

impl_structural_tuples!(A B C D E F G H I J K L);

pub struct NoCopy {}
#[cfg(verus_keep_ghost)]
impl !Copy for NoCopy {}

#[cfg(verus_keep_ghost)]
#[derive(Clone, Copy)]
struct NoSyncSend {}
#[cfg(verus_keep_ghost)]
impl !Sync for NoSyncSend {}
#[cfg(verus_keep_ghost)]
impl !Send for NoSyncSend {}

// TODO: remove this when !Sync, !Send are supported by stable Rust
#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Copy)]
struct NoSyncSend {
    _no_send_sync: core::marker::PhantomData<*const ()>,
}

// Used by verus_state_machines_macros codegen
#[doc(hidden)]
#[allow(dead_code)]
pub struct SyncSendIfSyncSend<T> {
    no_sync_send: NoSyncSend,
    t: core::marker::PhantomData<T>,
}

unsafe impl<T: Sync + Send> Sync for SyncSendIfSyncSend<T> {}
unsafe impl<T: Sync + Send> Send for SyncSendIfSyncSend<T> {}

impl<T> Clone for SyncSendIfSyncSend<T> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<T> Copy for SyncSendIfSyncSend<T> {}

// Used by Invariant lib

#[doc(hidden)]
#[allow(dead_code)]
pub struct SendIfSend<T> {
    no_sync_send: NoSyncSend,
    t: core::marker::PhantomData<T>,
}

unsafe impl<T: Send> Send for SendIfSend<T> {}

#[doc(hidden)]
#[allow(dead_code)]
pub struct SyncSendIfSend<T> {
    no_sync_send: NoSyncSend,
    t: core::marker::PhantomData<T>,
}

unsafe impl<T: Send> Sync for SyncSendIfSend<T> {}
unsafe impl<T: Send> Send for SyncSendIfSend<T> {}

impl<T> SyncSendIfSend<T> {
    #[cfg(verus_keep_ghost)]
    pub fn assume_new() -> Self {
        SyncSendIfSend { no_sync_send: NoSyncSend {}, t: PhantomData }
    }
    #[cfg(not(verus_keep_ghost))]
    pub fn assume_new() -> Self {
        SyncSendIfSend {
            no_sync_send: NoSyncSend { _no_send_sync: Default::default() },
            t: PhantomData,
        }
    }
}

#[doc(hidden)]
#[allow(dead_code)]
pub struct AlwaysSyncSend<T> {
    t: core::marker::PhantomData<T>,
}

unsafe impl<T> Sync for AlwaysSyncSend<T> {}
unsafe impl<T> Send for AlwaysSyncSend<T> {}

impl<T> AlwaysSyncSend<T> {
    pub fn assume_new() -> Self {
        AlwaysSyncSend { t: PhantomData }
    }
}

//
// Integers
//

// Marker for integer types (i8 ... u128, isize, usize, nat, int)
// so that we get reasonable type error messages when someone uses a non-Integer type
// in an arithmetic operation.
#[cfg_attr(verus_keep_ghost, rustc_diagnostic_item = "verus::verus_builtin::Integer")]
#[cfg_attr(verus_keep_ghost, verifier::sealed)]
pub unsafe trait Integer: Copy {
    const CONST_DEFAULT: Self;
}
unsafe impl Integer for u8 {
    #[cfg_attr(verus_keep_ghost, verifier::external)]
    const CONST_DEFAULT: Self = 0;
}
unsafe impl Integer for u16 {
    #[cfg_attr(verus_keep_ghost, verifier::external)]
    const CONST_DEFAULT: Self = 0;
}
unsafe impl Integer for u32 {
    #[cfg_attr(verus_keep_ghost, verifier::external)]
    const CONST_DEFAULT: Self = 0;
}
unsafe impl Integer for u64 {
    #[cfg_attr(verus_keep_ghost, verifier::external)]
    const CONST_DEFAULT: Self = 0;
}
unsafe impl Integer for u128 {
    #[cfg_attr(verus_keep_ghost, verifier::external)]
    const CONST_DEFAULT: Self = 0;
}
unsafe impl Integer for usize {
    #[cfg_attr(verus_keep_ghost, verifier::external)]
    const CONST_DEFAULT: Self = 0;
}
unsafe impl Integer for i8 {
    #[cfg_attr(verus_keep_ghost, verifier::external)]
    const CONST_DEFAULT: Self = 0;
}
unsafe impl Integer for i16 {
    #[cfg_attr(verus_keep_ghost, verifier::external)]
    const CONST_DEFAULT: Self = 0;
}
unsafe impl Integer for i32 {
    #[cfg_attr(verus_keep_ghost, verifier::external)]
    const CONST_DEFAULT: Self = 0;
}
unsafe impl Integer for i64 {
    #[cfg_attr(verus_keep_ghost, verifier::external)]
    const CONST_DEFAULT: Self = 0;
}
unsafe impl Integer for i128 {
    #[cfg_attr(verus_keep_ghost, verifier::external)]
    const CONST_DEFAULT: Self = 0;
}
unsafe impl Integer for isize {
    #[cfg_attr(verus_keep_ghost, verifier::external)]
    const CONST_DEFAULT: Self = 0;
}
unsafe impl Integer for int {
    #[cfg_attr(verus_keep_ghost, verifier::external)]
    const CONST_DEFAULT: Self = int;
}
unsafe impl Integer for nat {
    #[cfg_attr(verus_keep_ghost, verifier::external)]
    const CONST_DEFAULT: Self = nat;
}
unsafe impl Integer for char {
    #[cfg_attr(verus_keep_ghost, verifier::external)]
    const CONST_DEFAULT: Self = ' ';
}

pub unsafe trait Boolean: Copy {
    const CONST_DEFAULT: Self;
}
unsafe impl Boolean for bool {
    #[cfg_attr(verus_keep_ghost, verifier::external)]
    const CONST_DEFAULT: Self = false;
}

pub unsafe trait Decimal: Copy {
    const CONST_DEFAULT: Self;
}
unsafe impl Decimal for real {
    #[cfg_attr(verus_keep_ghost, verifier::external)]
    const CONST_DEFAULT: Self = real;
}
unsafe impl Decimal for f32 {
    #[cfg_attr(verus_keep_ghost, verifier::external)]
    const CONST_DEFAULT: Self = 0.0;
}
unsafe impl Decimal for f64 {
    #[cfg_attr(verus_keep_ghost, verifier::external)]
    const CONST_DEFAULT: Self = 0.0;
}

#[cfg_attr(verus_keep_ghost, rustc_diagnostic_item = "verus::verus_builtin::Chainable")]
#[cfg_attr(verus_keep_ghost, verifier::sealed)]
pub unsafe trait Chainable: Copy {}
unsafe impl<T: Integer> Chainable for T {}
unsafe impl Chainable for real {}
unsafe impl Chainable for f32 {}
unsafe impl Chainable for f64 {}

// spec literals of the form "33", which could have any Integer type
#[cfg(verus_keep_ghost)]
#[rustc_diagnostic_item = "verus::verus_builtin::spec_literal_integer"]
#[allow(non_camel_case_types)]
#[verifier::spec]
pub const fn spec_literal_integer<
    hint_please_add_suffix_on_literal_like_100u32_or_100int_or_100nat: Integer,
>(
    _s: &str,
) -> hint_please_add_suffix_on_literal_like_100u32_or_100int_or_100nat {
    hint_please_add_suffix_on_literal_like_100u32_or_100int_or_100nat::CONST_DEFAULT
}

// spec literals of the form "33int",
// or spec literals in positions syntactically expected to be int (e.g. in "x + 33")
#[cfg(verus_keep_ghost)]
#[rustc_diagnostic_item = "verus::verus_builtin::spec_literal_int"]
#[verifier::spec]
pub const fn spec_literal_int(_s: &str) -> int {
    int
}

// spec literals of the form "33nat"
#[cfg(verus_keep_ghost)]
#[rustc_diagnostic_item = "verus::verus_builtin::spec_literal_nat"]
#[verifier::spec]
pub const fn spec_literal_nat(_s: &str) -> nat {
    nat
}

#[cfg(verus_keep_ghost)]
#[rustc_diagnostic_item = "verus::verus_builtin::spec_literal_decimal"]
#[allow(non_camel_case_types)]
#[verifier::spec]
pub const fn spec_literal_decimal<
    hint_please_add_suffix_on_literal_like_100f32_or_100real: Decimal,
>(
    _s: &str,
) -> hint_please_add_suffix_on_literal_like_100f32_or_100real {
    hint_please_add_suffix_on_literal_like_100f32_or_100real::CONST_DEFAULT
}

// Fixed-width add
#[cfg(verus_keep_ghost)]
#[rustc_diagnostic_item = "verus::verus_builtin::add"]
#[verifier::spec]
pub const fn add<IntegerType: Integer>(_left: IntegerType, _right: IntegerType) -> IntegerType {
    IntegerType::CONST_DEFAULT
}

// Fixed-width sub
#[cfg(verus_keep_ghost)]
#[rustc_diagnostic_item = "verus::verus_builtin::sub"]
#[verifier::spec]
pub const fn sub<IntegerType: Integer>(_left: IntegerType, _right: IntegerType) -> IntegerType {
    IntegerType::CONST_DEFAULT
}

// Fixed-width mul
#[cfg(verus_keep_ghost)]
#[rustc_diagnostic_item = "verus::verus_builtin::mul"]
#[verifier::spec]
pub const fn mul<IntegerType: Integer>(_left: IntegerType, _right: IntegerType) -> IntegerType {
    IntegerType::CONST_DEFAULT
}

// represent "expr as typ", including converting to and from int and nat
#[cfg(verus_keep_ghost)]
#[rustc_diagnostic_item = "verus::verus_builtin::spec_cast_integer"]
#[verifier::spec]
pub const fn spec_cast_integer<From: Copy, To: Integer>(_from: From) -> To {
    To::CONST_DEFAULT
}

// represent "expr as real"
#[cfg(verus_keep_ghost)]
#[rustc_diagnostic_item = "verus::verus_builtin::spec_cast_real"]
#[verifier::spec]
pub const fn spec_cast_real<From: Copy>(_from: From) -> real {
    real::CONST_DEFAULT
}

// represent "expr as f16", "expr as f32", "expr as f64", "expr as f128"
#[cfg(verus_keep_ghost)]
#[rustc_diagnostic_item = "verus::verus_builtin::spec_cast_float"]
#[verifier::spec]
pub const fn spec_cast_float<From: Copy + IeeeFloatCast<To>, To: Decimal>(_from: From) -> To {
    To::CONST_DEFAULT
}

#[cfg_attr(verus_keep_ghost, verifier::sealed)]
#[cfg_attr(verus_keep_ghost, verifier::internal_trait)]
pub trait SpecEq<Rhs: ?Sized> {}

#[cfg(verus_keep_ghost)]
impl<A: ?Sized> SpecEq<A> for A {}

#[cfg(verus_keep_ghost)]
impl<A: ?Sized> SpecEq<&A> for A {}

#[cfg(verus_keep_ghost)]
impl<A: ?Sized> SpecEq<A> for &A {}

// TODO: when new-mut-ref entirely replaces old &mut, this can be removed
#[cfg(verus_keep_ghost)]
impl<A: ?Sized> SpecEq<&mut A> for A {}

// TODO: when new-mut-ref entirely replaces old &mut, this can be removed
#[cfg(verus_keep_ghost)]
impl<A: ?Sized> SpecEq<A> for &mut A {}

#[cfg(verus_keep_ghost)]
impl<A> SpecEq<Ghost<A>> for A {}

#[cfg(verus_keep_ghost)]
impl<A> SpecEq<A> for Ghost<A> {}

#[cfg(verus_keep_ghost)]
impl<A> SpecEq<Tracked<A>> for A {}

#[cfg(verus_keep_ghost)]
impl<A> SpecEq<A> for Tracked<A> {}

#[cfg(verus_keep_ghost)]
impl<A: ?Sized> SpecEq<*const A> for *mut A {}

#[cfg(verus_keep_ghost)]
impl<A: ?Sized> SpecEq<*mut A> for *const A {}

macro_rules! impl_spec_eq {
    ($lhs:ty, [$($rhs:ty)*]) => {
        $(
            #[cfg(verus_keep_ghost)]
            impl SpecEq<$rhs> for $lhs {}

            #[cfg(verus_keep_ghost)]
            impl SpecEq<&$rhs> for $lhs {}

            #[cfg(verus_keep_ghost)]
            impl SpecEq<$rhs> for &$lhs {}

            #[cfg(verus_keep_ghost)]
            impl SpecEq<Ghost<$rhs>> for $lhs {}

            #[cfg(verus_keep_ghost)]
            impl SpecEq<$rhs> for Ghost<$lhs> {}
        )*
    }
}

impl_spec_eq!(int, [nat usize isize u8 i8 u16 i16 u32 i32 u64 i64 u128 i128 char]);
impl_spec_eq!(nat, [int usize isize u8 i8 u16 i16 u32 i32 u64 i64 u128 i128 char]);
impl_spec_eq!(usize, [int nat isize u8 i8 u16 i16 u32 i32 u64 i64 u128 i128 char]);
impl_spec_eq!(isize, [int nat usize u8 i8 u16 i16 u32 i32 u64 i64 u128 i128 char]);
impl_spec_eq!(u8, [int nat usize isize i8 u16 i16 u32 i32 u64 i64 u128 i128 char]);
impl_spec_eq!(i8, [int nat usize isize u8 u16 i16 u32 i32 u64 i64 u128 i128 char]);
impl_spec_eq!(u16, [int nat usize isize u8 i8 i16 u32 i32 u64 i64 u128 i128 char]);
impl_spec_eq!(i16, [int nat usize isize u8 i8 u16 u32 i32 u64 i64 u128 i128 char]);
impl_spec_eq!(u32, [int nat usize isize u8 i8 u16 i16 i32 u64 i64 u128 i128 char]);
impl_spec_eq!(i32, [int nat usize isize u8 i8 u16 i16 u32 u64 i64 u128 i128 char]);
impl_spec_eq!(u64, [int nat usize isize u8 i8 u16 i16 u32 i32 i64 u128 i128 char]);
impl_spec_eq!(i64, [int nat usize isize u8 i8 u16 i16 u32 i32 u64 u128 i128 char]);
impl_spec_eq!(u128, [int nat usize isize u8 i8 u16 i16 u32 i32 u64 i64 i128 char]);
impl_spec_eq!(i128, [int nat usize isize u8 i8 u16 i16 u32 i32 u64 i64 u128 char]);
impl_spec_eq!(char, [int nat usize isize u8 i8 u16 i16 u32 i32 u64 i64 u128 i128]);

#[cfg(verus_keep_ghost)]
#[rustc_diagnostic_item = "verus::verus_builtin::spec_eq"]
#[verifier::spec]
pub fn spec_eq<Lhs: SpecEq<Rhs>, Rhs>(_lhs: Lhs, _rhs: Rhs) -> bool {
    unimplemented!()
}

pub trait SpecOrd<Rhs = Self> {
    #[cfg(verus_keep_ghost)]
    #[rustc_diagnostic_item = "verus::verus_builtin::SpecOrd::spec_lt"]
    #[verifier::spec]
    fn spec_lt(self, rhs: Rhs) -> bool;

    #[cfg(verus_keep_ghost)]
    #[rustc_diagnostic_item = "verus::verus_builtin::SpecOrd::spec_le"]
    #[verifier::spec]
    fn spec_le(self, rhs: Rhs) -> bool;

    #[cfg(verus_keep_ghost)]
    #[rustc_diagnostic_item = "verus::verus_builtin::SpecOrd::spec_gt"]
    #[verifier::spec]
    fn spec_gt(self, rhs: Rhs) -> bool;

    #[cfg(verus_keep_ghost)]
    #[rustc_diagnostic_item = "verus::verus_builtin::SpecOrd::spec_ge"]
    #[verifier::spec]
    fn spec_ge(self, rhs: Rhs) -> bool;
}

pub trait SpecNeg {
    type Output;

    #[cfg(verus_keep_ghost)]
    #[rustc_diagnostic_item = "verus::verus_builtin::SpecNeg::spec_neg"]
    #[verifier::spec]
    fn spec_neg(self) -> Self::Output;
}

pub trait SpecAdd<Rhs = Self> {
    type Output;

    #[cfg(verus_keep_ghost)]
    #[rustc_diagnostic_item = "verus::verus_builtin::SpecAdd::spec_add"]
    #[verifier::spec]
    fn spec_add(self, rhs: Rhs) -> Self::Output;
}

pub trait SpecSub<Rhs = Self> {
    type Output;

    #[cfg(verus_keep_ghost)]
    #[rustc_diagnostic_item = "verus::verus_builtin::SpecSub::spec_sub"]
    #[verifier::spec]
    fn spec_sub(self, rhs: Rhs) -> Self::Output;
}

pub trait SpecMul<Rhs = Self> {
    type Output;

    #[cfg(verus_keep_ghost)]
    #[rustc_diagnostic_item = "verus::verus_builtin::SpecMul::spec_mul"]
    #[verifier::spec]
    fn spec_mul(self, rhs: Rhs) -> Self::Output;
}

pub trait SpecEuclideanOrRealDiv<Rhs = Self> {
    type Output;

    #[cfg(verus_keep_ghost)]
    #[rustc_diagnostic_item = "verus::verus_builtin::SpecEuclideanOrRealDiv::spec_euclidean_or_real_div"]
    #[verifier::spec]
    fn spec_euclidean_or_real_div(self, rhs: Rhs) -> Self::Output;
}

pub trait SpecEuclideanMod<Rhs = Self> {
    type Output;

    #[cfg(verus_keep_ghost)]
    #[rustc_diagnostic_item = "verus::verus_builtin::SpecEuclideanMod::spec_euclidean_mod"]
    #[verifier::spec]
    fn spec_euclidean_mod(self, rhs: Rhs) -> Self::Output;
}

pub trait SpecBitAnd<Rhs = Self> {
    type Output;

    #[cfg(verus_keep_ghost)]
    #[rustc_diagnostic_item = "verus::verus_builtin::SpecBitAnd::spec_bitand"]
    #[verifier::spec]
    fn spec_bitand(self, rhs: Rhs) -> Self::Output;
}

pub trait SpecBitOr<Rhs = Self> {
    type Output;

    #[cfg(verus_keep_ghost)]
    #[rustc_diagnostic_item = "verus::verus_builtin::SpecBitOr::spec_bitor"]
    #[verifier::spec]
    fn spec_bitor(self, rhs: Rhs) -> Self::Output;
}

pub trait SpecBitXor<Rhs = Self> {
    type Output;

    #[cfg(verus_keep_ghost)]
    #[rustc_diagnostic_item = "verus::verus_builtin::SpecBitXor::spec_bitxor"]
    #[verifier::spec]
    fn spec_bitxor(self, rhs: Rhs) -> Self::Output;
}

pub trait SpecShl<Rhs = Self> {
    type Output;

    #[cfg(verus_keep_ghost)]
    #[rustc_diagnostic_item = "verus::verus_builtin::SpecShl::spec_shl"]
    #[verifier::spec]
    fn spec_shl(self, rhs: Rhs) -> Self::Output;
}

pub trait SpecShr<Rhs = Self> {
    type Output;

    #[cfg(verus_keep_ghost)]
    #[rustc_diagnostic_item = "verus::verus_builtin::SpecShr::spec_shr"]
    #[verifier::spec]
    fn spec_shr(self, rhs: Rhs) -> Self::Output;
}

// Chained inequalities x <= y < z
// Supports both integer types and real
pub struct SpecChain {
    data: PhantomData<int>,
}

#[cfg(verus_keep_ghost)]
#[rustc_diagnostic_item = "verus::verus_builtin::spec_chained_value"]
#[verifier::spec]
pub fn spec_chained_value<T: Chainable>(_a: T) -> SpecChain {
    unimplemented!()
}

#[cfg(verus_keep_ghost)]
#[rustc_diagnostic_item = "verus::verus_builtin::spec_chained_le"]
#[verifier::spec]
pub fn spec_chained_le<T: Chainable>(_left: SpecChain, _right: T) -> SpecChain {
    unimplemented!()
}

#[cfg(verus_keep_ghost)]
#[rustc_diagnostic_item = "verus::verus_builtin::spec_chained_lt"]
#[verifier::spec]
pub fn spec_chained_lt<T: Chainable>(_left: SpecChain, _right: T) -> SpecChain {
    unimplemented!()
}

#[cfg(verus_keep_ghost)]
#[rustc_diagnostic_item = "verus::verus_builtin::spec_chained_ge"]
#[verifier::spec]
pub fn spec_chained_ge<T: Chainable>(_left: SpecChain, _right: T) -> SpecChain {
    unimplemented!()
}

#[cfg(verus_keep_ghost)]
#[rustc_diagnostic_item = "verus::verus_builtin::spec_chained_gt"]
#[verifier::spec]
pub fn spec_chained_gt<T: Chainable>(_left: SpecChain, _right: T) -> SpecChain {
    unimplemented!()
}

#[cfg(verus_keep_ghost)]
#[rustc_diagnostic_item = "verus::verus_builtin::spec_chained_cmp"]
#[verifier::spec]
pub fn spec_chained_cmp(_chain: SpecChain) -> bool {
    unimplemented!()
}

#[cfg(verus_keep_ghost)]
#[rustc_diagnostic_item = "verus::verus_builtin::spec_chained_eq"]
#[verifier::spec]
pub fn spec_chained_eq<T: Chainable>(_left: SpecChain, _right: T) -> SpecChain {
    unimplemented!()
}

macro_rules! impl_ord {
    ([$($t:ty)*]) => {
        $(
            impl<Rhs: Integer> SpecOrd<Rhs> for $t {
                #[cfg(verus_keep_ghost)]
                #[verifier::spec]
                fn spec_lt(self, _rhs: Rhs) -> bool {
                    unimplemented!()
                }

                #[cfg(verus_keep_ghost)]
                #[verifier::spec]
                fn spec_le(self, _rhs: Rhs) -> bool {
                    unimplemented!()
                }

                #[cfg(verus_keep_ghost)]
                #[verifier::spec]
                fn spec_gt(self, _rhs: Rhs) -> bool {
                    unimplemented!()
                }

                #[cfg(verus_keep_ghost)]
                #[verifier::spec]
                fn spec_ge(self, _rhs: Rhs) -> bool {
                    unimplemented!()
                }
            }
        )*
    }
}

macro_rules! impl_ord_self_rhs {
    ([$($t:ty)*]) => {
        $(
            impl SpecOrd for $t {
                #[cfg(verus_keep_ghost)]
                #[verifier::spec]
                fn spec_lt(self, _rhs: Self) -> bool {
                    unimplemented!()
                }

                #[cfg(verus_keep_ghost)]
                #[verifier::spec]
                fn spec_le(self, _rhs: Self) -> bool {
                    unimplemented!()
                }

                #[cfg(verus_keep_ghost)]
                #[verifier::spec]
                fn spec_gt(self, _rhs: Self) -> bool {
                    unimplemented!()
                }

                #[cfg(verus_keep_ghost)]
                #[verifier::spec]
                fn spec_ge(self, _rhs: Self) -> bool {
                    unimplemented!()
                }
            }
        )*
    }
}

macro_rules! impl_unary_op {
    ($trt:ident, $fun:ident, $ret:ty, [$($t:ty)*]) => {
        $(
            impl $trt for $t {
                type Output = $ret;

                #[cfg(verus_keep_ghost)]
                #[verifier::spec]
                fn $fun(self) -> Self::Output {
                    unimplemented!()
                }
            }
        )*
    }
}

macro_rules! impl_binary_op {
    ($trt:ident, $fun:ident, $ret:ty, [$($t:ty)*]) => {
        $(
            impl<Rhs: Integer> $trt<Rhs> for $t {
                type Output = $ret;

                #[cfg(verus_keep_ghost)]
                #[verifier::spec]
                fn $fun(self, _rhs: Rhs) -> Self::Output {
                    unimplemented!()
                }
            }
        )*
    }
}

macro_rules! impl_binary_op_nat {
    ($trt:ident, $fun:ident, $ret:ty, [$($t:ty)*]) => {
        $(
            impl $trt<$t> for nat {
                type Output = $ret;

                #[cfg(verus_keep_ghost)]
                #[verifier::spec]
                fn $fun(self, _rhs: $t) -> Self::Output {
                    unimplemented!()
                }
            }
        )*
    }
}

macro_rules! impl_binary_op_rhs {
    ($trt:ident, $fun:ident, $rhs: ty, $ret:ty, [$($t:ty)*]) => {
        $(
            impl $trt<$rhs> for $t {
                type Output = $ret;

                #[cfg(verus_keep_ghost)]
                #[verifier::spec]
                fn $fun(self, _rhs: $rhs) -> Self::Output {
                    unimplemented!()
                }
            }
        )*
    }
}

impl_ord!([
    int nat
    usize u8 u16 u32 u64 u128
    isize i8 i16 i32 i64 i128
    char
]);

impl_ord_self_rhs!([real]);
impl_ord_self_rhs!([f32]);
impl_ord_self_rhs!([f64]);

impl_unary_op!(SpecNeg, spec_neg, int, [
    int nat
    usize u8 u16 u32 u64 u128
    isize i8 i16 i32 i64 i128
]);

impl_unary_op!(SpecNeg, spec_neg, real, [real]);
impl_unary_op!(SpecNeg, spec_neg, f32, [f32]);
impl_unary_op!(SpecNeg, spec_neg, f64, [f64]);

impl_binary_op!(SpecAdd, spec_add, int, [
    int
    usize u8 u16 u32 u64 u128
    isize i8 i16 i32 i64 i128
]);

impl_binary_op_nat!(SpecAdd, spec_add, nat, [nat]);

impl_binary_op_nat!(SpecAdd, spec_add, int, [
    int
    usize u8 u16 u32 u64 u128
    isize i8 i16 i32 i64 i128
]);

impl_binary_op!(SpecSub, spec_sub, int, [
    int nat
    usize u8 u16 u32 u64 u128
    isize i8 i16 i32 i64 i128
]);

impl_binary_op!(SpecMul, spec_mul, int, [
    int
    usize u8 u16 u32 u64 u128
    isize i8 i16 i32 i64 i128
]);

impl_binary_op_nat!(SpecMul, spec_mul, nat, [nat]);

impl_binary_op_nat!(SpecMul, spec_mul, int, [
    int
    usize u8 u16 u32 u64 u128
    isize i8 i16 i32 i64 i128
]);

impl_binary_op_rhs!(SpecEuclideanOrRealDiv, spec_euclidean_or_real_div, Self, Self, [
    int nat
    usize u8 u16 u32 u64 u128
]);

impl_binary_op_rhs!(SpecEuclideanOrRealDiv, spec_euclidean_or_real_div, Self, int, [
    isize i8 i16 i32 i64 i128
]);

impl_binary_op_rhs!(SpecEuclideanMod, spec_euclidean_mod, Self, Self, [
    int nat
    usize u8 u16 u32 u64 u128
    isize i8 i16 i32 i64 i128
]);

impl_binary_op_rhs!(SpecAdd, spec_add, Self, Self, [real]);
impl_binary_op_rhs!(SpecSub, spec_sub, Self, Self, [real]);
impl_binary_op_rhs!(SpecMul, spec_mul, Self, Self, [real]);
impl_binary_op_rhs!(SpecEuclideanOrRealDiv, spec_euclidean_or_real_div, Self, Self, [real]);

impl_binary_op_rhs!(SpecAdd, spec_add, Self, Self, [f32]);
impl_binary_op_rhs!(SpecSub, spec_sub, Self, Self, [f32]);
impl_binary_op_rhs!(SpecMul, spec_mul, Self, Self, [f32]);
impl_binary_op_rhs!(SpecEuclideanOrRealDiv, spec_euclidean_or_real_div, Self, Self, [f32]);

impl_binary_op_rhs!(SpecAdd, spec_add, Self, Self, [f64]);
impl_binary_op_rhs!(SpecSub, spec_sub, Self, Self, [f64]);
impl_binary_op_rhs!(SpecMul, spec_mul, Self, Self, [f64]);
impl_binary_op_rhs!(SpecEuclideanOrRealDiv, spec_euclidean_or_real_div, Self, Self, [f64]);

impl_binary_op_rhs!(SpecBitAnd, spec_bitand, Self, Self, [
    usize u8 u16 u32 u64 u128
    isize i8 i16 i32 i64 i128
]);

impl_binary_op_rhs!(SpecBitOr, spec_bitor, Self, Self, [
    usize u8 u16 u32 u64 u128
    isize i8 i16 i32 i64 i128
]);

impl_binary_op_rhs!(SpecBitXor, spec_bitxor, Self, Self, [
    bool
    usize u8 u16 u32 u64 u128
    isize i8 i16 i32 i64 i128
]);

impl_binary_op!(SpecShl, spec_shl, Self, [
    usize u8 u16 u32 u64 u128
    isize i8 i16 i32 i64 i128
]);

impl_binary_op!(SpecShr, spec_shr, Self, [
    usize u8 u16 u32 u64 u128
    isize i8 i16 i32 i64 i128
]);

//
// IEEE floats ( https://smt-lib.org/theories-FloatingPoint.shtml )
// Note that for float types, spec-level +, -, *, /, <=, >=, <, > are synonyms for ieee_add, etc.
//

// rounding modes: RNE unless otherwise specified
#[cfg_attr(verus_keep_ghost, verifier::sealed)]
pub trait IeeeFloat {
    #[cfg(verus_keep_ghost)]
    #[rustc_diagnostic_item = "verus::verus_builtin::IeeeFloat::ieee_add"]
    #[verifier::spec]
    fn ieee_add(self, rhs: Self) -> Self;

    #[cfg(verus_keep_ghost)]
    #[rustc_diagnostic_item = "verus::verus_builtin::IeeeFloat::ieee_sub"]
    #[verifier::spec]
    fn ieee_sub(self, rhs: Self) -> Self;

    #[cfg(verus_keep_ghost)]
    #[rustc_diagnostic_item = "verus::verus_builtin::IeeeFloat::ieee_mul"]
    #[verifier::spec]
    fn ieee_mul(self, rhs: Self) -> Self;

    #[cfg(verus_keep_ghost)]
    #[rustc_diagnostic_item = "verus::verus_builtin::IeeeFloat::ieee_div"]
    #[verifier::spec]
    fn ieee_div(self, rhs: Self) -> Self;

    #[cfg(verus_keep_ghost)]
    #[rustc_diagnostic_item = "verus::verus_builtin::IeeeFloat::ieee_eq"]
    #[verifier::spec]
    fn ieee_eq(self, rhs: Self) -> bool;

    #[cfg(verus_keep_ghost)]
    #[rustc_diagnostic_item = "verus::verus_builtin::IeeeFloat::ieee_le"]
    #[verifier::spec]
    fn ieee_le(self, rhs: Self) -> bool;

    #[cfg(verus_keep_ghost)]
    #[rustc_diagnostic_item = "verus::verus_builtin::IeeeFloat::ieee_ge"]
    #[verifier::spec]
    fn ieee_ge(self, rhs: Self) -> bool;

    #[cfg(verus_keep_ghost)]
    #[rustc_diagnostic_item = "verus::verus_builtin::IeeeFloat::ieee_lt"]
    #[verifier::spec]
    fn ieee_lt(self, rhs: Self) -> bool;

    #[cfg(verus_keep_ghost)]
    #[rustc_diagnostic_item = "verus::verus_builtin::IeeeFloat::ieee_gt"]
    #[verifier::spec]
    fn ieee_gt(self, rhs: Self) -> bool;

    #[cfg(verus_keep_ghost)]
    #[rustc_diagnostic_item = "verus::verus_builtin::IeeeFloat::ieee_neg"]
    #[verifier::spec]
    fn ieee_neg(self) -> Self;

    #[cfg(verus_keep_ghost)]
    #[rustc_diagnostic_item = "verus::verus_builtin::IeeeFloat::ieee_floor"]
    #[verifier::spec]
    fn ieee_floor(self) -> Self;

    #[cfg(verus_keep_ghost)]
    #[rustc_diagnostic_item = "verus::verus_builtin::IeeeFloat::ieee_ceil"]
    #[verifier::spec]
    fn ieee_ceil(self) -> Self;

    #[cfg(verus_keep_ghost)]
    #[rustc_diagnostic_item = "verus::verus_builtin::IeeeFloat::ieee_round"]
    #[verifier::spec]
    fn ieee_round(self) -> Self;

    #[cfg(verus_keep_ghost)]
    #[rustc_diagnostic_item = "verus::verus_builtin::IeeeFloat::ieee_round_ties_even"]
    #[verifier::spec]
    fn ieee_round_ties_even(self) -> Self;

    #[cfg(verus_keep_ghost)]
    #[rustc_diagnostic_item = "verus::verus_builtin::IeeeFloat::ieee_trunc"]
    #[verifier::spec]
    fn ieee_trunc(self) -> Self;

    #[cfg(verus_keep_ghost)]
    #[rustc_diagnostic_item = "verus::verus_builtin::IeeeFloat::ieee_is_normal"]
    #[verifier::spec]
    fn ieee_is_normal(self) -> bool;

    #[cfg(verus_keep_ghost)]
    #[rustc_diagnostic_item = "verus::verus_builtin::IeeeFloat::ieee_is_subnormal"]
    #[verifier::spec]
    fn ieee_is_subnormal(self) -> bool;

    #[cfg(verus_keep_ghost)]
    #[rustc_diagnostic_item = "verus::verus_builtin::IeeeFloat::ieee_is_zero"]
    #[verifier::spec]
    fn ieee_is_zero(self) -> bool;

    #[cfg(verus_keep_ghost)]
    #[rustc_diagnostic_item = "verus::verus_builtin::IeeeFloat::ieee_is_infinite"]
    #[verifier::spec]
    fn ieee_is_infinite(self) -> bool;

    #[cfg(verus_keep_ghost)]
    #[rustc_diagnostic_item = "verus::verus_builtin::IeeeFloat::ieee_is_nan"]
    #[verifier::spec]
    fn ieee_is_nan(self) -> bool;

    #[cfg(verus_keep_ghost)]
    #[rustc_diagnostic_item = "verus::verus_builtin::IeeeFloat::ieee_is_negative"]
    #[verifier::spec]
    fn ieee_is_negative(self) -> bool;

    #[cfg(verus_keep_ghost)]
    #[rustc_diagnostic_item = "verus::verus_builtin::IeeeFloat::ieee_is_positive"]
    #[verifier::spec]
    fn ieee_is_positive(self) -> bool;
}

#[cfg_attr(verus_keep_ghost, verifier::sealed)]
pub trait IeeeFloatCast<To> {
    // rounding modes:
    // - to integer: RTZ
    // - to float: RNE
    // - to real: no rounding
    #[cfg(verus_keep_ghost)]
    #[rustc_diagnostic_item = "verus::verus_builtin::IeeeFloatCast::ieee_cast"]
    #[verifier::spec]
    fn ieee_cast(self) -> To;
}

macro_rules! impl_ieee_float {
    ([$($t:ty)*]) => {
        $(
            impl IeeeFloat for $t {
                #[cfg(verus_keep_ghost)]
                #[verifier::spec]
                fn ieee_add(self, _rhs : Self) -> Self {
                    unimplemented!()
                }

                #[cfg(verus_keep_ghost)]
                #[verifier::spec]
                fn ieee_sub(self, _rhs : Self) -> Self {
                    unimplemented!()
                }

                #[cfg(verus_keep_ghost)]
                #[verifier::spec]
                fn ieee_mul(self, _rhs : Self) -> Self {
                    unimplemented!()
                }

                #[cfg(verus_keep_ghost)]
                #[verifier::spec]
                fn ieee_div(self, _rhs : Self) -> Self {
                    unimplemented!()
                }

                #[cfg(verus_keep_ghost)]
                #[verifier::spec]
                fn ieee_eq(self, _rhs : Self) -> bool {
                    unimplemented!()
                }

                #[cfg(verus_keep_ghost)]
                #[verifier::spec]
                fn ieee_le(self, _rhs : Self) -> bool {
                    unimplemented!()
                }

                #[cfg(verus_keep_ghost)]
                #[verifier::spec]
                fn ieee_ge(self, _rhs : Self) -> bool {
                    unimplemented!()
                }

                #[cfg(verus_keep_ghost)]
                #[verifier::spec]
                fn ieee_lt(self, _rhs : Self) -> bool {
                    unimplemented!()
                }

                #[cfg(verus_keep_ghost)]
                #[verifier::spec]
                fn ieee_gt(self, _rhs : Self) -> bool {
                    unimplemented!()
                }

                #[cfg(verus_keep_ghost)]
                #[verifier::spec]
                fn ieee_neg(self) -> Self {
                    unimplemented!()
                }

                #[cfg(verus_keep_ghost)]
                #[verifier::spec]
                fn ieee_floor(self) -> Self {
                    unimplemented!()
                }

                #[cfg(verus_keep_ghost)]
                #[verifier::spec]
                fn ieee_ceil(self) -> Self {
                    unimplemented!()
                }

                #[cfg(verus_keep_ghost)]
                #[verifier::spec]
                fn ieee_round(self) -> Self {
                    unimplemented!()
                }

                #[cfg(verus_keep_ghost)]
                #[verifier::spec]
                fn ieee_round_ties_even(self) -> Self {
                    unimplemented!()
                }

                #[cfg(verus_keep_ghost)]
                #[verifier::spec]
                fn ieee_trunc(self) -> Self {
                    unimplemented!()
                }

                #[cfg(verus_keep_ghost)]
                #[verifier::spec]
                fn ieee_is_normal(self) -> bool {
                    unimplemented!()
                }

                #[cfg(verus_keep_ghost)]
                #[verifier::spec]
                fn ieee_is_subnormal(self) -> bool {
                    unimplemented!()
                }

                #[cfg(verus_keep_ghost)]
                #[verifier::spec]
                fn ieee_is_zero(self) -> bool {
                    unimplemented!()
                }

                #[cfg(verus_keep_ghost)]
                #[verifier::spec]
                fn ieee_is_infinite(self) -> bool {
                    unimplemented!()
                }

                #[cfg(verus_keep_ghost)]
                #[verifier::spec]
                fn ieee_is_nan(self) -> bool {
                    unimplemented!()
                }

                #[cfg(verus_keep_ghost)]
                #[verifier::spec]
                fn ieee_is_negative(self) -> bool {
                    unimplemented!()
                }

                #[cfg(verus_keep_ghost)]
                #[verifier::spec]
                fn ieee_is_positive(self) -> bool {
                    unimplemented!()
                }
            }
        )*
    }
}

macro_rules! impl_ieee_float_cast {
    ($from:ty, [$($to:ty)*]) => {
        $(
            impl IeeeFloatCast<$to> for $from {
                #[cfg(verus_keep_ghost)]
                #[verifier::spec]
                fn ieee_cast(self) -> $to {
                    unimplemented!()
                }
            }
        )*
    }
}

impl_ieee_float!([f32 f64]);
impl_ieee_float_cast!(f32, [real f64]);
impl_ieee_float_cast!(f64, [real f32]);
impl_ieee_float_cast!(real, [f32 f64]);
impl_ieee_float_cast!(u8, [f32 f64]);
impl_ieee_float_cast!(u16, [f32 f64]);
impl_ieee_float_cast!(u32, [f32 f64]);
impl_ieee_float_cast!(u64, [f32 f64]);
impl_ieee_float_cast!(u128, [f32 f64]);
impl_ieee_float_cast!(usize, [f32 f64]);
impl_ieee_float_cast!(i8, [f32 f64]);
impl_ieee_float_cast!(i16, [f32 f64]);
impl_ieee_float_cast!(i32, [f32 f64]);
impl_ieee_float_cast!(i64, [f32 f64]);
impl_ieee_float_cast!(i128, [f32 f64]);
impl_ieee_float_cast!(isize, [f32 f64]);
impl_ieee_float_cast!(f32, [u8 u16 u32 u64 u128 usize]);
impl_ieee_float_cast!(f32, [i8 i16 i32 i64 i128 isize]);
impl_ieee_float_cast!(f64, [u8 u16 u32 u64 u128 usize]);
impl_ieee_float_cast!(f64, [i8 i16 i32 i64 i128 isize]);

//
//
//

#[cfg(verus_keep_ghost)]
#[verifier::spec]
#[rustc_diagnostic_item = "verus::verus_builtin::f32_to_bits"]
pub fn f32_to_bits(_f: f32) -> u32 {
    unimplemented!()
}

#[cfg(verus_keep_ghost)]
#[verifier::spec]
#[rustc_diagnostic_item = "verus::verus_builtin::f64_to_bits"]
pub fn f64_to_bits(_f: f64) -> u64 {
    unimplemented!()
}

#[cfg(verus_keep_ghost)]
#[rustc_diagnostic_item = "verus::verus_builtin::strslice_new_strlit"]
#[verifier::spec]
pub fn strslice_new_strlit(_id: int) -> &'static str {
    unimplemented!()
}

#[cfg(verus_keep_ghost)]
#[rustc_diagnostic_item = "verus::verus_builtin::strslice_len"]
#[verifier::spec]
pub fn strslice_len<A>(_a: A) -> nat {
    unimplemented!()
}

#[cfg(verus_keep_ghost)]
#[rustc_diagnostic_item = "verus::verus_builtin::strslice_get_char"]
#[verifier::spec]
pub fn strslice_get_char<A>(_a: A, _i: int) -> char {
    unimplemented!()
}

#[cfg(verus_keep_ghost)]
#[rustc_diagnostic_item = "verus::verus_builtin::reveal_strlit"]
#[verifier::proof]
pub fn reveal_strlit<A>(_a: A) {
    unimplemented!()
}

#[cfg(verus_keep_ghost)]
#[rustc_diagnostic_item = "verus::verus_builtin::reveal_byteslit"]
#[verifier::proof]
pub fn reveal_byteslit<A>(_a: A) {
    unimplemented!()
}

#[cfg_attr(verus_keep_ghost, rustc_diagnostic_item = "verus::verus_builtin::FnSpec")]
pub struct FnSpec<Args, Output> {
    phantom: PhantomData<(Args, Output)>,
}

#[cfg(verus_keep_ghost)]
impl<Args: core::marker::Tuple, Output> FnOnce<Args> for FnSpec<Args, Output> {
    type Output = Output;
    extern "rust-call" fn call_once(self, _: Args) -> <Self as FnOnce<Args>>::Output {
        todo!()
    }
}

#[cfg(verus_keep_ghost)]
impl<Args: core::marker::Tuple, Output> FnMut<Args> for FnSpec<Args, Output> {
    extern "rust-call" fn call_mut(&mut self, _: Args) -> <Self as FnOnce<Args>>::Output {
        todo!()
    }
}

#[cfg(verus_keep_ghost)]
impl<Args: core::marker::Tuple, Output> Fn<Args> for FnSpec<Args, Output> {
    extern "rust-call" fn call(&self, _: Args) -> <Self as FnOnce<Args>>::Output {
        todo!()
    }
}

#[cfg(verus_keep_ghost)]
#[rustc_diagnostic_item = "verus::verus_builtin::closure_to_fn_spec"]
pub fn closure_to_fn_spec<Args: core::marker::Tuple, F: FnOnce<Args>>(
    _f: F,
) -> FnSpec<Args, F::Output> {
    unimplemented!();
}

#[cfg(verus_keep_ghost)]
#[rustc_diagnostic_item = "verus::verus_builtin::call_requires"]
pub fn call_requires<Args: core::marker::Tuple, F: FnOnce<Args>>(_f: F, _args: Args) -> bool {
    unimplemented!();
}

#[cfg(verus_keep_ghost)]
#[rustc_diagnostic_item = "verus::verus_builtin::call_ensures"]
pub fn call_ensures<Args: core::marker::Tuple, F: FnOnce<Args>>(
    _f: F,
    _args: Args,
    _output: F::Output,
) -> bool {
    unimplemented!();
}

#[cfg(verus_keep_ghost)]
#[rustc_diagnostic_item = "verus::verus_builtin::call_opens_invariants"]
pub fn call_opens_invariants<Args: core::marker::Tuple, F: FnOnce<Args>, I>(
    _f: F,
    _args: Args,
) -> I {
    unimplemented!();
}

// Support for proof_fn

/// FnProof is the type of proof closures; the syntax proof_fn is used to wrap FnProof
#[cfg_attr(verus_keep_ghost, rustc_diagnostic_item = "verus::verus_builtin::FnProof")]
pub struct FnProof<'a, Options, ArgModes, OutMode, Args, Output> {
    _no_sync_send: NoSyncSend,
    _lifetime: PhantomData<&'a fn(Args) -> Output>,
    _options: PhantomData<Options>,
    _arg_modes: PhantomData<ArgModes>,
    _out_mode: PhantomData<OutMode>,
}

#[doc(hidden)]
#[cfg_attr(verus_keep_ghost, rustc_diagnostic_item = "verus::verus_builtin::FOpts")]
pub struct FOpts<
    const USAGE: u8,
    ReqEns,
    const COPY: u8,
    const SEND: u8,
    const SYNC: u8,
    const OPENS: u8,
> {
    _no_sync_send: NoSyncSend,
    _req_ens: PhantomData<ReqEns>,
}

// Note: the names Trk and RqEn are kept short;
// otherwise, Rust will create a "*.long-type-*" file whenever there is a type error involving
// FnProof<...> that doesn't fit into a short enough string.
// For further brevity, integers are used for USAGE, COPY, SEND, SYNC, OPENS,
// and () is used as the type to indicate "not tracked" or "no ReqEns".

pub const PROOF_FN_ONCE: u8 = 1;
pub const PROOF_FN_MUT: u8 = 2;
pub const PROOF_FN: u8 = 3;
pub const PROOF_FN_COPY: u8 = 4;
pub const PROOF_FN_SEND: u8 = 5;
pub const PROOF_FN_SYNC: u8 = 6;
pub const PROOF_FN_OPENS: u8 = 7;

// tracked
#[doc(hidden)]
#[cfg_attr(verus_keep_ghost, rustc_diagnostic_item = "verus::verus_builtin::Trk")]
pub struct Trk;

// ReqEns
#[doc(hidden)]
#[cfg_attr(verus_keep_ghost, rustc_diagnostic_item = "verus::verus_builtin::RqEn")]
pub struct RqEn<R>(PhantomData<R>);

#[cfg_attr(verus_keep_ghost, rustc_diagnostic_item = "verus::verus_builtin::ProofFnNoOpens")]
#[cfg_attr(verus_keep_ghost, verifier::sealed)]
pub trait ProofFnNoOpens {}

#[cfg_attr(verus_keep_ghost, rustc_diagnostic_item = "verus::verus_builtin::ProofFnOnceOpens")]
#[cfg_attr(verus_keep_ghost, verifier::sealed)]
pub trait ProofFnOnceOpens {}
#[cfg_attr(verus_keep_ghost, rustc_diagnostic_item = "verus::verus_builtin::ProofFnMutOpens")]
#[cfg_attr(verus_keep_ghost, verifier::sealed)]
pub trait ProofFnMutOpens: ProofFnOnceOpens {}
#[cfg_attr(verus_keep_ghost, rustc_diagnostic_item = "verus::verus_builtin::ProofFnOpens")]
#[cfg_attr(verus_keep_ghost, verifier::sealed)]
pub trait ProofFnOpens: ProofFnMutOpens {}

#[cfg_attr(verus_keep_ghost, verifier::sealed)]
pub trait ProofFnOnce: ProofFnOnceOpens + ProofFnNoOpens {}
#[cfg_attr(verus_keep_ghost, verifier::sealed)]
pub trait ProofFnMut: ProofFnOnce + ProofFnMutOpens + ProofFnNoOpens {}
#[cfg_attr(verus_keep_ghost, verifier::sealed)]
pub trait ProofFn: ProofFnMut + ProofFnOpens + ProofFnNoOpens {}

// We define ProofFnReqEns<R> as a wrapper around a trait with an associated type,
// because the broadcast lemma for ProofFnReqEns needs an associated type to trigger properly
// (it can't be directly generic over ReqEns)
#[doc(hidden)]
#[cfg_attr(verus_keep_ghost, verifier::sealed)]
pub trait ProofFnReqEnsAssoc {
    type ReqEns;
}
pub trait ProofFnReqEns<R>: ProofFnReqEnsAssoc<ReqEns = R> {}

pub trait ProofFnReqEnsDef<Args, Output> {
    #[cfg(verus_keep_ghost)]
    #[verifier::spec]
    #[rustc_diagnostic_item = "verus::verus_builtin::ProofFnReqEnsDef::req"]
    fn req(_args: Args) -> bool;

    #[cfg(verus_keep_ghost)]
    #[verifier::spec]
    #[rustc_diagnostic_item = "verus::verus_builtin::ProofFnReqEnsDef::ens"]
    fn ens(_args: Args, _output: Output) -> bool;
}

impl<const USAGE: u8, ReqEns, const COPY: u8, const SEND: u8, const SYNC: u8, const OPENS: u8>
    ProofFnOnceOpens for FOpts<USAGE, ReqEns, COPY, SEND, SYNC, OPENS>
{
}
impl<ReqEns, const COPY: u8, const SEND: u8, const SYNC: u8, const OPENS: u8> ProofFnMutOpens
    for FOpts<PROOF_FN_MUT, ReqEns, COPY, SEND, SYNC, OPENS>
{
}
impl<ReqEns, const COPY: u8, const SEND: u8, const SYNC: u8, const OPENS: u8> ProofFnMutOpens
    for FOpts<PROOF_FN, ReqEns, COPY, SEND, SYNC, OPENS>
{
}
impl<ReqEns, const COPY: u8, const SEND: u8, const SYNC: u8, const OPENS: u8> ProofFnOpens
    for FOpts<PROOF_FN, ReqEns, COPY, SEND, SYNC, OPENS>
{
}

impl<const USAGE: u8, ReqEns, const COPY: u8, const SEND: u8, const SYNC: u8> ProofFnOnce
    for FOpts<USAGE, ReqEns, COPY, SEND, SYNC, 0>
{
}
impl<ReqEns, const COPY: u8, const SEND: u8, const SYNC: u8> ProofFnMut
    for FOpts<PROOF_FN_MUT, ReqEns, COPY, SEND, SYNC, 0>
{
}
impl<ReqEns, const COPY: u8, const SEND: u8, const SYNC: u8> ProofFnMut
    for FOpts<PROOF_FN, ReqEns, COPY, SEND, SYNC, 0>
{
}
impl<ReqEns, const COPY: u8, const SEND: u8, const SYNC: u8> ProofFn
    for FOpts<PROOF_FN, ReqEns, COPY, SEND, SYNC, 0>
{
}

impl<const USAGE: u8, R, const COPY: u8, const SEND: u8, const SYNC: u8, const OPENS: u8>
    ProofFnReqEnsAssoc for FOpts<USAGE, RqEn<R>, COPY, SEND, SYNC, OPENS>
{
    type ReqEns = R;
}
impl<const USAGE: u8, R, const COPY: u8, const SEND: u8, const SYNC: u8, const OPENS: u8>
    ProofFnReqEns<R> for FOpts<USAGE, RqEn<R>, COPY, SEND, SYNC, OPENS>
{
}
impl<const USAGE: u8, ReqEns, const SEND: u8, const SYNC: u8, const OPENS: u8> Clone
    for FOpts<USAGE, ReqEns, PROOF_FN_COPY, SEND, SYNC, OPENS>
{
    fn clone(&self) -> Self {
        unimplemented!()
    }
}
impl<const USAGE: u8, ReqEns, const SEND: u8, const SYNC: u8, const OPENS: u8> Copy
    for FOpts<USAGE, ReqEns, PROOF_FN_COPY, SEND, SYNC, OPENS>
{
}
unsafe impl<const USAGE: u8, ReqEns, const COPY: u8, const SYNC: u8, const OPENS: u8> Send
    for FOpts<USAGE, ReqEns, COPY, PROOF_FN_SEND, SYNC, OPENS>
{
}
unsafe impl<const USAGE: u8, ReqEns, const COPY: u8, const SEND: u8, const OPENS: u8> Sync
    for FOpts<USAGE, ReqEns, COPY, SEND, PROOF_FN_SYNC, OPENS>
{
}
impl<const USAGE: u8, ReqEns, const COPY: u8, const SEND: u8, const SYNC: u8> ProofFnNoOpens
    for FOpts<USAGE, ReqEns, COPY, SEND, SYNC, 0>
{
}

#[cfg(verus_keep_ghost)]
impl<'a, Options: ProofFnOnceOpens, ArgModes, OutMode, Args: core::marker::Tuple, Output>
    FnOnce<Args> for FnProof<'a, Options, ArgModes, OutMode, Args, Output>
{
    type Output = Output;
    extern "rust-call" fn call_once(self, _: Args) -> <Self as FnOnce<Args>>::Output {
        unimplemented!()
    }
}

#[cfg(verus_keep_ghost)]
impl<'a, Options: ProofFnMutOpens, ArgModes, OutMode, Args: core::marker::Tuple, Output> FnMut<Args>
    for FnProof<'a, Options, ArgModes, OutMode, Args, Output>
{
    extern "rust-call" fn call_mut(&mut self, _: Args) -> <Self as FnOnce<Args>>::Output {
        unimplemented!()
    }
}

#[cfg(verus_keep_ghost)]
impl<'a, Options: ProofFnOpens, ArgModes, OutMode, Args: core::marker::Tuple, Output> Fn<Args>
    for FnProof<'a, Options, ArgModes, OutMode, Args, Output>
{
    extern "rust-call" fn call(&self, _: Args) -> <Self as FnOnce<Args>>::Output {
        unimplemented!()
    }
}

impl<'a, Options: Copy, ArgModes, OutMode, Args, Output> Clone
    for FnProof<'a, Options, ArgModes, OutMode, Args, Output>
{
    fn clone(&self) -> Self {
        *self
    }
}

impl<'a, Options: Copy, ArgModes, OutMode, Args, Output> Copy
    for FnProof<'a, Options, ArgModes, OutMode, Args, Output>
{
}

unsafe impl<'a, Options: Send, ArgModes, OutMode, Args, Output> Send
    for FnProof<'a, Options, ArgModes, OutMode, Args, Output>
{
}

unsafe impl<'a, Options: Sync, ArgModes, OutMode, Args, Output> Sync
    for FnProof<'a, Options, ArgModes, OutMode, Args, Output>
{
}

#[doc(hidden)]
#[cfg(verus_keep_ghost)]
#[cfg_attr(verus_keep_ghost, verifier::sealed)]
pub trait ConfirmUsage<Args, Output, const USAGE: u8, F> {}
#[cfg(verus_keep_ghost)]
impl<Args: core::marker::Tuple, Output, F: FnOnce<Args, Output = Output>>
    ConfirmUsage<Args, Output, PROOF_FN_ONCE, F> for ProofFnConfirm
{
}
#[cfg(verus_keep_ghost)]
impl<Args: core::marker::Tuple, Output, F: FnMut<Args, Output = Output>>
    ConfirmUsage<Args, Output, PROOF_FN_MUT, F> for ProofFnConfirm
{
}
#[cfg(verus_keep_ghost)]
impl<Args: core::marker::Tuple, Output, F: Fn<Args, Output = Output>>
    ConfirmUsage<Args, Output, PROOF_FN, F> for ProofFnConfirm
{
}

pub struct ProofFnConfirm;

#[doc(hidden)]
#[cfg(verus_keep_ghost)]
#[cfg_attr(verus_keep_ghost, verifier::sealed)]
pub trait ConfirmCopy<const COPY: u8, F> {}
#[cfg(verus_keep_ghost)]
impl<F: Copy> ConfirmCopy<PROOF_FN_COPY, F> for ProofFnConfirm {}
#[cfg(verus_keep_ghost)]
impl<F> ConfirmCopy<0, F> for ProofFnConfirm {}

#[doc(hidden)]
#[cfg(verus_keep_ghost)]
#[cfg_attr(verus_keep_ghost, verifier::sealed)]
pub trait ConfirmSend<const SEND: u8, F> {}
#[cfg(verus_keep_ghost)]
impl<F: Send> ConfirmSend<PROOF_FN_SEND, F> for ProofFnConfirm {}
#[cfg(verus_keep_ghost)]
impl<F> ConfirmSend<0, F> for ProofFnConfirm {}

#[doc(hidden)]
#[cfg(verus_keep_ghost)]
#[cfg_attr(verus_keep_ghost, verifier::sealed)]
pub trait ConfirmSync<const SYNC: u8, F> {}
#[cfg(verus_keep_ghost)]
impl<F: Sync> ConfirmSync<PROOF_FN_SYNC, F> for ProofFnConfirm {}
#[cfg(verus_keep_ghost)]
impl<F> ConfirmSync<0, F> for ProofFnConfirm {}

#[doc(hidden)]
#[cfg(verus_keep_ghost)]
#[cfg_attr(verus_keep_ghost, verifier::sealed)]
pub trait ConfirmTracked {}
#[cfg(verus_keep_ghost)]
impl ConfirmTracked for Trk {}
#[cfg(verus_keep_ghost)]
impl ConfirmTracked for () {}

// Note: Rust can check the well-formedness of all the type arguments except ArgModes;
// we check ArgModes in the conversion to VIR
#[doc(hidden)]
#[cfg(verus_keep_ghost)]
#[cfg_attr(verus_keep_ghost, rustc_diagnostic_item = "verus::verus_builtin::closure_to_fn_proof")]
pub fn closure_to_fn_proof<
    'a,
    const USAGE: u8,
    const COPY: u8,
    const SEND: u8,
    const SYNC: u8,
    const OPENS: u8,
    ArgModes,
    OutMode,
    Args,
    Output,
    F: 'a,
>(
    _f: F,
) -> FnProof<'a, FOpts<USAGE, (), COPY, SEND, SYNC, OPENS>, ArgModes, OutMode, Args, Output>
where
    ProofFnConfirm: ConfirmUsage<Args, Output, USAGE, F>,
    ProofFnConfirm: ConfirmCopy<COPY, F>,
    ProofFnConfirm: ConfirmSend<SEND, F>,
    ProofFnConfirm: ConfirmSync<SYNC, F>,
    ArgModes: core::marker::Tuple,
    OutMode: ConfirmTracked,
    Args: core::marker::Tuple,
{
    unimplemented!()
}

// Intrinsics defined in the AIR prelude related to word-sizes and bounded ints
#[cfg(verus_keep_ghost)]
#[rustc_diagnostic_item = "verus::verus_builtin::unsigned_max"]
pub fn unsigned_max(_word_bits: nat) -> nat {
    unimplemented!();
}

#[cfg(verus_keep_ghost)]
#[rustc_diagnostic_item = "verus::verus_builtin::signed_min"]
pub fn signed_min(_word_bits: nat) -> int {
    unimplemented!();
}

#[cfg(verus_keep_ghost)]
#[rustc_diagnostic_item = "verus::verus_builtin::signed_max"]
pub fn signed_max(_word_bits: nat) -> nat {
    unimplemented!();
}

#[cfg(verus_keep_ghost)]
#[rustc_diagnostic_item = "verus::verus_builtin::arch_word_bits"]
pub fn arch_word_bits() -> nat {
    unimplemented!();
}

#[cfg(verus_keep_ghost)]
#[rustc_diagnostic_item = "verus::verus_builtin::is_smaller_than"]
pub fn is_smaller_than<A, B>(_: A, _: B) -> bool {
    unimplemented!();
}

#[cfg(verus_keep_ghost)]
#[rustc_diagnostic_item = "verus::verus_builtin::is_smaller_than_lexicographic"]
pub fn is_smaller_than_lexicographic<A, B>(_: A, _: B) -> bool {
    unimplemented!();
}

#[cfg(verus_keep_ghost)]
#[rustc_diagnostic_item = "verus::verus_builtin::is_smaller_than_recursive_function_field"]
pub fn is_smaller_than_recursive_function_field<A, B>(_: A, _: B) -> bool {
    unimplemented!();
}

#[macro_export]
#[cfg(not(verus_verify_core))]
macro_rules! decreases_to_internal {
    ($($x:expr),* $(,)? => $($y:expr),* $(,)?) => {
        $crate::is_smaller_than_lexicographic(($($y,)*), ($($x,)*))
    }
}

/// decreases_to!(b => a) means that height(a) < height(b), so that b can decrease to a
/// in decreases clauses.
/// decreases_to!(b1, ..., bn => a1, ..., am) can compare lexicographically ordered values,
/// which can be useful when making assertions about decreases clauses.
/// Notes:
/// - decreases_to! desugars to a call to is_smaller_than_lexicographic.
/// - you can write #[trigger](decreases_to!(b => a)) to trigger on height(a).
///   (in the SMT encoding, height is a function call and is a useful trigger,
///   while is_smaller_than/is_smaller_than_lexicographic is not a function call
///   and is not a useful trigger.)
#[macro_export]
#[cfg(not(verus_verify_core))]
macro_rules! decreases_to {
    ($($x:tt)*) => {
        ::verus_builtin_macros::verus_proof_macro_exprs!($crate::decreases_to_internal!($($x)*))
    };
}

#[macro_export]
#[cfg(verus_verify_core)]
macro_rules! decreases_to_internal {
    ($($x:expr),* $(,)? => $($y:expr),* $(,)?) => {
        $crate::verus_builtin::is_smaller_than_lexicographic(($($y,)*), ($($x,)*))
    }
}

#[macro_export]
#[cfg(verus_verify_core)]
macro_rules! decreases_to {
    ($($x:tt)*) => {
        ::verus_builtin_macros::verus_proof_macro_exprs!($crate::verus_builtin::decreases_to_internal!($($x)*))
    };
}

#[cfg(verus_verify_core)]
pub use decreases_to;
#[cfg(verus_verify_core)]
pub use decreases_to_internal;

#[cfg(verus_keep_ghost)]
#[rustc_diagnostic_item = "verus::verus_builtin::global_size_of"]
#[verifier::spec]
pub const fn global_size_of<T>(_bytes: usize) {}

#[cfg(verus_keep_ghost)]
#[rustc_diagnostic_item = "verus::verus_builtin::inline_air_stmt"]
#[verifier::proof]
pub fn inline_air_stmt(_s: &str) {
    unimplemented!()
}

#[cfg(verus_keep_ghost)]
#[rustc_diagnostic_item = "verus::verus_builtin::array_index"]
#[verifier::spec]
pub fn array_index<T, const N: usize>(_a: [T; N], _i: int) -> T {
    unimplemented!()
}

/// Needed for the THIR-based erasure (rustc_mir_build_additional_files)

#[cfg(verus_keep_ghost)]
#[rustc_diagnostic_item = "verus::verus_builtin::erased_ghost_value"]
pub fn erased_ghost_value<S, T>(_: S) -> T {
    unimplemented!()
}

#[cfg(verus_keep_ghost)]
#[rustc_diagnostic_item = "verus::verus_builtin::shadow_ghost_value"]
pub fn shadow_ghost_value<S, T>(_: S) -> T {
    unimplemented!()
}

#[cfg(verus_keep_ghost)]
#[rustc_diagnostic_item = "verus::verus_builtin::verus_erasure_get_first"]
pub fn verus_erasure_get_first<S, T>(s: S, _: T) -> S {
    s
}

#[cfg(verus_keep_ghost)]
#[rustc_diagnostic_item = "verus::verus_builtin::mutable_reference_tie"]
pub fn mutable_reference_tie<'a, T: ?Sized, U: ?Sized>(_a: &'a mut T, _b: &'a mut U) -> &'a mut T {
    unimplemented!()
}

#[cfg(verus_keep_ghost)]
#[rustc_diagnostic_item = "verus::verus_builtin::two_phase_mutable_reference_tie"]
pub fn two_phase_mutable_reference_tie<'a, T: ?Sized, U: ?Sized>(
    _a: &'a mut T,
    _b: &'a mut U,
) -> &'a mut T {
    unimplemented!()
}

/// Directives and spec functions related to &mut references

#[cfg(verus_keep_ghost)]
#[rustc_diagnostic_item = "verus::verus_builtin::has_resolved"]
#[verifier::spec]
pub fn has_resolved<T>(_t: T) -> bool {
    unimplemented!()
}

// Alternate form of has_resolved for when you need to work with an unsized type
// (note that has_resolved::<&T> is usually not the same as has_resolved::<T>
#[cfg(verus_keep_ghost)]
#[rustc_diagnostic_item = "verus::verus_builtin::has_resolved_unsized"]
#[verifier::spec]
pub fn has_resolved_unsized<T: ?Sized>(_t: &T) -> bool {
    unimplemented!()
}

#[cfg(verus_keep_ghost)]
#[rustc_diagnostic_item = "verus::verus_builtin::mut_ref_current"]
#[verifier::spec]
pub fn mut_ref_current<T>(_mut_ref: &mut T) -> T {
    unimplemented!()
}

#[cfg(verus_keep_ghost)]
#[rustc_diagnostic_item = "verus::verus_builtin::mut_ref_future"]
#[verifier::spec]
pub fn mut_ref_future<T>(_mut_ref: &mut T) -> T {
    unimplemented!()
}

#[cfg(verus_keep_ghost)]
#[rustc_diagnostic_item = "verus::verus_builtin::final_"]
#[verifier::spec]
pub fn final_<T: ?Sized>(_mut_ref: &mut T) -> &mut T {
    unimplemented!()
}

#[cfg(verus_keep_ghost)]
#[rustc_diagnostic_item = "verus::verus_builtin::after_borrow"]
#[verifier::spec]
pub fn after_borrow<T>(_: T) -> T {
    unimplemented!()
}

#[cfg(verus_keep_ghost)]
#[rustc_diagnostic_item = "verus::verus_builtin::mut_ref_tracked"]
pub fn mut_ref_tracked<T>(_: &mut T) -> &mut Tracked<T> {
    unimplemented!()
}

#[cfg(verus_keep_ghost)]
#[rustc_diagnostic_item = "verus::verus_builtin::shr_ref_struct_wrap"]
pub fn shr_ref_struct_wrap<'a, 'b, A, B>(
    _: &'a A,
    _: &'b B,
    _variant: &'static str,
    _field: &'static str,
) -> &'a B {
    unimplemented!()
}
