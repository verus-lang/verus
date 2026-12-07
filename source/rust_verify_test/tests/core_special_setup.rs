#![feature(rustc_private)]
#[macro_use]
mod common;
use common::*;

test_verify_one_file_with_options! {
    #[test] test_is_core ["--is-core", "no-auto-import-verus_builtin"] => code! {
        #![allow(unused_parens)]
        #![allow(unused_imports)]
        #![allow(dead_code)]
        #![allow(unused_attributes)]
        #![allow(unused_variables)]
        #![feature(trusted_random_access)]

        #![cfg_attr(verus_keep_ghost, feature(atomic_internals))]
        #![cfg_attr(verus_keep_ghost, feature(generic_atomic))]
        #![cfg_attr(verus_keep_ghost, feature(core_intrinsics))]
        #![cfg_attr(verus_keep_ghost, feature(allocator_ext))]
        #![cfg_attr(verus_keep_ghost, feature(step_trait))]
        #![cfg_attr(verus_keep_ghost, feature(ptr_metadata))]

        #![cfg_attr(verus_keep_ghost, feature(derive_clone_copy_internals))]
        #![cfg_attr(verus_keep_ghost, feature(slice_index_methods))]
        #![cfg_attr(verus_keep_ghost, feature(freeze))]
        #![cfg_attr(verus_keep_ghost, feature(sized_hierarchy))]
        #![cfg_attr(verus_keep_ghost, feature(const_destruct))]
        #![cfg_attr(verus_keep_ghost, feature(derive_eq_internals))]
        #![cfg_attr(verus_keep_ghost, feature(nonzero_internals))]
        #![cfg_attr(verus_keep_ghost, feature(try_trait_v2_residual))]
        #![feature(hint_must_use)]
        #![cfg_attr(verus_keep_ghost, feature(fmt_internals))]
        #![cfg_attr(verus_keep_ghost, feature(fmt_arguments_from_str))]
        #![cfg_attr(verus_keep_ghost, feature(fmt_helpers_for_derive))]
        #![cfg_attr(verus_keep_ghost, feature(panic_internals))]
        #![cfg_attr(verus_keep_ghost, feature(maybe_uninit_array_assume_init))]
        #![cfg_attr(verus_keep_ghost, feature(trivial_clone))]
        #![cfg_attr(
            verus_keep_ghost,
            feature(fn_traits),
        )]
        #![cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]

        #[verifier::external]
        #[path="../../../../builtin/src/lib.rs"]
        mod verus_builtin;

        #[path="../../../../vstd/vstd.rs"]
        mod vstd;

        // In --is-core mode, verus_builtin leaves Tracked's Deref impls to core.
        impl<A: ?Sized> core::ops::Deref for verus_builtin::Tracked<A> {
            type Target = A;
            fn deref(&self) -> &A {
                unimplemented!();
            }
        }

        impl<A: ?Sized> core::ops::DerefMut for verus_builtin::Tracked<A> {
            fn deref_mut(&mut self) -> &mut A {
                unimplemented!();
            }
        }

        mod test {
            use crate::vstd::set::*;
            use crate::vstd::seq::*;
            use crate::vstd::multiset::*;
            use crate::vstd::prelude::*;

            verus!{
            #[verifier::external_type_specification]
            #[verifier::accept_recursive_types(V)]
            #[verifier::ext_equal]
            pub struct ExOption<V>(core::option::Option<V>);

            #[verifier::external_type_specification]
            #[verifier::accept_recursive_types(T)]
            #[verifier::reject_recursive_types_in_ground_variants(E)]
            pub struct ExResult<T, E>(core::result::Result<T, E>);

            // In --is-core mode, vstd leaves the Deref traits' specs to core.
            #[verifier::external_trait_specification]
            pub trait ExDeref: core::marker::PointeeSized {
                type ExternalTraitSpecificationFor: core::ops::Deref;

                type Target: ?Sized;

                fn deref(&self) -> &Self::Target;
            }

            #[verifier::external_trait_specification]
            pub trait ExDerefMut: core::ops::Deref + core::marker::PointeeSized {
                type ExternalTraitSpecificationFor: core::ops::DerefMut;

                fn deref_mut(&mut self) -> &mut Self::Target;
            }

            // In --is-core mode, vstd leaves NonZero's specs and View impl to core.
            #[verifier::external_trait_specification]
            pub trait ExZeroablePrimitive: Sized + Copy {
                type ExternalTraitSpecificationFor: core::num::ZeroablePrimitive;
            }

            #[verifier::external_type_specification]
            #[verifier::external_body]
            #[verifier::reject_recursive_types(T)]
            pub struct ExNonZero<T: core::num::ZeroablePrimitive>(core::num::NonZero<T>);

            impl<T: core::num::ZeroablePrimitive> View for core::num::NonZero<T> {
                type V = T;

                uninterp spec fn view(&self) -> Self::V;
            }

            #[verifier::inline]
            pub open spec fn spec_unwrap<T>(option: Option<T>) -> T
                recommends
                    option is Some,
            {
                option->0
            }

            #[verifier::when_used_as_spec(spec_unwrap)]
            pub assume_specification<T>[ Option::<T>::unwrap ](option: Option<T>) -> (t: T)
                requires
                    option is Some,
                ensures
                    t == spec_unwrap(option),
            ;

            #[verifier::allow_in_spec]
            pub assume_specification<T>[ <[T]>::len ](slice: &[T]) -> (len: usize)
                returns
                    crate::vstd::slice::spec_slice_len(slice),
            ;

            proof fn test_seqs(a: Seq<int>, b: Seq<int>)
                requires a == b,
            {
                crate::vstd::seq_lib::assert_seqs_equal!(a, b);
                crate::vstd::seq_lib::assert_seqs_equal!(a == b);
            }

            proof fn test_sets(a: Set<int>, b: Set<int>)
                requires a == b,
            {
                crate::vstd::set_lib::assert_sets_equal!(a, b);
                crate::vstd::set_lib::assert_sets_equal!(a == b);
            }

            proof fn test_multisets(a: Multiset<int>, b: Multiset<int>)
                requires a == b,
            {
                crate::vstd::multiset::assert_multisets_equal!(a, b);
                crate::vstd::multiset::assert_multisets_equal!(a == b);
            }

            broadcast use crate::vstd::slice::group_slice_axioms;

            fn test_slice_index(x: &[u8]) -> u8
                requires x@.len() > 0
            {
                x[0]
            }

            fn test_ptr_stuff(a: *mut u8, b: *mut [u8; 2]) {
                let t = a as *mut u16;
                let s = b as *mut [u8];
            }

            }
        }

        fn main() { }
    } => Ok(())
}
