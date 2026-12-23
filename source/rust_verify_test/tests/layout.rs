#![feature(rustc_private)]
#[macro_use]
mod common;
use common::*;

test_verify_one_file_with_options! {
    #[test] int_intrinsic_path_requires_full_match ["--crate-name=u8"] => verus_code! {
        // These paths start with integer intrinsic names but refer to user constants.
        struct MINIMUM;
        impl MINIMUM {
            const C: u8 = 5;
        }

        struct MAX;
        impl MAX {
            const C: u8 = 5;
        }

        struct BITS;
        impl BITS {
            const C: u8 = 5;
        }

        fn user_constants() {
            assert(MINIMUM::C == 5);
            assert(MAX::C == 5);
            assert(BITS::C == 5);
        }

        fn primitive_constants() {
            assert(u8::MIN == 0);
            assert(u8::MAX == 255);
            assert(u8::BITS == 8);
        }

        fn min_not_intrinsic() -> (r: u8)
            ensures MINIMUM::C == 0 // FAILS
        {
            MINIMUM::C
        }

        fn max_not_intrinsic() -> (r: u8)
            ensures MAX::C == 255 // FAILS
        {
            MAX::C
        }

        fn bits_not_intrinsic() -> (r: u8)
            ensures BITS::C == 8 // FAILS
        {
            BITS::C
        }
    } => Err(err) => {
        assert_fails(err.clone(), 3);
        assert!(err.errors.iter().all(|e| e.message == "postcondition not satisfied"));
    }
}

test_verify_one_file! {
    #[test] test_with_no_flag verus_code! {
        fn test() {
            // these are all prelude axioms

            assert(arch_word_bits() == 32 || arch_word_bits() == 64);

            assert(signed_max(8) == 0x7f);
            assert(signed_max(16) == 0x7fff);
            assert(signed_max(32) == 0x7fffffff);
            assert(signed_max(64) == 0x7fffffffffffffff);

            assert(unsigned_max(8) == 0xff);
            assert(unsigned_max(16) == 0xffff);
            assert(unsigned_max(32) == 0xffffffff);
            assert(unsigned_max(64) == 0xffffffffffffffff);

            assert(signed_min(8) == -0x80);
            assert(signed_min(16) == -0x8000);
            assert(signed_min(32) == -0x80000000);
            assert(signed_min(64) == -0x8000000000000000);

            // assert-by-compute should work

            assert(signed_max(8) == 0x7f) by(compute);
            assert(signed_max(16) == 0x7fff) by(compute);
            assert(signed_max(32) == 0x7fffffff) by(compute);
            assert(signed_max(64) == 0x7fffffffffffffff) by(compute);

            assert(unsigned_max(8) == 0xff) by(compute);
            assert(unsigned_max(16) == 0xffff) by(compute);
            assert(unsigned_max(32) == 0xffffffff) by(compute);
            assert(unsigned_max(64) == 0xffffffffffffffff) by(compute);

            assert(signed_min(8) == -0x80) by(compute);
            assert(signed_min(16) == -0x8000) by(compute);
            assert(signed_min(32) == -0x80000000) by(compute);
            assert(signed_min(64) == -0x8000000000000000) by(compute);

            // assert-by-compute computes the exponents directly, so it can get
            // a few that aren't prelude axioms:

            assert(signed_max(0) == 0) by(compute);
            assert(unsigned_max(0) == 0) by(compute);
            assert(signed_min(0) == 0) by(compute);

            assert(signed_max(3) == 3) by(compute);
            assert(unsigned_max(3) == 7) by(compute);
            assert(signed_min(3) == -4) by(compute);
        }

        fn constants() {
            assert(u8::MIN == 0);
            assert(u16::MIN == 0);
            assert(u32::MIN == 0);
            assert(u64::MIN == 0);
            assert(u128::MIN == 0);
            assert(usize::MIN == 0);

            assert(i8::MIN == -0x80);
            assert(i16::MIN == -0x8000);
            assert(i32::MIN == -0x80000000);
            assert(i64::MIN == -0x8000000000000000);
            assert(i128::MIN == -0x80000000000000000000000000000000);
            assert(isize::MIN == -0x80000000 || isize::MIN == -0x8000000000000000);

            assert(u8::MAX == 0xff);
            assert(u16::MAX == 0xffff);
            assert(u32::MAX == 0xffffffff);
            assert(u64::MAX == 0xffffffffffffffff);
            assert(u128::MAX == 0xffffffffffffffffffffffffffffffff);
            assert(usize::MAX == 0xffffffff || usize::MAX == 0xffffffffffffffff);

            assert(i8::MAX == 0x7f);
            assert(i16::MAX == 0x7fff);
            assert(i32::MAX == 0x7fffffff);
            assert(i64::MAX == 0x7fffffffffffffff);
            assert(i128::MAX == 0x7fffffffffffffffffffffffffffffff);
            assert(isize::MAX == 0x7fffffff || isize::MAX == 0x7fffffffffffffff);

            assert(u8::BITS == 8);
            assert(u16::BITS == 16);
            assert(u32::BITS == 32);
            assert(u64::BITS == 64);
            assert(u128::BITS == 128);
            assert(usize::BITS == 32 || usize::BITS == 64);

            assert(i8::BITS == 8);
            assert(i16::BITS == 16);
            assert(i32::BITS == 32);
            assert(i64::BITS == 64);
            assert(i128::BITS == 128);
            assert(isize::BITS == 32 || isize::BITS == 64);

            // Constant should work in exec-mode
            let x = isize::BITS;
            assert(x == 32 || x == 64);
        }

        fn arch_fail_1() {
            assert(arch_word_bits() == 32); // FAILS
        }
        fn arch_fail_2() {
            assert(arch_word_bits() == 64); // FAILS
        }
        fn arch_fail_3() {
            assert(arch_word_bits() == 32) by(compute); // FAILS
        }
        fn arch_fail_4() {
            assert(arch_word_bits() == 64) by(compute); // FAILS
        }
        fn arch_fail_5() {
            assert(isize::MIN == -0x8000000000000000); // FAILS
        }
    } => Err(err) => assert_fails(err, 5)
}

test_verify_one_file! {
    #[test] signed_min_is_not_nat_issue3116 verus_code! {
        proof fn nat_is_nonnegative(n: nat)
            ensures n >= 0,
        {
        }

        proof fn contradiction()
            ensures false,
        {
            nat_is_nonnegative(signed_min(8));
            assert(signed_min(8) == -128);
        }
    } => Err(err) => assert_rust_error_msg(err, "mismatched types")
}

test_verify_one_file_with_options! {
    #[test] test_set_to_32 ["vstd"] => verus_code! {
        global size_of usize == 4;

        fn test1() {  // ARCH-WORD-BITS-32
            assert(arch_word_bits() == 32);
        }
        fn test2() {
            assert(arch_word_bits() == 32) by(compute);
        }

        fn test_constants() {
            assert(isize::MIN == -0x80000000);
            assert(usize::MAX == 0xffffffff);
            assert(isize::MAX == 0x7fffffff);
            assert(usize::BITS == 32);
            assert(isize::BITS == 32);
        }

        fn fail1() {
            assert(arch_word_bits() == 64); // FAILS
        }
    } => Err(err) => assert_fails(err, 1)
}

test_verify_one_file_with_options! {
    #[test] test_set_to_64 ["vstd"] => verus_code! {
        global size_of usize == 8;

        fn test1() {  // ARCH-WORD-BITS-64
            assert(arch_word_bits() == 64);
        }
        fn test2() {
            assert(arch_word_bits() == 64) by(compute);
        }

        fn test_constants() {
            assert(isize::MIN == -0x8000000000000000);
            assert(usize::MAX == 0xffffffffffffffff);
            assert(isize::MAX == 0x7fffffffffffffff);
            assert(usize::BITS == 64);
            assert(isize::BITS == 64);
        }

        fn fail1() {
            assert(arch_word_bits() == 32); // FAILS
        }
    } => Err(err) => assert_fails(err, 1)
}

test_verify_one_file_with_options! {
    #[test] test_set_to_both_fail_1 ["vstd"] => verus_code! {
        global size_of usize == 8;
        global size_of usize == 4;
    } => Err(err) => assert_rust_error_msg(err, "the name `VERUS_layout_of_usize` is defined multiple times")
}

test_verify_one_file_with_options! {
    #[test] test_set_to_both_fail_2 ["vstd"] => verus_code! {
        global size_of usize == 8;
        mod m3 {
            global size_of usize == 4;
        }
    } => Err(err) => assert_vir_error_msg(err, "the size of `usize` can only be set once per crate")
}

test_verify_one_file_with_options! {
    #[test] test_set_both_usize_isize_pass ["vstd"] => verus_code! {
        global size_of usize == 8;
        global size_of isize == 8;
    } => Ok(())
}

test_verify_one_file_with_options! {
    #[test] test_set_both_usize_isize_fail_1 ["vstd"] => verus_code! {
        global size_of usize == 4;
        global size_of isize == 8;
    } => Err(err) => assert_vir_error_msg(err, "usize or isize have already been set to 32 bits")
}

test_verify_one_file_with_options! {
    #[test] test_set_both_usize_isize_fail_2 ["vstd"] => verus_code! {
        global size_of usize == 8;
        mod m3 {
            global size_of isize == 4;
        }
    } => Err(err) => assert_vir_error_msg(err, "usize or isize have already been set to 64 bits")
}

#[cfg(target_pointer_width = "64")]
test_verify_one_file_with_options! {
    #[test] test_set_to_32_on_64_bit_compile ["vstd", "--compile"] => verus_code! {
        global size_of usize == 4;
    } => Err(err) => {
        assert_rust_error_msg(err.clone(), "evaluation panicked");
        assert!(err.errors[0].rendered.contains("does not have the expected size"));
    }
}

#[cfg(target_pointer_width = "64")]
test_verify_one_file_with_options! {
    #[test] test_set_to_64_on_64_bit_compile ["vstd", "--compile"] => verus_code! {
        global size_of usize == 8;
    } => Ok(())
}

#[cfg(target_pointer_width = "32")]
test_verify_one_file_with_options! {
    #[test] test_set_to_64_on_32_bit_compile ["vstd", "--compile"] => verus_code! {
        global size_of usize == 8;
    } => Err(err) => {
        assert_rust_error_msg(err.clone(), "evaluation of constant value failed");
        assert!(err.errors[0].rendered.contains("does not have the expected size"));
    }
}

#[cfg(target_pointer_width = "32")]
test_verify_one_file_with_options! {
    #[test] test_set_to_32_on_32_bit_compile ["vstd", "--compile"] => verus_code! {
        global size_of usize == 4;
    } => Ok(())
}

// These intrinsics operate on nats so they should be disallowed in 'exec' mode:

test_verify_one_file! {
    #[test] spec_only_unsigned_max verus_code! {
        fn test(y: nat) {
            let x = unsigned_max(y);
        }
    } => Err(err) => assert_vir_error_msg(err, "cannot use `verus_builtin::unsigned_max` in executable context")
}

test_verify_one_file! {
    #[test] spec_only_signed_max verus_code! {
        fn test(y: nat) {
            let x = signed_max(y);
        }
    } => Err(err) => assert_vir_error_msg(err, "cannot use `verus_builtin::signed_max` in executable context")
}

test_verify_one_file! {
    #[test] spec_only_signed_min verus_code! {
        fn test(y: nat) {
            let x = signed_min(y);
        }
    } => Err(err) => assert_vir_error_msg(err, "cannot use `verus_builtin::signed_min` in executable context")
}

test_verify_one_file! {
    #[test] spec_only_arch_word_bits verus_code! {
        fn test() {
            let x = arch_word_bits();
        }
    } => Err(err) => assert_vir_error_msg(err, "cannot use `verus_builtin::arch_word_bits` in executable context")
}

test_verify_one_file_with_options! {
    #[test] test_size_of_1 ["vstd"] => verus_code! {
        global size_of usize == 8;
        global size_of isize == 8;

        fn test() {
            assert(core::mem::size_of::<usize>() == 8);
            assert(core::mem::size_of::<usize>() != 4);
            assert(core::mem::size_of::<isize>() == 8);
            assert(core::mem::size_of::<isize>() != 4);
        }
    } => Ok(())
}

test_verify_one_file_with_options! {
    #[test] test_size_of_2 ["vstd", "--compile"] => verus_code! {
        #[repr(C)]
        struct S { v: u64 }

        global size_of S == 8;

        fn test() {
            assert(core::mem::size_of::<S>() == 8);
        }
    } => Ok(())
}

test_verify_one_file_with_options! {
    #[test] test_size_of_3 ["vstd", "--compile"] => verus_code! {
        #[repr(C)]
        struct S<V> { v: V }

        global size_of S<u64> == 8;

        fn test() {
            assert(core::mem::size_of::<S<u64>>() == 8);
        }
    } => Ok(())
}

test_verify_one_file_with_options! {
    #[test] test_size_of_4 ["vstd", "--compile"] => verus_code! {
        trait T {
            type X;
        }

        struct U {}

        impl T for U {
            type X = u64;
        }

        #[repr(C)]
        struct S<V: T> { v: V::X }

        global size_of S<U> == 8;

        fn test() {
            assert(core::mem::size_of::<S<U>>() == 8);
        }
    } => Ok(())
}

test_verify_one_file_with_options! {
    #[test] test_layout_1 ["vstd", "--compile"] => verus_code! {
        #[repr(C)]
        struct S { v: u64 }

        global layout S is size == 8, align == 8;

        fn test() {
            assert(core::mem::size_of::<S>() == 8);
            assert(core::mem::align_of::<S>() == 8);
        }
    } => Ok(())
}

test_verify_one_file_with_options! {
    #[test] test_layout_2 ["vstd", "--compile"] => verus_code! {
        #[repr(C)]
        struct S { v: u64 }

        global layout S is size == 8;

        fn test() {
            assert(core::mem::size_of::<S>() == 8);
            assert(core::mem::align_of::<S>() == 8); // FAILS
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file_with_options! {
    #[test] test_layout_3 ["vstd", "--compile"] => verus_code! {
        #[repr(C)]
        struct S { v: u64, z: u32 }

        global layout S is size == 16, align == 8;

        fn test() {
            assert(core::mem::size_of::<S>() == 16);
            assert(core::mem::size_of::<S>() != 8);
            assert(core::mem::align_of::<S>() == 8);
            assert(core::mem::align_of::<S>() != 16);
        }
    } => Ok(())
}

test_verify_one_file_with_options! {
    #[test] test_layout_4 ["vstd", "--compile"] => verus_code! {
        #[repr(C)]
        struct S { v: u64, z: u32 }

        global layout S is size == 16, align == 16;
    } => Err(err) => {
        assert_rust_error_msg(err.clone(), "evaluation panicked");
        assert!(err.errors[0].rendered.contains("does not have the expected alignment"));
    }
}

test_verify_one_file_with_options! {
    #[test] test_layout_5 ["vstd", "--compile"] => verus_code! {
        #[repr(C)]
        struct S { v: u64, z: u32 }

        global layout S is size == 8, align == 8;
    } => Err(err) => {
        assert_rust_error_msg(err.clone(), "evaluation panicked");
        assert!(err.errors[0].rendered.contains("does not have the expected size"));
    }
}

test_verify_one_file_with_options! {
    #[test] test_layout_6 ["vstd", "--compile"] => verus_code! {
        #[repr(C)]
        struct S<V> { v: V, z: V }

        global layout S<u64> is size == 16, align == 8;
        global layout S<u32> is size == 8, align == 4;
    } => Ok(())
}

test_verify_one_file_with_options! {
    #[test] test_layouts_for_primitives ["vstd"] => verus_code! {
        proof fn test() {
            assert(size_of::<bool>() == 1);
            assert(size_of::<char>() == 4);
            assert(size_of::<i8>() == 1);
            assert(size_of::<u8>() == 1);
            assert(size_of::<i16>() == 2);
            assert(size_of::<u16>() == 2);
            assert(size_of::<i32>() == 4);
            assert(size_of::<u32>() == 4);
            assert(size_of::<i64>() == 8);
            assert(size_of::<u64>() == 8);
            assert(size_of::<i128>() == 16);
            assert(size_of::<u128>() == 16);

            assert(size_of::<()>() == 0);
            assert(align_of::<()>() == 1);
        }

        proof fn test_alignment_unspecified() {
            // alignments are platform-specific
            assert(align_of::<u32>() == 4); // FAILS
        }

        proof fn test_ptr_layout<T>() {
            assert(size_of::<*mut T>() == size_of::<*const T>());
            assert(size_of::<*mut T>() == size_of::<&T>());
            assert(align_of::<*mut T>() == align_of::<*const T>());
            assert(align_of::<*mut T>() == align_of::<&T>());

            assert(size_of::<*mut T>() == size_of::<usize>());
            assert(align_of::<*mut T>() == align_of::<usize>());
        }

        proof fn test_ptr_layout_unsized<T: ?Sized>() {
            assert(size_of::<*mut T>() == size_of::<*const T>());
            assert(size_of::<*mut T>() == size_of::<&T>());
            assert(align_of::<*mut T>() == align_of::<*const T>());
            assert(align_of::<*mut T>() == align_of::<&T>());

            assert(size_of::<*mut T>() == size_of::<usize>()); // FAILS
        }

        proof fn test_ptr_layout_unsized_2<T: ?Sized>() {
            assert(size_of::<*mut T>() == size_of::<*const T>());
            assert(size_of::<*mut T>() == size_of::<&T>());
            assert(align_of::<*mut T>() == align_of::<*const T>());
            assert(align_of::<*mut T>() == align_of::<&T>());

            assert(align_of::<*mut T>() == align_of::<usize>()); // FAILS
        }
    } => Err(err) => assert_fails(err, 3)
}

test_verify_one_file_with_options! {
    #[cfg(target_pointer_width = "32")] #[test] test_cfg_global_layout_usize_32 ["vstd"] => verus_code! {
        #[cfg(target_pointer_width = "32")]
        global layout usize is size == 4;
        #[cfg(target_pointer_width = "64")]
        global layout usize is size == 8;

        proof fn test() {
            assert(usize::BITS == 32);
        }
    } => Ok(())
}

test_verify_one_file_with_options! {
    #[cfg(target_pointer_width = "64")] #[test] test_cfg_global_layout_usize_64 ["vstd"] => verus_code! {
        #[cfg(target_pointer_width = "32")]
        global layout usize is size == 4;
        #[cfg(target_pointer_width = "64")]
        global layout usize is size == 8;

        proof fn test() {
            assert(usize::BITS == 64);
        }
    } => Ok(())
}

test_verify_one_file_with_options! {
    #[test] test_global_in_fn_body ["vstd"] => verus_code! {
        proof fn p() {
            verus!(global size_of usize == 4;);
        }
    } => Err(err) => assert_vir_error_msg(err, "`global` must be a module-level item")
}

test_verify_one_file_with_options! {
    #[test] test_global_layout_in_module ["vstd"] => verus_code! {
        mod a {
            #[repr(C)]
            pub struct S { pub v: u64 }

            global layout S is size == 8, align == 8;

            pub mod child {
                use vstd::prelude::*;

                proof fn test() {
                    assert(size_of::<super::S>() == 8);
                }
            }
        }

        // sibling and parent modules of the declaring module
        mod sibling {
            use vstd::prelude::*;

            proof fn test() {
                assert(size_of::<crate::a::S>() == 8);
                assert(align_of::<crate::a::S>() == 8);
            }
        }

        proof fn test() {
            assert(size_of::<a::S>() == 8);
        }
    } => Ok(())
}

test_verify_one_file_with_options! {
    #[test] test_derived_layout_struct ["vstd", "-V derive-layout"] => verus_code! {
        struct S { a: u64, b: u32 }
        struct Pair<T> { a: T, b: T }
        enum E { A(u8), B(u16) }

        proof fn test() {
            assert(size_of::<S>() == 16);
            assert(align_of::<S>() == 8);
            assert(size_of::<Pair<u32>>() == 8);
            assert(align_of::<Pair<u32>>() == 4);
            assert(size_of::<(u8, u16)>() == 4);
            assert(size_of::<[u16; 5]>() == 10);
            assert(size_of::<E>() == 4);
            assert(align_of::<u32>() == 4);
        }
    } => Ok(())
}

test_verify_one_file_with_options! {
    #[test] test_derived_layout_off_by_default ["vstd"] => verus_code! {
        struct S { a: u64, b: u32 }

        proof fn test() {
            assert(size_of::<S>() == 16); // FAILS
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file_with_options! {
    #[test] test_derived_layout_wrong_claim ["vstd", "-V derive-layout"] => verus_code! {
        struct S { a: u64, b: u32 }

        proof fn wrong_size() {
            assert(size_of::<S>() == 12); // FAILS
        }

        proof fn wrong_align() {
            assert(align_of::<S>() == 4); // FAILS
        }
    } => Err(err) => assert_fails(err, 2)
}

test_verify_one_file_with_options! {
    #[test] test_derived_layout_in_module ["vstd", "-V derive-layout"] => verus_code! {
        struct S { a: u64, b: u32 }

        mod inner {
            use super::S;

            proof fn test() {
                assert(size_of::<S>() == 16);
            }
        }
    } => Ok(())
}

test_verify_one_file_with_options! {
    #[test] test_derived_layout_generic_unknown ["vstd", "-V derive-layout"] => verus_code! {
        struct Pair<T> { a: T, b: T }

        proof fn param<T>() {
            assert(size_of::<T>() == 8); // FAILS
        }

        proof fn generic_adt<T>() {
            assert(size_of::<Pair<T>>() == 16); // FAILS
        }
    } => Err(err) => assert_fails(err, 2)
}

test_verify_one_file_with_options! {
    #[test] test_derived_layout_declared_layout_wins ["vstd", "-V derive-layout"] => verus_code! {
        #[repr(C)]
        struct S { v: u64 }

        global layout S is size == 8;

        proof fn test() {
            assert(size_of::<S>() == 8);
            assert(align_of::<S>() == 8); // FAILS
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file_with_options! {
    #[cfg(target_pointer_width = "64")] #[test] test_derived_layout_pointer_width_unknown ["vstd", "-V derive-layout"] => verus_code! {
        struct W { p: usize }
        struct R<'a> { r: &'a u8 }

        // the size of `usize` is not known, so layouts that contain it are not derived
        proof fn test() {
            assert(size_of::<W>() == 8); // FAILS
            assert(size_of::<R>() == 8); // FAILS
        }
    } => Err(err) => assert_fails(err, 2)
}

test_verify_one_file_with_options! {
    #[cfg(target_pointer_width = "64")] #[test] test_derived_layout_pointer_width_64 ["vstd", "-V derive-layout"] => verus_code! {
        global layout usize is size == 8;

        struct W { p: usize }
        struct R<'a> { r: &'a u8 }

        proof fn test() {
            assert(size_of::<W>() == 8);
            assert(size_of::<R>() == 8);
        }
    } => Ok(())
}

test_verify_one_file_with_options! {
    #[cfg(target_pointer_width = "64")] #[test] test_derived_layout_pointer_width_32 ["vstd", "-V derive-layout"] => verus_code! {
        global layout usize is size == 4;

        struct S { a: u64 }
        struct W { p: usize }

        // layouts that contain `usize` are not derived for a width other than the target's
        proof fn test() {
            assert(size_of::<S>() == 8);
            assert(size_of::<W>() == 4); // FAILS
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file_with_options! {
    #[test] test_derived_layout_pattern_type ["vstd", "-V derive-layout"] => verus_code! {
        // `NonZero<u32>` contains a pattern type, which does not depend on the pointer width
        proof fn test() {
            assert(size_of::<core::num::NonZeroU32>() == 4);
            assert(size_of::<Option<core::num::NonZeroU32>>() == 4);
        }
    } => Ok(())
}

test_verify_one_file_with_options! {
    #[cfg(target_pointer_width = "64")] #[test] test_derived_layout_pointers ["vstd", "-V derive-layout"] => verus_code! {
        use std::rc::Rc;
        use std::sync::Arc;

        global layout usize is size == 8;

        struct B { b: Box<u8>, c: u8 }

        proof fn test() {
            assert(size_of::<&mut u8>() == 8);
            assert(size_of::<Box<u8>>() == 8);
            assert(size_of::<Rc<u8>>() == 8);
            assert(size_of::<Arc<u8>>() == 8);
            assert(size_of::<Option<Box<u8>>>() == 8);
            assert(size_of::<B>() == 16);
            assert(size_of::<&mut [u8]>() == 16);
            assert(size_of::<Box<u8>>() != 1); // the size of `u8` stays 1
            assert(size_of::<u8>() == 1);
        }

        proof fn wrong() {
            assert(size_of::<Box<u8>>() == 16); // FAILS
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file_with_options! {
    #[cfg(target_pointer_width = "64")] #[test] test_derived_layout_pointers_unknown_width ["vstd", "-V derive-layout"] => verus_code! {
        // the size of `usize` is not known, so the sizes of pointers are not derived
        proof fn test() {
            assert(size_of::<&mut u8>() == 8); // FAILS
            assert(size_of::<Box<u8>>() == 8); // FAILS
        }
    } => Err(err) => assert_fails(err, 2)
}

test_verify_one_file_with_options! {
    #[test] test_derived_layout_unnormalizable_type ["vstd", "-V derive-layout", "-Zcrate-attr=feature(trivial_bounds)"] => verus_code! {
        // `<u8 as Tr>::A` cannot be normalized, so it has no layout
        pub trait Tr {
            type A;
        }

        #[allow(trivial_bounds)]
        pub fn f(x: Option<<u8 as Tr>::A>) where u8: Tr {}

        proof fn test() {
            assert(false); // FAILS
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file_with_options! {
    #[test] test_derived_layout_name_of_user_function ["vstd", "-V derive-layout"] => verus_code! {
        pub struct S { pub a: u64, pub b: u32 }

        // the names of the derived facts cannot be written in user code
        pub proof fn VERUS_derived_size_of_test_crate__S_0() {}

        pub proof fn VERUS_derived_align_of_test_crate__S_1() {}

        proof fn test() {
            assert(size_of::<S>() == 16);
        }
    } => Ok(())
}

test_verify_one_file_with_options! {
    #[test] test_derived_layout_user_pattern_type ["vstd", "-V derive-layout", "-Zcrate-attr=feature(pattern_types,pattern_type_macro)"] => verus_code! {
        // the bound of the pattern is computed from the width of `usize`, so the niche of the
        // pattern type, and the layout of an enclosing enum, depend on the width of `usize`
        #[verifier::external]
        pub const K: u8 = match core::mem::size_of::<usize>() {
            8 => 253,
            _ => 254,
        };

        #[verifier::external_body]
        pub struct P(core::pattern_type!(u8 is 0..=K));

        pub enum Opt<T> {
            N,
            S(T),
        }

        proof fn test(x: Opt<Opt<P>>) {
            assert(size_of::<Opt<Opt<P>>>() == 1); // FAILS
        }
    } => Err(err) => assert_one_fails(err)
}

const DERIVE: &[&str] = &["-V derive-layout"];
const NO_OPTIONS: &[&str] = &[];

fn verify_a_then_b(name: &str, a: (&[&str], &str), b: (&[&str], &str)) -> Result<TestErr, TestErr> {
    verify_crates_with_crate_options(
        name,
        vec![("a", None, a.0, a.1.to_string()), ("b", None, b.0, b.1.to_string())],
    )
}

// derived facts of an imported crate are used with the option
#[test]
fn test_derived_layout_imported_type() {
    let a = verus_code_str! { pub struct S { pub a: u64, pub b: u32 } };
    let b = verus_code_str! {
        use a::S;

        proof fn test() {
            assert(size_of::<S>() == 16);
            assert(size_of::<S>() == 8); // FAILS
        }
    };
    assert_one_fails(
        verify_a_then_b("derived_layout_imported", (DERIVE, a), (DERIVE, b)).unwrap_err(),
    );
}

// without the option, derived facts of an imported crate are not used
#[test]
fn test_derived_layout_imported_type_without_option() {
    // the crate `a` mentions `S`, so it exports facts about it
    let a = verus_code_str! {
        use vstd::prelude::*;

        pub struct S { pub a: u64, pub b: u32 }

        pub proof fn mention(s: S) {}
    };
    let b = verus_code_str! {
        use a::S;

        proof fn test() {
            assert(size_of::<S>() == 16); // FAILS
        }
    };
    assert_one_fails(
        verify_a_then_b("derived_layout_imported_no_option", (DERIVE, a), (NO_OPTIONS, b))
            .unwrap_err(),
    );
}

// a declaration in an imported crate also takes precedence over a derived fact
#[test]
fn test_derived_layout_imported_declared_layout_wins() {
    let a = verus_code_str! {
        pub struct S { pub a: u64, pub b: u32 }

        global layout S is size == 16;
    };
    let b = verus_code_str! {
        use a::S;

        proof fn test() {
            assert(align_of::<S>() == 8); // FAILS
        }
    };
    assert_one_fails(
        verify_a_then_b("derived_layout_imported_declared", (DERIVE, a), (DERIVE, b)).unwrap_err(),
    );
}

// a declaration in a downstream crate takes precedence over facts that an upstream crate derived
#[test]
fn test_derived_layout_declared_downstream() {
    let a = verus_code_str! {
        use vstd::prelude::*;

        pub struct S { pub a: u64, pub b: u32 }

        pub proof fn mention(s: S) {}
    };
    let b = verus_code_str! {
        use a::S;

        global layout S is size == 16;
    };
    let c = verus_code_str! {
        use a::S;

        proof fn test() {
            assert(align_of::<S>() == 8); // FAILS
        }
    };
    assert_one_fails(
        verify_crates_with_crate_options(
            "derived_layout_declared_downstream",
            vec![
                ("a", None, DERIVE, a.to_string()),
                ("b", None, DERIVE, b.to_string()),
                ("c", None, DERIVE, c.to_string()),
            ],
        )
        .unwrap_err(),
    );
}
