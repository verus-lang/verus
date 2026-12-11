#![feature(rustc_private)]
#[macro_use]
mod common;
use common::*;

const PRELUDE: &str = verus_code_str! {
    use vstd::prelude::*;
    use vstd::raw_ptr::PointsTo;

    struct X {
        u: u64,
    }

    struct Node {
        next: *mut u64,
        v: u64,
    }

    struct Node2 {
        next: *mut Node,
    }

    struct Pair {
        a: u64,
        b: u64,
    }
};

fn code(s: &str) -> String {
    PRELUDE.to_string() + s
}

// Basic tests

test_verify_one_file! {
    #[test] test_basic code(verus_code_str! {
        fn test(a: *mut u8, Tracked(m): Tracked<PointsTo<u8>>)
            requires m.is_init(), m.ptr() == a,
        {
            #[verifier::permission("a")]
            let tracked mut m = m;

            unsafe {
                *a = 20;
                let r = *a;
                assert(r == 20);
            }
        }

        fn test_copy(a: *mut u8, Tracked(m): Tracked<PointsTo<u8>>)
            requires m.is_init(), m.ptr() == a,
        {
            #[verifier::permission("a")]
            let tracked mut m = m;

            unsafe {
                let r = *a;
                let q = *a;
            }
        }

        fn test_copy_shared_perm(a: *mut u8, Tracked(m): Tracked<&PointsTo<u8>>)
            requires m.is_init(), m.ptr() == a,
        {
            #[verifier::permission("a")]
            let tracked m = m;

            unsafe {
                let r = *a;
                let q = *a;
            }
        }

        fn test_mut_ref(a: *mut X, Tracked(m): Tracked<PointsTo<X>>)
            requires m.is_init(), m.ptr() == a,
        {
            #[verifier::permission("a")]
            let tracked mut m = m;

            unsafe {
                let r = &mut *a;
                r.u = 30;
            }
        }

        fn test_mut_ref_perm_mut_ref(a: *mut X, Tracked(m): Tracked<&mut PointsTo<X>>)
            requires old(m).is_init(), old(m).ptr() == a,
        {
            #[verifier::permission("a")]
            let tracked m = m;

            unsafe {
                let r = &mut *a;
                r.u = 30;
                (*a).u = 31;
            }
        }

        fn test_shr_ref_while_borrowed_shr(a: *mut X, Tracked(m): Tracked<PointsTo<X>>)
            requires m.is_init(), m.ptr() == a,
        {
            #[verifier::permission("a")]
            let tracked mut m = m;

            let tracked m2 = &m;

            unsafe {
                let r = &*a; // this is fine, multiple shared refs are allowed
                let r2 = &(*a).u;
                let x = r.u;
            }

            let tracked z = m2;
        }

        fn test_array(a: [*mut u8; 20], Tracked(m): Tracked<PointsTo<u8>>)
            requires m.is_init(), m.ptr() == a[2],
        {
            #[verifier::permission("a[?]")]
            let tracked mut m = m;

            unsafe {
                *(a[2]) = 20;
                let r = *(a[2]);
                assert(r == 20);
            }
        }

        fn test_option(a: *mut u8, Tracked(m): Tracked<PointsTo<u8>>)
            requires m.is_init(), m.ptr() == a,
        {
            // Here, the permission "place" is a field accessor of m, `m->Some_0`
            #[verifier::permission("a")]
            let tracked mut m = Some(m);

            unsafe {
                *a = 20;
                let r = *a;
                assert(r == 20);
            }
        }

        fn test_field_assign(a: *mut Pair, Tracked(m): Tracked<PointsTo<Pair>>)
            requires m.is_init(), m.ptr() == a,
        {
            #[verifier::permission("a")]
            let tracked mut m = m;

            unsafe {
                (*a).a = 1;
                (*a).b = 2;
                (*a).a += 1;
                let x = (*a).a;
                assert(x == 2);
            }
        }
    }) => Ok(())
}

test_verify_one_file! {
    #[test] mode_local verus_code!{
        use vstd::prelude::*;
        use vstd::raw_ptr::*;
        struct X { }

        fn test(a: *mut X, Tracked(m): Tracked<PointsTo<X>>)
            requires m.is_init(), m.ptr() == a,
        {
            #[verifier::permission("a")]
            let ghost mut m = m;

            unsafe {
                let r = *a;
            }
        }
    } => Err(err) => assert_vir_error_msg(err, "the permission (`m`) used for this raw pointer operation must be a tracked place (local variable `m` is ghost mode)")
}

test_verify_one_file! {
    #[test] mode_local2 verus_code!{
        use vstd::prelude::*;
        use vstd::raw_ptr::*;
        struct X { }

        fn test(a: *mut X, Tracked(m): Tracked<PointsTo<X>>)
            requires m.is_init(), m.ptr() == a,
        {
            #[verifier::permission("a")]
            let ghost mut m = Some(m);

            unsafe {
                let r = *a;
            }
        }
    } => Err(err) => assert_vir_error_msg(err, "the permission (`m.0`) used for this raw pointer operation must be a tracked place (local variable `m` is ghost mode)")
}

test_verify_one_file! {
    #[test] mode_exec_points_to_ok verus_code!{
        use vstd::prelude::*;
        use vstd::raw_ptr::*;
        struct X { }

        fn test(a: *mut u64, m: Tracked<PointsTo<u64>>)
            requires m.is_init(), m.ptr() == a, m.value() == 1,
        {
            #[verifier::permission("a")]
            let mut m = m;

            unsafe {
                let r = *a;
                assert(r == 1);

                *a = 2;
                let q = *a;
                assert(q == 2);
            }
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] mode_exec_points_to_with_ghost_fail verus_code!{
        use vstd::prelude::*;
        use vstd::raw_ptr::*;
        struct X { }

        fn test(a: *mut u64, m: Ghost<PointsTo<u64>>)
            requires m.is_init(), m.ptr() == a, m.value() == 1,
        {
            #[verifier::permission("a")]
            let mut m = m;

            unsafe {
                let r = *a;
                assert(r == 1);

                *a = 2;
                let q = *a;
                assert(q == 1);
            }
        }
    } => Err(err) => assert_vir_error_msg(err, "place of type `Ghost<vstd::raw_ptr::PointsTo<u64>>` is not accepted for the `#[verifier::permission]` attribute")
}

test_verify_one_file! {
    #[test] type_match_fail verus_code!{
        use vstd::prelude::*;
        use vstd::raw_ptr::*;
        struct X { }

        fn test(a: *mut u32, m: Tracked<PointsTo<u64>>)
            requires m.is_init(), m.value() == 1,
        {
            #[verifier::permission("a")]
            let mut m = m;

            unsafe {
                let r = *a;
            }
        }
    } => Err(err) => assert_vir_error_msg(err, "permission is for type `u64`, expected `u32`")
}

test_verify_one_file! {
    #[test] read_init_fail verus_code!{
        use vstd::prelude::*;
        use vstd::raw_ptr::*;

        fn test(a: *mut u64, m: Tracked<PointsTo<u64>>)
            requires m.ptr() == a,
        {
            #[verifier::permission("a")]
            let mut m = m;

            unsafe {
                let r = *a;
            }
        }
    } => Err(err) => assert_vir_error_msg(err, "unable to prove the `PointsTo` is initialized")
}

test_verify_one_file! {
    #[test] write_init_fail verus_code!{
        use vstd::prelude::*;
        use vstd::raw_ptr::*;

        fn test(a: *mut u64, m: Tracked<PointsTo<u64>>)
            requires m.ptr() == a,
        {
            #[verifier::permission("a")]
            let mut m = m;

            unsafe {
                // TODO: I guess this would actually be ok since the type is Copy
                // which means there's no Drop
                *a = 1;
            }
        }
    } => Err(err) => assert_vir_error_msg(err, "unable to prove the `PointsTo` is initialized")
}

test_verify_one_file! {
    #[test] mut_ref_init_fail verus_code!{
        use vstd::prelude::*;
        use vstd::raw_ptr::*;

        fn test(a: *mut u64, m: Tracked<PointsTo<u64>>)
            requires m.ptr() == a,
        {
            #[verifier::permission("a")]
            let mut m = m;

            unsafe {
                let j = &mut *a;
            }
        }
    } => Err(err) => assert_vir_error_msg(err, "unable to prove the `PointsTo` is initialized")
}

test_verify_one_file! {
    #[test] shr_ref_init_fail verus_code!{
        use vstd::prelude::*;
        use vstd::raw_ptr::*;

        fn test(a: *mut u64, m: Tracked<PointsTo<u64>>)
            requires m.ptr() == a,
        {
            #[verifier::permission("a")]
            let mut m = m;

            unsafe {
                let j = &*a;
            }
        }
    } => Err(err) => assert_vir_error_msg(err, "unable to prove the `PointsTo` is initialized")
}

test_verify_one_file! {
    #[test] read_ptr_fail verus_code!{
        use vstd::prelude::*;
        use vstd::raw_ptr::*;

        fn test(a: *mut u64, m: Tracked<PointsTo<u64>>)
            requires m.is_init()
        {
            #[verifier::permission("a")]
            let mut m = m;

            unsafe {
                let r = *a;
            }
        }
    } => Err(err) => assert_vir_error_msg(err, "unable to prove the pointer agrees with the given `PointsTo`")
}

test_verify_one_file! {
    #[test] write_ptr_fail verus_code!{
        use vstd::prelude::*;
        use vstd::raw_ptr::*;

        fn test(a: *mut u64, m: Tracked<PointsTo<u64>>)
            requires m.is_init()
        {
            #[verifier::permission("a")]
            let mut m = m;

            unsafe {
                // TODO: I guess this would actually be ok since the type is Copy
                // which means there's no Drop
                *a = 1;
            }
        }
    } => Err(err) => assert_vir_error_msg(err, "unable to prove the pointer agrees with the given `PointsTo`")
}

test_verify_one_file! {
    #[test] mut_ref_ptr_fail verus_code!{
        use vstd::prelude::*;
        use vstd::raw_ptr::*;

        fn test(a: *mut u64, m: Tracked<PointsTo<u64>>)
            requires m.is_init()
        {
            #[verifier::permission("a")]
            let mut m = m;

            unsafe {
                let j = &mut *a;
            }
        }
    } => Err(err) => assert_vir_error_msg(err, "unable to prove the pointer agrees with the given `PointsTo`")
}

test_verify_one_file! {
    #[test] shr_ref_ptr_fail verus_code!{
        use vstd::prelude::*;
        use vstd::raw_ptr::*;

        fn test(a: *mut u64, m: Tracked<PointsTo<u64>>)
            requires m.is_init()
        {
            #[verifier::permission("a")]
            let mut m = m;

            unsafe {
                let j = &*a;
            }
        }
    } => Err(err) => assert_vir_error_msg(err, "unable to prove the pointer agrees with the given `PointsTo`")
}

test_verify_one_file_with_options! {
    #[test] mutability_test ["--no-lifetime"] => verus_code!{
        use vstd::prelude::*;
        use vstd::raw_ptr::*;

        struct X { u: u64 }

        fn test(a: *mut u64, m: PointsTo<u64>)
            requires m.is_init(), m.ptr() == a,
        {
            #[verifier::permission("a")]
            let m = m;

            unsafe {
                *a = 20;
            }
        }
    } => Err(err) => assert_vir_error_msg(err, "variable `m` is not marked mutable")
}

test_verify_one_file_with_options! {
    #[test] mutability_test2 ["--no-lifetime"] => verus_code!{
        use vstd::prelude::*;
        use vstd::raw_ptr::*;

        struct X { u: u64 }

        fn test(a: *mut &'static mut u64, m: PointsTo<&'static mut u64>)
            requires m.is_init(), m.ptr() == a,
        {
            #[verifier::permission("a")]
            let m = m;

            unsafe {
                **a = 20;
            }
        }
    } => Err(err) => assert_vir_error_msg(err, "variable `m` is not marked mutable")
}

test_verify_one_file! {
    #[test] closure_captures_ptr verus_code!{
        use vstd::prelude::*;
        use vstd::raw_ptr::*;

        struct X { u: u64 }

        fn test(a: *mut u64, m: Tracked<PointsTo<u64>>)
            requires m.is_init(), m.ptr() == a,
        {
            let mut a = a;
            let z = |m: Tracked<PointsTo<u64>>|
                requires m.is_init(), m.ptr() == a,
            {
                #[verifier::permission("a")]
                let mut m = m;
                unsafe { *a = 20; }
            };
            z(m);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] ptr_is_mode_spec verus_code!{
        use vstd::prelude::*;
        use vstd::raw_ptr::*;

        struct X { u: u64 }

        fn test(a: *mut u64, Tracked(m): Tracked<PointsTo<u64>>)
            requires m.is_init(), m.ptr() == a,
        {
            #[verifier::permission("a")]
            let tracked mut m = m;

            unsafe {
                let ghost a = a;
                *a = 5;
            }
        }
    } => Err(err) => assert_vir_error_msg(err, "cannot access spec-mode place in executable context")
}

test_verify_one_file! {
    #[test] ptr_is_mode_spec_with_proof_block verus_code!{
        use vstd::prelude::*;
        use vstd::raw_ptr::*;

        struct X { u: u64 }

        fn test(a: *mut u64, Tracked(m): Tracked<PointsTo<u64>>)
            requires m.is_init(), m.ptr() == a,
        {
            #[verifier::permission("a")]
            let tracked mut m = m;

            unsafe {
                let ghost a = a;
                proof { *a = 5; }
            }
        }
    } => Err(err) => assert_vir_error_msg(err, "to dereference a pointer, it must be exec mode")
}

test_verify_one_file! {
    #[test] ptr_is_mode_proof verus_code!{
        use vstd::prelude::*;
        use vstd::raw_ptr::*;

        struct X { u: u64 }

        fn test(a: *mut u64, Tracked(m): Tracked<PointsTo<u64>>)
            requires m.is_init(), m.ptr() == a,
        {
            #[verifier::permission("a")]
            let tracked mut m = m;

            unsafe {
                let tracked a = a;
                *a = 5;
            }
        }
    } => Err(err) => assert_vir_error_msg(err, "cannot access proof-mode place in executable context")
}

test_verify_one_file! {
    #[test] ptr_is_mode_proof_with_proof_block verus_code!{
        use vstd::prelude::*;
        use vstd::raw_ptr::*;

        struct X { u: u64 }

        fn test(a: *mut u64, Tracked(m): Tracked<PointsTo<u64>>)
            requires m.is_init(), m.ptr() == a,
        {
            #[verifier::permission("a")]
            let tracked mut m = m;

            unsafe {
                let tracked a = a;
                proof { *a = 5; }
            }
        }
    } => Err(err) => assert_vir_error_msg(err, "to dereference a pointer, it must be exec mode")
}

test_verify_one_file! {
    #[test] ptr_is_exec_proof_with_proof_block verus_code!{
        use vstd::prelude::*;
        use vstd::raw_ptr::*;

        struct X { u: u64 }

        fn test(a: *mut u64, Tracked(m): Tracked<PointsTo<u64>>)
            requires m.is_init(), m.ptr() == a,
        {
            #[verifier::permission("a")]
            let tracked mut m = m;

            unsafe {
                proof { *a = 5; }
            }
        }
    } => Err(err) => assert_vir_error_msg(err, "to dereference a pointer, it must be exec mode")
}

test_verify_one_file! {
    #[test] deref_slice_deref verus_code!{
        use vstd::prelude::*;
        use vstd::raw_ptr::*;

        fn test(
            a: *mut [*mut u64],
            m1: &mut Tracked<PointsTo<[*mut u64]>>,
            m2: &mut Tracked<PointsTo<u64>>,
        )
            requires
                m1.is_init(),
                m1.ptr() == a,
                points_to_contents(**m1).len() == 1,
                m2.is_init(),
                m2.ptr() == points_to_contents(**m1)@[0],
                m2.value() == 30,
        {
            #[verifier::permission("a")]
            let mut m1 = m1;

            #[verifier::permission("a[?]")]
            let mut m2 = m2;

            unsafe {
                let x = *(*a)[0];
                assert(x == 30);

                *(*a)[0] = 20;
                let y = *(*a)[0];
                assert(y == 20);

                let z = &*(*a)[0];
                assert(*z == 20);

                let k = &mut *(*a)[0];
                assert(*k == 20);
                *k = 100;

                let w = &*(*a)[0];
                assert(*w == 100);
            }
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] deref_slice_deref_bounds_check verus_code!{
        use vstd::prelude::*;
        use vstd::raw_ptr::*;

        fn test(
            a: *mut [*mut u64],
            m1: &mut Tracked<PointsTo<[*mut u64]>>,
            m2: &mut Tracked<PointsTo<u64>>,
        )
            requires
                m1.is_init(),
                m1.ptr() == a,
                points_to_contents(**m1).len() == 1,
                m2.is_init(),
                m2.ptr() == points_to_contents(**m1)@[0],
                m2.value() == 30,
        {
            #[verifier::permission("a")]
            let mut m1 = m1;

            #[verifier::permission("a[?]")]
            let mut m2 = m2;

            unsafe {
                let x = *(*a)[1]; // FAILS
            }
        }
    } => Err(err) => assert_fails(err, 1)
}

// Permissions used to look up a slice length are frozen until the end of the place expression
test_verify_one_file! {
    #[test] slice_len_lookup_freezes_permission verus_code!{
        use vstd::prelude::*;
        use vstd::raw_ptr::*;

        #[verifier::external_body]
        proof fn deinit<T: ?Sized>(tracked m: &mut PointsTo<T>)
            ensures final(m).ptr() == old(m).ptr(), !final(m).is_init(),
        { unimplemented!() }

        fn test(a: *mut [[u64; 2]], Tracked(m): Tracked<&mut PointsTo<[[u64; 2]]>>)
            requires
                old(m).is_init(),
                old(m).ptr() == a,
                points_to_contents(*old(m)).len() == 1,
        {
            #[verifier::permission("a")]
            let tracked m = m;

            unsafe {
                // The slice-length lookup for `(*a)[0]` checks that `m` is initialized,
                // but the second index expression uninitializes `m` before the read happens.
                let x = (*a)[0][{ proof { deinit(m); } 0 }];
            }
            assert(!m.is_init());
        }
    } => Err(err) => assert_vir_error_msg(err, "cannot modify this here: it may invalidate the slice-length lookup earlier in this place expression, which depends on the permission `*m`")
}

test_verify_one_file! {
    #[test] slice_len_lookup_freezes_permission_nested verus_code!{
        use vstd::prelude::*;
        use vstd::raw_ptr::*;

        #[verifier::external_body]
        proof fn deinit<T: ?Sized>(tracked m: &mut PointsTo<T>)
            ensures final(m).ptr() == old(m).ptr(), !final(m).is_init(),
        { unimplemented!() }

        fn test(
            a: *mut [*mut [u64]],
            Tracked(m1): Tracked<&mut PointsTo<[*mut [u64]]>>,
            Tracked(m2): Tracked<&mut PointsTo<[u64]>>,
        )
            requires
                old(m1).is_init(), old(m1).ptr() == a, points_to_contents(*old(m1)).len() == 1,
                old(m2).is_init(), old(m2).ptr() == points_to_contents(*old(m1))@[0],
                points_to_contents(*old(m2)).len() == 1,
        {
            #[verifier::permission("a")]
            let tracked m1 = m1;
            #[verifier::permission("a[?]")]
            let tracked m2 = m2;
            unsafe { let x = (*(*a)[0])[{ proof { deinit(m1); } 0 }]; }
        }
    } => Err(err) => assert_vir_error_msg(err, "cannot modify this here: it may invalidate the slice-length lookup earlier in this place expression, which depends on the permission `*m1`")
}

test_verify_one_file! {
    #[test] modify_permission_before_slice_len_lookup verus_code!{
        use vstd::prelude::*;
        use vstd::raw_ptr::*;

        #[verifier::external_body]
        proof fn deinit<T: ?Sized>(tracked m: &mut PointsTo<T>)
            ensures final(m).ptr() == old(m).ptr(), !final(m).is_init(),
        { unimplemented!() }

        fn test(a: *mut [[u64; 2]], Tracked(m): Tracked<&mut PointsTo<[[u64; 2]]>>)
            requires old(m).is_init(), old(m).ptr() == a, points_to_contents(*old(m)).len() == 1,
        {
            #[verifier::permission("a")]
            let tracked m = m;
            unsafe { let x = (*a)[{ proof { deinit(m); } 0 }][0]; } // FAILS
        }
    } => Err(err) => assert_fails(err, 1)
}

test_verify_one_file! {
    #[test] modify_permission_before_slice_len_lookup_nested verus_code!{
        use vstd::prelude::*;
        use vstd::raw_ptr::*;

        #[verifier::external_body]
        proof fn deinit<T: ?Sized>(tracked m: &mut PointsTo<T>)
            ensures final(m).ptr() == old(m).ptr(), !final(m).is_init(),
        { unimplemented!() }

        fn test(
            a: *mut [*mut [u64]],
            Tracked(m1): Tracked<&mut PointsTo<[*mut [u64]]>>,
            Tracked(m2): Tracked<&mut PointsTo<[u64]>>,
        )
            requires
                old(m1).is_init(), old(m1).ptr() == a, points_to_contents(*old(m1)).len() == 1,
                old(m2).is_init(), old(m2).ptr() == points_to_contents(*old(m1))@[0],
                points_to_contents(*old(m2)).len() == 1,
        {
            #[verifier::permission("a")]
            let tracked m1 = m1;
            #[verifier::permission("a[?]")]
            let tracked m2 = m2;
            unsafe { let x = (*(*a)[0])[{ proof { deinit(m2); } 0 }]; } // FAILS
        }
    } => Err(err) => assert_fails(err, 1)
}

test_verify_one_file! {
    #[test] array_index_does_not_freeze_permission verus_code!{
        use vstd::prelude::*;
        use vstd::raw_ptr::*;

        #[verifier::external_body]
        proof fn deinit<T: ?Sized>(tracked m: &mut PointsTo<T>)
            ensures final(m).ptr() == old(m).ptr(), !final(m).is_init(),
        { unimplemented!() }

        fn test(a: *mut [[u64; 2]; 1], Tracked(m): Tracked<&mut PointsTo<[[u64; 2]; 1]>>)
            requires old(m).is_init(), old(m).ptr() == a,
        {
            #[verifier::permission("a")]
            let tracked m = m;
            unsafe { let x = (*a)[0][{ proof { deinit(m); } 0 }]; } // FAILS
        }
    } => Err(err) => assert_fails(err, 1)
}

test_verify_one_file! {
    #[test] slice_len_lookup_allows_writing_contents verus_code!{
        use vstd::prelude::*;
        use vstd::raw_ptr::*;

        #[verifier::external_body]
        proof fn deinit<T: ?Sized>(tracked m: &mut PointsTo<T>)
            ensures final(m).ptr() == old(m).ptr(), !final(m).is_init(),
        { unimplemented!() }

        fn test(a: *mut [[u64; 2]], Tracked(m): Tracked<&mut PointsTo<[[u64; 2]]>>)
            requires old(m).is_init(), old(m).ptr() == a, points_to_contents(*old(m)).len() == 1,
        {
            #[verifier::permission("a")]
            let tracked m = m;
            unsafe {
                let x = (*a)[0][{ (*a)[0][1] = 5; 1 }];
                assert(x == 5);
            }
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] slice_len_lookup_freezes_box_in_permission verus_code!{
        use vstd::prelude::*;
        use vstd::raw_ptr::*;

        fn test(
            a: *mut Box<[[u64; 2]]>,
            b: Box<[[u64; 2]]>,
            Tracked(m): Tracked<&mut PointsTo<Box<[[u64; 2]]>>>,
        )
            requires
                old(m).is_init(), old(m).ptr() == a,
                points_to_contents(*old(m))@.len() == 1,
                b@.len() == 0,
        {
            #[verifier::permission("a")]
            let tracked m = m;
            unsafe {
                // The slice-length lookup for `(**a)[0]` reads the Box (in the permission contents);
                // the second index expression overwrites it with an empty slice
                let x = (**a)[0][{ *a = b; 0 }];
            }
        }
    } => Err(err) => assert_vir_error_msg(err, "cannot modify this here: it may invalidate the slice-length lookup earlier in this place expression, which depends on the permission `*m`")
}

test_verify_one_file! {
    #[test] slice_len_lookup_freezes_ref_in_permission verus_code!{
        use vstd::prelude::*;
        use vstd::raw_ptr::*;

        fn test<'b>(
            a: *mut &'b [[u64; 2]],
            b: &'b [[u64; 2]],
            Tracked(m): Tracked<&mut PointsTo<&'b [[u64; 2]]>>,
        )
            requires
                old(m).is_init(), old(m).ptr() == a,
                points_to_contents(*old(m))@.len() == 1,
                b@.len() == 0,
        {
            #[verifier::permission("a")]
            let tracked m = m;
            unsafe {
                let x = (**a)[0][{ *a = b; 0 }];
            }
        }
    } => Err(err) => assert_vir_error_msg(err, "cannot modify this here: it may invalidate the slice-length lookup earlier in this place expression, which depends on the permission `*m`")
}

test_verify_one_file! {
    #[test] slice_len_lookup_allows_writing_box_contents verus_code!{
        use vstd::prelude::*;
        use vstd::raw_ptr::*;

        fn test(
            a: *mut Box<[[u64; 2]]>,
            Tracked(m): Tracked<&mut PointsTo<Box<[[u64; 2]]>>>,
        )
            requires
                old(m).is_init(), old(m).ptr() == a,
                points_to_contents(*old(m))@.len() == 1,
        {
            #[verifier::permission("a")]
            let tracked m = m;
            unsafe {
                let x = (**a)[0][{ (**a)[0][1] = 5; 1 }];
                assert(x == 5);
            }
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] slice_len_lookup_freezes_union_variant verus_code!{
        use vstd::prelude::*;
        use vstd::raw_ptr::*;

        union U { s: *mut [[u64; 2]], t: u64 }
        struct S { u: U }

        fn test(
            a: *mut S,
            Tracked(m1): Tracked<&mut PointsTo<S>>,
            Tracked(m2): Tracked<&PointsTo<[[u64; 2]]>>,
        )
            requires
                old(m1).is_init(), old(m1).ptr() == a,
                is_variant(points_to_contents(*old(m1)).u, "s"),
                m2.is_init(), m2.ptr() == get_union_field::<U, *mut [[u64; 2]]>(points_to_contents(*old(m1)).u, "s"),
                points_to_contents(*m2)@.len() == 1,
        {
            #[verifier::permission("a")]
            let tracked m1 = m1;
            #[verifier::permission("a.u.s")]
            let tracked m2 = m2;
            unsafe {
                let x = (*(*a).u.s)[0][{ (*a).u.t = 7; 0 }];
            }
        }
    //} => Err(err) => assert_vir_error_msg(err, "cannot modify this here: it may invalidate the slice-length lookup earlier in this place expression, which depends on the permission `*m1`")
    } => Err(err) => assert_vir_error_msg(err, "to access this field, the union must be in the correct variant")
}

test_verify_one_file! {
    #[test] slice_len_lookup_allows_writing_disjoint_field verus_code!{
        use vstd::prelude::*;
        use vstd::raw_ptr::*;

        union U { s: *mut [[u64; 2]], t: u64 }
        struct S { u: U, other: u64 }

        fn test(
            a: *mut S,
            Tracked(m1): Tracked<&mut PointsTo<S>>,
            Tracked(m2): Tracked<&PointsTo<[[u64; 2]]>>,
        )
            requires
                old(m1).is_init(), old(m1).ptr() == a,
                is_variant(points_to_contents(*old(m1)).u, "s"),
                m2.is_init(), m2.ptr() == get_union_field::<U, *mut [[u64; 2]]>(points_to_contents(*old(m1)).u, "s"),
                points_to_contents(*m2)@.len() == 1,
        {
            #[verifier::permission("a")]
            let tracked m1 = m1;
            #[verifier::permission("a.u.s")]
            let tracked m2 = m2;
            unsafe {
                let x = (*(*a).u.s)[0][{ (*a).other = 7; 0 }];
            }
        }
    } => Ok(())
}

// Overwriting the physical pointer (not the permission) after the slice-length lookup:
// Rust's fake borrows for the bounds check reject this
test_verify_one_file! {
    #[test] slice_len_lookup_physical_pointer_frozen_by_rust verus_code!{
        use vstd::prelude::*;
        use vstd::raw_ptr::*;

        fn test(
            a: *mut Box<[[u64; 2]]>,
            b: *mut Box<[[u64; 2]]>,
            Tracked(m): Tracked<&mut PointsTo<Box<[[u64; 2]]>>>,
        )
            requires
                old(m).is_init(), old(m).ptr() == a,
                points_to_contents(*old(m))@.len() == 1,
        {
            let mut a = a;
            #[verifier::permission("a")]
            let tracked m = m;
            unsafe {
                let x = (**a)[0][{ a = b; 0 }];
            }
        }
    } => Err(err) => assert_rust_error_msg(err, "cannot assign `a` in indexing expression")
}

// Before the lookup, overwriting the pointer is allowed; the lookup then checks the new pointer
test_verify_one_file! {
    #[test] physical_pointer_overwritten_before_slice_len_lookup verus_code!{
        use vstd::prelude::*;
        use vstd::raw_ptr::*;

        fn test(
            a: *mut Box<[[u64; 2]]>,
            b: *mut Box<[[u64; 2]]>,
            Tracked(m): Tracked<&mut PointsTo<Box<[[u64; 2]]>>>,
        )
            requires
                old(m).is_init(), old(m).ptr() == a,
                points_to_contents(*old(m))@.len() == 1,
        {
            let mut a = a;
            #[verifier::permission("a")]
            let tracked m = m;
            unsafe {
                let x = (**a)[{ a = b; 0 }][0];
            }
        }
    } => Err(err) => assert_vir_error_msg(err, "possible memory safety violation: unable to prove the pointer agrees with the given `PointsTo`")
}

// If the pointer is stored in another permission's contents, Rust can't freeze it, so we do
test_verify_one_file! {
    #[test] slice_len_lookup_freezes_pointer_in_permission verus_code!{
        use vstd::prelude::*;
        use vstd::raw_ptr::*;

        struct Node { next: *mut [[u64; 2]] }

        fn test(
            a: *mut Node,
            c: *mut [[u64; 2]],
            Tracked(m1): Tracked<&mut PointsTo<Node>>,
            Tracked(m2): Tracked<&PointsTo<[[u64; 2]]>>,
        )
            requires
                old(m1).is_init(), old(m1).ptr() == a,
                m2.is_init(), m2.ptr() == points_to_contents(*old(m1)).next,
                points_to_contents(*m2)@.len() == 1,
        {
            #[verifier::permission("a")]
            let tracked m1 = m1;
            #[verifier::permission("a.next")]
            let tracked m2 = m2;
            unsafe {
                let x = (*(*a).next)[0][{ (*a).next = c; 0 }];
            }
        }
    } => Err(err) => assert_vir_error_msg(err, "cannot modify this here: it may invalidate the slice-length lookup earlier in this place expression, which depends on the permission `*m1`")
}

test_verify_one_file! {
    #[test] two_slice_len_lookups_freeze_inner_box verus_code!{
        use vstd::prelude::*;
        use vstd::raw_ptr::*;

        fn test(
            a: *mut [Box<[[u64; 2]]>],
            b: Box<[[u64; 2]]>,
            Tracked(m): Tracked<&mut PointsTo<[Box<[[u64; 2]]>]>>,
        )
            requires
                old(m).is_init(), old(m).ptr() == a,
                points_to_contents(*old(m))@.len() == 1,
                points_to_contents(*old(m))@[0]@.len() == 1,
                b@.len() == 0,
        {
            #[verifier::permission("a")]
            let tracked m = m;
            unsafe {
                // Two slice-length lookups (of `*a` and of `*(*a)[0]`);
                // the second one depends on the Box at `(*a)[0]`
                let x = (*a)[0][0][{ (*a)[0] = b; 0 }];
            }
        }
    } => Err(err) => assert_vir_error_msg(err, "cannot modify this here: it may invalidate the slice-length lookup earlier in this place expression, which depends on the permission `*m`")
}

test_verify_one_file! {
    #[test] two_slice_len_lookups_allow_writing_element verus_code!{
        use vstd::prelude::*;
        use vstd::raw_ptr::*;

        fn test(
            a: *mut [Box<[[u64; 2]]>],
            b: Box<[[u64; 2]]>,
            Tracked(m): Tracked<&mut PointsTo<[Box<[[u64; 2]]>]>>,
        )
            requires
                old(m).is_init(), old(m).ptr() == a,
                points_to_contents(*old(m))@.len() == 1,
                points_to_contents(*old(m))@[0]@.len() == 1,
                b@.len() == 0,
        {
            #[verifier::permission("a")]
            let tracked m = m;
            unsafe {
                // Two slice-length lookups (of `*a` and of `*(*a)[0]`);
                // the second one depends on the Box at `(*a)[0]`
                let x = (*a)[0][0][{ (*a)[0][0][1] = 5; 1 }];
                assert(x == 5);
            }
        }
    } => Ok(())
}

test_verify_one_file! {
    // A pointer stored in a permission is only frozen once its own slice-length lookup happens
    #[test] pointer_in_permission_overwritten_before_slice_len_lookup verus_code!{
        use vstd::prelude::*;
        use vstd::raw_ptr::*;

        fn test(
            a: *mut [*mut [u64]],
            c: *mut [u64],
            Tracked(m1): Tracked<&mut PointsTo<[*mut [u64]]>>,
            Tracked(m2): Tracked<&PointsTo<[u64]>>,
        )
            requires
                old(m1).is_init(),
                old(m1).ptr() == a,
                points_to_contents(*old(m1)).len() == 1,
                m2.is_init(),
                m2.ptr() == points_to_contents(*old(m1))@[0],
                points_to_contents(*m2).len() == 1,
        {
            #[verifier::permission("a")]
            let tracked m1 = m1;
            #[verifier::permission("a[?]")]
            let tracked m2 = m2;
            unsafe {
                // `(*a)[0]` is overwritten before the slice-length lookup of `*(*a)[0]`,
                // so it isn't frozen yet; the lookup then checks the new pointer against `m2`
                let x = (*(*a)[0])[{ (*a)[0] = c; 0 }]; // FAILS
            }
        }
    } => Err(err) => assert_vir_error_msg(err, "possible memory safety violation: unable to prove the pointer agrees with the given `PointsTo`")
}

test_verify_one_file! {
    // Same as above, but writing back the same pointer, so the lookup succeeds
    #[test] pointer_in_permission_overwritten_before_slice_len_lookup_same_ptr verus_code!{
        use vstd::prelude::*;
        use vstd::raw_ptr::*;

        fn test(
            a: *mut [*mut [u64]],
            c: *mut [u64],
            Tracked(m1): Tracked<&mut PointsTo<[*mut [u64]]>>,
            Tracked(m2): Tracked<&PointsTo<[u64]>>,
        )
            requires
                old(m1).is_init(),
                old(m1).ptr() == a,
                points_to_contents(*old(m1)).len() == 1,
                m2.is_init(),
                m2.ptr() == points_to_contents(*old(m1))@[0],
                points_to_contents(*m2).len() == 1,
                c == points_to_contents(*old(m1))@[0],
        {
            #[verifier::permission("a")]
            let tracked m1 = m1;
            #[verifier::permission("a[?]")]
            let tracked m2 = m2;
            unsafe {
                // `(*a)[0]` is overwritten before the slice-length lookup of `*(*a)[0]`,
                // so it isn't frozen yet; the lookup then checks the new pointer against `m2`
                let x = (*(*a)[0])[{ (*a)[0] = c; 0 }];
            }
        }
    } => Ok(())
}

// Matching on / struct-updating from a raw-pointer deref place is not supported

test_verify_one_file! {
    #[test] match_on_raw_deref_not_supported code(verus_code_str! {
        fn test(a: *mut Option<u64>, Tracked(m): Tracked<PointsTo<Option<u64>>>)
            requires m.is_init(), m.ptr() == a,
        {
            #[verifier::permission("a")]
            let tracked mut m = m;

            unsafe {
                match *a {
                    Some(x) => { }
                    None => { }
                }
            }
        }
    }) => Err(err) => assert_vir_error_msg(err, "Verus does not currently support matching on a place that dereferences a raw pointer")
}

test_verify_one_file! {
    #[test] match_on_raw_deref_field_not_supported code(verus_code_str! {
        fn test(a: *mut Pair, Tracked(m): Tracked<PointsTo<Pair>>)
            requires m.is_init(), m.ptr() == a,
        {
            #[verifier::permission("a")]
            let tracked mut m = m;

            unsafe {
                match (*a).a {
                    0 => { }
                    _ => { }
                }
            }
        }
    }) => Err(err) => assert_vir_error_msg(err, "Verus does not currently support matching on a place that dereferences a raw pointer")
}

test_verify_one_file! {
    #[test] if_let_on_raw_deref_not_supported code(verus_code_str! {
        fn test(a: *mut Option<u64>, Tracked(m): Tracked<PointsTo<Option<u64>>>)
            requires m.is_init(), m.ptr() == a,
        {
            #[verifier::permission("a")]
            let tracked mut m = m;

            unsafe {
                if let Some(x) = *a { }
            }
        }
    }) => Err(err) => assert_vir_error_msg(err, "Verus does not currently support matching on a place that dereferences a raw pointer")
}

test_verify_one_file! {
    #[test] let_destructure_raw_deref_not_supported code(verus_code_str! {
        fn test(a: *mut Pair, Tracked(m): Tracked<PointsTo<Pair>>)
            requires m.is_init(), m.ptr() == a,
        {
            #[verifier::permission("a")]
            let tracked mut m = m;

            unsafe {
                let Pair { a: x, b: y } = *a;
            }
        }
    }) => Err(err) => assert_vir_error_msg(err, "Verus does not currently support a `let` pattern on a place that dereferences a raw pointer")
}

test_verify_one_file! {
    #[test] let_ref_binding_raw_deref_not_supported code(verus_code_str! {
        fn test(a: *mut u64, Tracked(m): Tracked<PointsTo<u64>>)
            requires m.is_init(), m.ptr() == a,
        {
            #[verifier::permission("a")]
            let tracked mut m = m;

            unsafe {
                let ref x = *a;
            }
        }
    }) => Err(err) => assert_vir_error_msg(err, "Verus does not currently support a `let` pattern on a place that dereferences a raw pointer")
}

test_verify_one_file! {
    #[test] ctor_update_tail_raw_deref_not_supported code(verus_code_str! {
        fn test(a: *mut Pair, Tracked(m): Tracked<PointsTo<Pair>>)
            requires m.is_init(), m.ptr() == a,
        {
            #[verifier::permission("a")]
            let tracked mut m = m;

            unsafe {
                let p = Pair { a: 5, ..*a };
            }
        }
    }) => Err(err) => assert_vir_error_msg(err, "Verus does not currently support a struct update (`..`) from a place that dereferences a raw pointer")
}

test_verify_one_file! {
    #[test] ctor_update_tail_raw_deref_field_not_supported code(verus_code_str! {
        struct Outer {
            p: Pair,
        }

        fn test(a: *mut Outer, Tracked(m): Tracked<PointsTo<Outer>>)
            requires m.is_init(), m.ptr() == a,
        {
            #[verifier::permission("a")]
            let tracked mut m = m;

            unsafe {
                let p = Pair { a: 5, ..(*a).p };
            }
        }
    }) => Err(err) => assert_vir_error_msg(err, "Verus does not currently support a struct update (`..`) from a place that dereferences a raw pointer")
}

test_verify_one_file! {
    #[test] permission_attr_nontrivial_pattern code(verus_code_str! {
        fn test(a: *mut u8) {
            #[verifier::permission("a")]
            let (x, y) = (1u8, 2u8);
        }
    }) => Err(err) => assert_vir_error_msg(err, "the `#[verifier::permission]` attribute cannot apply to let-decl with nontrivial patterns")
}

test_verify_one_file! {
    #[test] permission_attr_nontrivial_pattern_tracked code(verus_code_str! {
        fn test(a: *mut u8, Tracked(m): Tracked<PointsTo<u8>>, Tracked(n): Tracked<PointsTo<u8>>) {
            #[verifier::permission("a")]
            let tracked (m, n) = (m, n);
        }
    }) => Err(err) => assert_vir_error_msg(err, "the `#[verifier::permission]` attribute cannot apply to let-decl with nontrivial patterns")
}

test_verify_one_file! {
    #[test] permission_attr_nontrivial_pattern_ghost code(verus_code_str! {
        fn test(a: *mut u8) {
            #[verifier::permission("a")]
            let ghost (x, y) = (1u8, 2u8);
        }
    }) => Err(err) => assert_vir_error_msg(err, "the `#[verifier::permission]` attribute cannot apply to let-decl with nontrivial patterns")
}

test_verify_one_file! {
    #[test] permission_attr_tracked_wrapper_pattern code(verus_code_str! {
        fn test(a: *mut u8, m: Tracked<PointsTo<u8>>) {
            #[verifier::permission("a")]
            let Tracked(m) = m;
        }
    }) => Err(err) => assert_vir_error_msg(err, "the `#[verifier::permission]` attribute cannot apply to let-decl with nontrivial patterns")
}

// Raw-pointer derefs can't be mutated or mutably borrowed from ghost code, even when the
// pointee type is a ZST or tracked-only (the cases `ok_to_assign_exec_place_in_erased_code`
// would accept): the raw deref itself is rejected first.

test_verify_one_file! {
    #[test] proof_assign_raw_deref_exec_typ code(verus_code_str! {
        tracked struct TS { }

        struct GhostPair {
            a: u64,
            g: Ghost<u64>,
        }

        fn test(a: *mut u64, Tracked(m): Tracked<PointsTo<u64>>, Tracked(t): Tracked<u64>)
            requires m.is_init(), m.ptr() == a,
        {
            #[verifier::permission("a")]
            let tracked mut m = m;
            let tracked mut t = t;
            unsafe {
                proof { *a = t; }
            }
        }
    }) => Err(err) => assert_vir_error_msg(err, "to dereference a pointer, it must be exec mode")
}

test_verify_one_file! {
    #[test] proof_assign_raw_deref_zst code(verus_code_str! {
        tracked struct TS { }

        struct GhostPair {
            a: u64,
            g: Ghost<u64>,
        }

        fn test(a: *mut Ghost<u64>, Tracked(m): Tracked<PointsTo<Ghost<u64>>>, Tracked(t): Tracked<Ghost<u64>>)
            requires m.is_init(), m.ptr() == a,
        {
            #[verifier::permission("a")]
            let tracked mut m = m;
            let tracked mut t = t;
            unsafe {
                proof { *a = t; }
            }
        }
    }) => Err(err) => assert_vir_error_msg(err, "to dereference a pointer, it must be exec mode")
}

test_verify_one_file! {
    #[test] proof_assign_raw_deref_tracked_typ code(verus_code_str! {
        tracked struct TS { }

        struct GhostPair {
            a: u64,
            g: Ghost<u64>,
        }

        fn test(a: *mut TS, Tracked(m): Tracked<PointsTo<TS>>, Tracked(t): Tracked<TS>)
            requires m.is_init(), m.ptr() == a,
        {
            #[verifier::permission("a")]
            let tracked mut m = m;
            let tracked mut t = t;
            unsafe {
                proof { *a = t; }
            }
        }
    }) => Err(err) => assert_vir_error_msg(err, "to dereference a pointer, it must be exec mode")
}

test_verify_one_file! {
    #[test] proof_assign_raw_deref_field_zst code(verus_code_str! {
        tracked struct TS { }

        struct GhostPair {
            a: u64,
            g: Ghost<u64>,
        }

        fn test(a: *mut GhostPair, Tracked(m): Tracked<PointsTo<GhostPair>>, Tracked(t): Tracked<Ghost<u64>>)
            requires m.is_init(), m.ptr() == a,
        {
            #[verifier::permission("a")]
            let tracked mut m = m;
            let tracked mut t = t;
            unsafe {
                proof { (*a).g = Ghost(5); }
            }
        }
    }) => Err(err) => assert_vir_error_msg(err, "to dereference a pointer, it must be exec mode")
}

test_verify_one_file! {
    #[test] tracked_swap_raw_deref_exec_typ code(verus_code_str! {
        tracked struct TS { }

        struct GhostPair {
            a: u64,
            g: Ghost<u64>,
        }

        fn test(a: *mut u64, Tracked(m): Tracked<PointsTo<u64>>, Tracked(t): Tracked<u64>)
            requires m.is_init(), m.ptr() == a,
        {
            #[verifier::permission("a")]
            let tracked mut m = m;
            let tracked mut t = t;
            unsafe {
                proof { vstd::modes::tracked_swap(&mut *a, &mut t); }
            }
        }
    }) => Err(err) => assert_vir_error_msg(err, "to dereference a pointer, it must be exec mode")
}

test_verify_one_file! {
    #[test] tracked_swap_raw_deref_zst code(verus_code_str! {
        tracked struct TS { }

        struct GhostPair {
            a: u64,
            g: Ghost<u64>,
        }

        fn test(a: *mut Ghost<u64>, Tracked(m): Tracked<PointsTo<Ghost<u64>>>, Tracked(t): Tracked<Ghost<u64>>)
            requires m.is_init(), m.ptr() == a,
        {
            #[verifier::permission("a")]
            let tracked mut m = m;
            let tracked mut t = t;
            unsafe {
                proof { vstd::modes::tracked_swap(&mut *a, &mut t); }
            }
        }
    }) => Err(err) => assert_vir_error_msg(err, "to dereference a pointer, it must be exec mode")
}

test_verify_one_file! {
    #[test] tracked_swap_raw_deref_tracked_typ code(verus_code_str! {
        tracked struct TS { }

        struct GhostPair {
            a: u64,
            g: Ghost<u64>,
        }

        fn test(a: *mut TS, Tracked(m): Tracked<PointsTo<TS>>, Tracked(t): Tracked<TS>)
            requires m.is_init(), m.ptr() == a,
        {
            #[verifier::permission("a")]
            let tracked mut m = m;
            let tracked mut t = t;
            unsafe {
                proof { vstd::modes::tracked_swap(&mut *a, &mut t); }
            }
        }
    }) => Err(err) => assert_vir_error_msg(err, "to dereference a pointer, it must be exec mode")
}

test_verify_one_file! {
    #[test] tracked_mut_borrow_raw_deref_exec_typ code(verus_code_str! {
        tracked struct TS { }

        struct GhostPair {
            a: u64,
            g: Ghost<u64>,
        }

        fn test(a: *mut u64, Tracked(m): Tracked<PointsTo<u64>>, Tracked(t): Tracked<u64>)
            requires m.is_init(), m.ptr() == a,
        {
            #[verifier::permission("a")]
            let tracked mut m = m;
            let tracked mut t = t;
            unsafe {
                let tracked r = &mut *a;
            }
        }
    }) => Err(err) => assert_vir_error_msg(err, "to dereference a pointer, it must be exec mode")
}

test_verify_one_file! {
    #[test] tracked_mut_borrow_raw_deref_tracked_typ code(verus_code_str! {
        tracked struct TS { }

        struct GhostPair {
            a: u64,
            g: Ghost<u64>,
        }

        fn test(a: *mut TS, Tracked(m): Tracked<PointsTo<TS>>, Tracked(t): Tracked<TS>)
            requires m.is_init(), m.ptr() == a,
        {
            #[verifier::permission("a")]
            let tracked mut m = m;
            let tracked mut t = t;
            unsafe {
                let tracked r = &mut *a;
            }
        }
    }) => Err(err) => assert_vir_error_msg(err, "to dereference a pointer, it must be exec mode")
}
