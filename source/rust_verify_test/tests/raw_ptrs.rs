#![feature(rustc_private)]
#[macro_use]
mod common;
use common::*;

test_verify_one_file! {
    #[test] basics verus_code! {
        use vstd::prelude::*;
        use vstd::raw_ptr::*;

        fn test_mut_const_casts(x: *mut u8) {
            let y = x as *const u8;
            let z = y as *const u8;
            assert(z == x);
            assert(z == y);
        }

        fn test_addr_doesnt_imply_eq(x: *mut u8, y: *mut u8) {
            assume(x@.addr == y@.addr);
            assert(x == y); // FAILS
        }

        fn test_view_does_imply_eq(x: *mut u8, y: *mut u8) {
            assume(x@ == y@);
            assert(x == y);
        }

        fn test_view_does_imply_eq_const(x: *const u8, y: *const u8) {
            assume(x@ == y@);
            assert(x == y);
        }

        fn test_null() {
            let x: *const u8 = core::ptr::null();
            let y: *mut u8 = core::ptr::null_mut();
            assert(x == y);
            assert(x@.addr == 0);
        }

        fn test_manipulating(x: *mut u8, Tracked(pt): Tracked<PointsTo<u8>>) {
            let tracked mut pt = pt;

            assume(x == pt.ptr());
            assume(pt.wf());
            assume(pt.is_empty());

            ptr_mut_write(x, Tracked(&mut pt), 20);

            assert(x == pt.ptr());
            assert(pt.is_valid());
            assert(pt.value() == 20);

            let val = ptr_ref(x, Tracked(&pt));

            assert(val == 20);

            let val = ptr_mut_read(x, Tracked(&mut pt));

            assert(val == 20);
            assert(x == pt.ptr());
            assert(pt.is_empty());
        }

        fn test_manipulating2(x: *mut u8, Tracked(pt): Tracked<PointsTo<u8>>) {
            let tracked mut pt = pt;

            assume(x == pt.ptr());
            assume(pt.wf());
            assume(pt.is_empty());

            ptr_mut_write(x, Tracked(&mut pt), 20);

            assert(x == pt.ptr());
            assert(pt.is_valid());
            assert(pt.value() == 20);

            let val = ptr_ref(x, Tracked(&pt));

            assert(val == 20);

            let val = ptr_mut_read(x, Tracked(&mut pt));

            assert(val == 20);
            assert(x == pt.ptr());
            assert(pt.is_empty());

            assert(false); // FAILS
        }

        fn test_ptr_mut_write_different(x: *mut u8, Tracked(pt): Tracked<PointsTo<u8>>) {
            let tracked mut pt = pt;
            assume(pt.wf());
            assume(pt.is_empty());
            ptr_mut_write(x, Tracked(&mut pt), 20); // FAILS
        }

        fn test_ptr_mut_read_different(x: *mut u8, Tracked(pt): Tracked<PointsTo<u8>>) {
            let tracked mut pt = pt;
            assume(pt.wf());
            assume(pt.is_valid());
            let _ = ptr_mut_read(x, Tracked(&mut pt)); // FAILS
        }

        fn test_ptr_ref_different(x: *mut u8, Tracked(pt): Tracked<PointsTo<u8>>) {
            assume(pt.wf());
            assume(pt.is_valid());
            let _ = ptr_ref(x, Tracked(&pt)); // FAILS
        }

        fn test_ptr_mut_read_uninit(x: *mut u8, Tracked(pt): Tracked<PointsTo<u8>>) {
            let tracked mut pt = pt;
            assume(pt.wf());
            assume(pt.ptr() == x);
            let _ = ptr_mut_read(x, Tracked(&mut pt)); // FAILS
        }

        fn test_ptr_ref_uninit(x: *mut u8, Tracked(pt): Tracked<PointsTo<u8>>) {
            assume(pt.wf());
            assume(pt.ptr() == x);
            let _ = ptr_ref(x, Tracked(&pt)); // FAILS
        }

        fn cast_test(x: *mut u8) {
            let y = x as *mut u16;
            assert(y@.addr == x@.addr);
            assert(y@.provenance == x@.provenance);
            assert(y@.metadata == ());
        }

        fn cast_test2(x: *mut [u8]) {
            let y = x as *mut u16;
            assert(y@.addr == x@.addr);
            assert(y@.provenance == x@.provenance);
            assert(y@.metadata == ());
        }

        fn cast_test3(x: *mut [u64; 16]) {
            let y = x as *mut [u64];
            assert(y@.addr == x@.addr);
            assert(y@.provenance == x@.provenance);
            assert(y@.metadata == 16);
        }

        proof fn cast_proof_test(x: *mut u8) {
            let y = x as *mut u16;
            assert(y@.addr == x@.addr);
            assert(y@.provenance == x@.provenance);
            assert(y@.metadata == ());
        }

        proof fn cast_proof_test2(x: *mut [u8]) {
            let y = x as *mut u16;
            assert(y@.addr == x@.addr);
            assert(y@.provenance == x@.provenance);
            assert(y@.metadata == ());
        }

        proof fn cast_proof_test3(x: *mut [u64; 16]) {
            let y = x as *mut [u64];
            assert(y@.addr == x@.addr);
            assert(y@.provenance == x@.provenance);
            assert(y@.metadata == 16);
        }

        fn test_strict_provenance(a: *mut u64) {
            let ad = a.addr();
            assert(ad == a@.addr);

            let b = a.with_addr(7);
            assert(b@.addr == 7);
            assert(b@.provenance == a@.provenance);
            assert(b@.metadata == a@.metadata);

            assert(a == b); // FAILS
        }

        fn test_strict_provenance_const(a: *const u64) {
            let ad = a.addr();
            assert(ad == a@.addr);

            let b = a.with_addr(7);
            assert(b@.addr == 7);
            assert(b@.provenance == a@.provenance);
            assert(b@.metadata == a@.metadata);
        }

        fn test_extensionality_sized<T>(a: *const T, b: *const T) {
            assume(a.addr() == b.addr() && a@.provenance == b@.provenance && a@.is_real == b@.is_real);
            assert(a == b);
        }

        fn test_extensionality_unsized<T: ?Sized>(a: *const T, b: *const T) {
            assume(a.addr() == b.addr() && a@.provenance == b@.provenance && a@.is_real == b@.is_real);
            assert(a == b); // FAILS
        }

    } => Err(err) => assert_fails(err, 9)
}

test_verify_one_file! {
    #[test] pointer_cast_to_ints verus_code! {
        use vstd::prelude::*;
        use vstd::raw_ptr::*;

        proof fn test<T>(x: *mut T) {
            assert(x@.addr == x as int);
            assert(x@.addr == x as nat);
            assert(x@.addr == x as usize);
            assert(x@.addr as u16 == x as u16);
        }

        proof fn test_fails<T>(x: *mut T) {
            assert(x@.addr == x as u16); // FAILS
        }

        proof fn test_fails2<T>(x: *mut T) {
            assert(x@.addr == x as isize); // FAILS
        }

        fn exec_test<T>(x: *mut T) {
            let x1 = x as usize;
            assert(x@.addr == x1);

            let x2 = x as u16;
            assert(x@.addr as u16 == x2);
        }

        fn exec_test_fails<T>(x: *mut T) {
            let x1 = x as u16;
            assert(x@.addr == x1); // FAILS
        }

        fn exec_test_fails2<T>(x: *mut T) {
            let x1 = x as isize;
            assert(x@.addr == x1); // FAILS
        }
    } => Err(err) => assert_fails(err, 4)
}

test_verify_one_file! {
    #[test] pointer_cast_slice_and_str verus_code! {
        use vstd::prelude::*;

        fn test1(a: *mut [u8]) {
            let b = a as *mut [u16];
            assert(a@.addr == b@.addr);
            assert(a@.provenance == b@.provenance);
            assert(a@.metadata == b@.metadata);
        }

        fn test2(a: *const [u8]) {
            let b = a as *const [u16];
            assert(a@.addr == b@.addr);
            assert(a@.provenance == b@.provenance);
            assert(a@.metadata == b@.metadata);
        }

        fn test3(a: *const [u8]) {
            let b = a as *const str;
            assert(a@.addr == b@.addr);
            assert(a@.provenance == b@.provenance);
            assert(a@.metadata == b@.metadata);
        }

        fn test4(a: *const str) {
            let b = a as *const [u8];
            assert(a@.addr == b@.addr);
            assert(a@.provenance == b@.provenance);
            assert(a@.metadata == b@.metadata);
        }

        fn test5(a: *const [u16]) {
            let b = a as *const str;
            assert(a@.addr == b@.addr);
            assert(a@.provenance == b@.provenance);
            assert(a@.metadata == b@.metadata);
        }

        fn test6(a: *const str) {
            let b = a as *const [u16];
            assert(a@.addr == b@.addr);
            assert(a@.provenance == b@.provenance);
            assert(a@.metadata == b@.metadata);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] pointer_exec_eq_is_not_spec_eq verus_code! {
        use vstd::prelude::*;
        fn test_const_eq(x: *const u8, y: *const u8) {
            if x == y {
                assert(x == y); // FAILS
            }
        }

        fn test_mut_eq(x: *mut u8, y: *mut u8) {
            if x == y {
                assert(x == y); // FAILS
            }
        }
    } => Err(err) => assert_fails(err, 2)
}

test_verify_one_file! {
    #[test] points_to_move_error verus_code! {
        use vstd::prelude::*;
        use vstd::raw_ptr::*;

        fn test(Tracked(pt): Tracked<PointsTo<u8>>) {
        }

        fn test2(Tracked(pt): Tracked<PointsTo<u8>>) {
            test(Tracked(pt));
            test(Tracked(pt));
        }
    } => Err(err) => assert_rust_error_msg(err, "use of moved value: `pt`")
}

test_verify_one_file! {
    #[test] ptr_ref_lifetime_error verus_code! {
        use vstd::prelude::*;
        use vstd::raw_ptr::*;

        fn test(Tracked(pt): Tracked<PointsTo<u8>>) {
        }

        fn test2(x: *mut u8, Tracked(pt): Tracked<PointsTo<u8>>) {
            assume(pt.wf());
            assume(pt.is_valid());
            assume(pt.ptr() == x);
            let y = ptr_ref(x, Tracked(&pt));

            test(Tracked(pt));

            let z = *y;
        }
    } => Err(err) => assert_rust_error_msg(err, "cannot move out of `pt` because it is borrowed")
}

test_verify_one_file! {
    #[test] compare_const_mut_pointers verus_code! {
        use vstd::prelude::*;

        pub assume_specification<T: core::marker::PointeeSized>[ <*const T as core::cmp::PartialOrd>::lt ] (
            p: &*const T,
            q: &*const T,
        ) -> (result: bool)
        ensures
            result == ((*p as usize) < (*q as usize)),
        ;

        fn compare_pointers(p1: *const u32, p2: *mut u32) -> (result: bool)
            ensures result == ((p1 as usize) < (p2 as *const u32 as usize)),
        {
            p1 < p2
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] not_supported_int_to_ptr_cast verus_code! {
        fn test(x: usize) {
            let y = x as *mut u8;
        }
    } => Err(err) => assert_vir_error_msg(err, "Verus does not currently support this cast")
}

test_verify_one_file! {
    #[test] raw_borrow_outside_verified_code code! {
        use vstd::prelude::*;

        fn raw_borrow(n: &u64) -> impl Sized {
            let _x = &raw const n;
            42
        }
    } => Ok(())
}

test_verify_one_file! {
    // Ensure that diagnostic is emitted rather than an internal error
    #[test] raw_borrow_not_supported_in_verified_code verus_code! {
        use vstd::prelude::*;

        fn raw_borrow(n: &u64) -> impl Sized {
            let _x = &raw const n;
            42
        }
    } => Err(err) => assert_vir_error_msg(err, "raw borrows")
}

test_verify_one_file! {
    #[test] not_supported_deref_ptr verus_code! {
        pub fn run(x: *mut u8) {
            unsafe { let y = *x; }
        }
    } => Err(err) => assert_vir_error_msg(err, "Verus does not currently support dereferencing a raw pointer")
}

test_verify_one_file! {
    #[test] allocate_in_bounds verus_code! {
        use vstd::raw_ptr::*;
        use vstd::layout::layout_for_type_is_valid;

        global layout u32 is size == 4, align == 4;

        fn f() {
            layout_for_type_is_valid::<u32>();

            let (block_ptr, Tracked(token)) = allocate(8, 4);

            let b1_ptr = block_ptr as *mut u32;
            let b2_ptr = block_ptr.with_addr(block_ptr.addr() + 4) as *mut u32;

            let tracked (token1, token2) = token.split(4);
            let tracked mut token1 = PointsTo::<u32>::from_untyped(token1, ());
            let tracked mut token2 = PointsTo::<u32>::from_untyped(token2, ());

            ptr_mut_write(b1_ptr, Tracked(&mut token1), 9);
            ptr_mut_write(b2_ptr, Tracked(&mut token2), 14);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] ptr_ref_lifetime verus_code! {
        use vstd::prelude::*;
        use vstd::raw_ptr::*;
        use vstd::shadow_data::*;

        fn derive_false(p: *mut u32, Tracked(pt): Tracked<PointsTo<u32>>)
            requires
                pt.ptr() == p,
                pt.is_valid(),
                pt.wf(),
        {
            broadcast use group_shadow_data_axioms;

            let tracked mut pt = pt;
            let alias: &'static u32 = ptr_ref(p, Tracked(&pt));
            // Cast `alias` back to a `(*mut u32, Tracked<&u32>)` and extract the permission
            let alias_ref: Tracked<&u32> = pair_1_with_shadow(cast_ref_to_ptr(alias));
            proof {
                let tracked r: &u32 = untracked_with_shadow(alias_ref);
                // Convert the `tracked &u32` permission to a second `&PointsTo<u32>` permission
                let tracked alias_pt: &'static PointsTo<u32> = shr_ref_points_to(r);
                pt.is_disjoint(alias_pt);
            }
            assert(false);
        }
    } => Err(err) => assert_rust_error_msgs(err, &[
        "`pt` does not live long enough",
        "cannot borrow `pt` as mutable because it is also borrowed as immutable",
    ])
}
