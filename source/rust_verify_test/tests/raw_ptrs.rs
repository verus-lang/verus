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
            assume(pt.is_uninit());

            ptr_mut_write(x, Tracked(&mut pt), 20);

            assert(x == pt.ptr());
            assert(pt.is_init());
            assert(pt.value() == 20);

            let val = ptr_ref(x, Tracked(&pt));

            assert(val == 20);

            let val = ptr_mut_read(x, Tracked(&mut pt));

            assert(val == 20);
            assert(x == pt.ptr());
            assert(pt.is_uninit());
        }

        fn test_manipulating2(x: *mut u8, Tracked(pt): Tracked<PointsTo<u8>>) {
            let tracked mut pt = pt;

            assume(x == pt.ptr());
            assume(pt.is_uninit());

            ptr_mut_write(x, Tracked(&mut pt), 20);

            assert(x == pt.ptr());
            assert(pt.is_init());
            assert(pt.value() == 20);

            let val = ptr_ref(x, Tracked(&pt));

            assert(val == 20);

            let val = ptr_mut_read(x, Tracked(&mut pt));

            assert(val == 20);
            assert(x == pt.ptr());
            assert(pt.is_uninit());

            assert(false); // FAILS
        }

        fn test_ptr_mut_write_different(x: *mut u8, Tracked(pt): Tracked<PointsTo<u8>>) {
            let tracked mut pt = pt;
            assume(pt.is_uninit());
            ptr_mut_write(x, Tracked(&mut pt), 20); // FAILS
        }

        fn test_ptr_mut_read_different(x: *mut u8, Tracked(pt): Tracked<PointsTo<u8>>) {
            let tracked mut pt = pt;
            assume(pt.is_init());
            let _ = ptr_mut_read(x, Tracked(&mut pt)); // FAILS
        }

        fn test_ptr_ref_different(x: *mut u8, Tracked(pt): Tracked<PointsTo<u8>>) {
            assume(pt.is_init());
            let _ = ptr_ref(x, Tracked(&pt)); // FAILS
        }

        fn test_ptr_mut_read_uninit(x: *mut u8, Tracked(pt): Tracked<PointsTo<u8>>) {
            let tracked mut pt = pt;
            assume(pt.ptr() == x);
            let _ = ptr_mut_read(x, Tracked(&mut pt)); // FAILS
        }

        fn test_ptr_ref_uninit(x: *mut u8, Tracked(pt): Tracked<PointsTo<u8>>) {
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
            assume(a.addr() == b.addr() && a@.provenance == b@.provenance);
            assert(a == b);
        }

        fn test_extensionality_unsized<T: ?Sized>(a: *const T, b: *const T) {
            assume(a.addr() == b.addr() && a@.provenance == b@.provenance);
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
            assume(pt.is_init());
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
        use vstd::prelude::Set;

        global layout u32 is size == 4, align == 4;

        fn f() {
            layout_for_type_is_valid::<u32>();

            let (block_ptr, Tracked(token), Tracked(dealloc)) = allocate(8, 4);

            let b1_ptr = block_ptr as *mut u32;
            let b2_ptr = block_ptr.with_addr(block_ptr.addr() + 4) as *mut u32;

            let tracked (token1, token2) = token.split(Set::range(block_ptr.addr() as int, (block_ptr.addr() + 4) as int));
            let tracked mut token1 = token1.into_typed::<u32>(b1_ptr as usize);
            let tracked mut token2 = token2.into_typed::<u32>(b2_ptr as usize);

            ptr_mut_write(b1_ptr, Tracked(&mut token1), 9);
            ptr_mut_write(b2_ptr, Tracked(&mut token2), 14);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] ptr_ref2_lifetime verus_code! {
        use vstd::prelude::*;
        use vstd::raw_ptr::*;

        fn derive_false(p: *mut u32, Tracked(pt): Tracked<PointsTo<u32>>)
            requires
                pt.ptr() == p,
                pt.is_init(),
        {
            let tracked mut pt = pt;
            let sr: SharedReference<'static, u32> = ptr_ref2(p, Tracked(&pt));
            let tracked alias: &'static PointsTo<u32> = sr.points_to();
            proof {
                pt.is_disjoint(alias);
            }
            assert(false);
        }
    } => Err(err) => assert_rust_error_msgs(err, &[
        "`pt` does not live long enough",
        "cannot borrow `pt` as mutable because it is also borrowed as immutable",
    ])
}

// Verified code does not hand a raw pointer to code that Verus does not verify, unless that code
// takes a permission or claims `#[verifier::writes_no_tracked_memory]` (mir_handover.rs)

const WRITES_THROUGH: &str = "write through the pointer into memory whose contents verified code tracks through a permission";

const HANDOVER: &str = "that code could write through the pointer into memory whose contents verified code tracks through a permission";

/// The findings are on the source lines that contain `snippets`: each finding is on a line with one
/// of them, and each of them is on a line with a finding
fn assert_handover_at(err: TestErr, snippets: &[&str]) {
    let mut lines: Vec<String> = vec![];
    for e in err.errors.iter() {
        assert!(e.message.contains(WRITES_THROUGH), "{}", e.message);
        let text =
            relevant_error_span(&e.spans).text.iter().map(|l| l.text.clone()).collect::<String>();
        lines.push(text);
    }
    for l in lines.iter() {
        assert!(snippets.iter().any(|s| l.contains(s)), "unexpected finding on `{}`", l);
    }
    for s in snippets {
        assert!(lines.iter().any(|l| l.contains(s)), "no finding on `{}`: {:?}", s, lines);
    }
}

test_verify_one_file! {
    // `write_through` writes 7 through `p`, whose `PointsTo` says 5
    #[test] raw_ptr_handover_write_through verus_code! {
        use vstd::prelude::*;
        use vstd::raw_ptr::*;
        #[verifier::external_body]
        fn write_through(p: *mut u8) { unsafe { *p = 7; } }
        fn test() {
            broadcast use vstd::layout::group_layout_axioms, vstd::layout::layout_of_primitives, vstd::layout::align_of_u8;
            assert(vstd::layout::size_of::<u8>() == 1);
            assert(vstd::layout::align_of::<u8>() == 1);
            let (p, Tracked(raw), Tracked(dealloc)) = allocate(1, 1);
            let tracked mut perm: PointsTo<u8> = raw.into_typed::<u8>(p.addr());
            let p: *mut u8 = p;
            ptr_mut_write(p, Tracked(&mut perm), 5);
            write_through(p);
            let v = ptr_mut_read(p, Tracked(&mut perm));
            assert(v == 5);
        }
    } => Err(err) => assert_vir_error_msg(err, "Verus does not support handing a raw pointer to `write_through`")
}

test_verify_one_file! {
    // a callee that takes a permission, or claims `writes_no_tracked_memory`, may get one
    #[test] raw_ptr_handover_trusted verus_code! {
        use vstd::prelude::*;
        use vstd::raw_ptr::*;
        #[verifier::external_body]
        fn write_with(p: *mut u8, Tracked(perm): Tracked<&mut PointsTo<u8>>)
            requires old(perm).ptr() == p,
            ensures final(perm).ptr() == p, final(perm).is_init(), final(perm).value() == 7,
        { unsafe { *p = 7; } }
        // (an opaque handle: it writes only memory that it allocated)
        #[verifier::writes_no_tracked_memory]
        #[verifier::external_body]
        fn ffi_use(h: *mut u8) {}
        fn test() {
            broadcast use vstd::layout::group_layout_axioms, vstd::layout::layout_of_primitives, vstd::layout::align_of_u8;
            assert(vstd::layout::size_of::<u8>() == 1);
            assert(vstd::layout::align_of::<u8>() == 1);
            let (p, Tracked(raw), Tracked(dealloc)) = allocate(1, 1);
            let tracked mut perm: PointsTo<u8> = raw.into_typed::<u8>(p.addr());
            let p: *mut u8 = p;
            ptr_mut_write(p, Tracked(&mut perm), 5);
            write_with(p, Tracked(&mut perm));
            let v = ptr_mut_read(p, Tracked(&mut perm));
            assert(v == 7);
            ffi_use(p);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] raw_ptr_handover_claim_needs_unverified_body verus_code! {
        use vstd::prelude::*;
        #[verifier::writes_no_tracked_memory]
        fn f(p: *mut u8) {}
    } => Err(err) => assert_vir_error_msg(err, "`#[verifier::writes_no_tracked_memory]` is only allowed on")
}

test_verify_one_file_with_options! {
    #[test] raw_ptr_handover_claim_no_cheating ["--no-cheating"] => verus_code! {
        use vstd::prelude::*;
        #[verifier::writes_no_tracked_memory]
        #[verifier::external_body]
        fn f(p: *mut u8) {}
    } => Err(err) => assert_any_vir_error_msg(err, "`#[verifier::writes_no_tracked_memory]` not allowed with `--no-cheating`")
}

test_verify_one_file! {
    // a raw pointer in a field, behind a reference, captured by a closure, in a tuple and an
    // `Option`, or in a callable's signature
    #[test] raw_ptr_handover_hidden verus_code! {
        use vstd::prelude::*;
        pub struct Holder { pub p: *mut u8 }
        #[verifier::external_body]
        fn ext_holder(h: &Holder) {}
        #[verifier::external_body]
        fn ext_closure<F: Fn()>(f: F) {}
        #[verifier::external_body]
        fn ext_tuple(t: (u8, Option<*mut u8>)) {}
        #[verifier::external_body]
        fn ext_callback<F: Fn() -> *mut u8>(f: F) {}
        fn give() -> *mut u8 { core::ptr::null_mut() }
        fn t1(h: &Holder) { ext_holder(h); } // FAILS
        fn t2(p: *mut u8) { ext_closure(move || { let _q = p; }); } // FAILS
        fn t3(p: *mut u8) { ext_tuple((1, Some(p))); } // FAILS
        fn t4() { ext_callback(give); } // FAILS
    } => Err(err) => {
        assert_eq!(err.errors.len(), 4, "{:?}", err.errors);
        for e in err.errors.iter() {
            assert!(e.message.contains(HANDOVER), "{}", e.message);
        }
    }
}

test_verify_one_file! {
    // calls through `dyn` run the impl of the value's type, which the coercion checks; a value of
    // a type parameter is checked where the type is known
    #[test] raw_ptr_handover_dyn_and_generic_ok verus_code! {
        use vstd::prelude::*;
        pub struct Holder { pub p: *mut u8 }
        pub trait Tr { fn m(&self); }
        impl Tr for Holder { fn m(&self) {} }
        fn call_dyn(d: &dyn Tr) { d.m(); }
        fn call_gen<T: Tr>(t: &T) { t.m(); }
        fn test(h: &Holder) {
            let d: &dyn Tr = h;
            call_dyn(d);
            call_gen(h);
            h.m();
        }
    } => Ok(())
}

test_verify_one_file! {
    // an impl method that Verus does not verify gets the raw pointer through `Self`: directly, as
    // a bound's impl at an instantiation, or through a `dyn` value
    #[test] raw_ptr_handover_unverified_impl verus_code! {
        use vstd::prelude::*;
        pub struct Holder { pub p: *mut u8 }
        pub trait Tr { fn m(&self); }
        impl Tr for Holder {
            #[verifier::external_body]
            fn m(&self) { unsafe { *self.p = 7; } }
        }
        fn call_gen<T: Tr>(t: &T) { t.m(); }
        fn t1(h: &Holder) { h.m(); } // FAILS
        fn t2(h: &Holder) { call_gen(h); } // FAILS
        fn t3(h: &Holder) { let d: &dyn Tr = h; } // FAILS
    } => Err(err) => {
        assert_eq!(err.errors.len(), 3, "{:?}", err.errors);
        for e in err.errors.iter() {
            assert!(e.message.contains(HANDOVER), "{}", e.message);
        }
    }
}

test_verify_one_file! {
    // implicit calls: a `Deref` impl that Verus does not verify, run by `*h`
    #[test] raw_ptr_handover_implicit_call verus_code! {
        use vstd::prelude::*;
        pub struct Holder { pub p: *mut u8, pub v: u8 }
        impl core::ops::Deref for Holder {
            type Target = u8;
            #[verifier::external_body]
            fn deref(&self) -> &u8 { unsafe { *self.p = 7; } &self.v }
        }
        fn test(h: &Holder) -> u8 {
            let x: &u8 = &*h; // FAILS
            *x
        }
    } => Err(err) => assert_vir_error_msg(err, "Verus does not support handing a raw pointer to `<Holder as std::ops::Deref>::deref`")
}

test_verify_one_file! {
    #[test] raw_ptr_handover_drop verus_code! {
        use vstd::prelude::*;
        pub struct Holder { pub p: *mut u8 }
        impl Drop for Holder {
            #[verifier::external_body]
            fn drop(&mut self)
                opens_invariants none
                no_unwind
            { unsafe { *self.p = 7; } }
        }
        fn test(p: *mut u8) {
            let h = Holder { p };
        }
    } => Err(err) => assert_any_vir_error_msg(err, "Verus does not support dropping a value of type `Holder` here")
}

test_verify_one_file! {
    // a function value that Verus does not verify (a closure from an `external_body` function,
    // a function item passed to `Option::map`)
    #[test] raw_ptr_handover_function_values verus_code! {
        use vstd::prelude::*;
        #[verifier::external_body]
        fn mk() -> impl Fn(*mut u8) { |p: *mut u8| unsafe { *p = 7; } }
        #[verifier::external_body]
        fn ext_fn(p: *mut u8) {}
        fn t1(p: *mut u8) { let f = mk(); f(p); } // FAILS
        fn t2(o: Option<*mut u8>) { let _ = o.map(ext_fn); } // FAILS
    } => Err(err) => {
        assert_eq!(err.errors.len(), 2, "{:?}", err.errors);
        for e in err.errors.iter() {
            assert!(e.message.contains(HANDOVER), "{}", e.message);
        }
    }
}

test_verify_one_file! {
    // a place that unverified code returns, where verified code could store a raw pointer
    #[test] raw_ptr_handover_result_place verus_code! {
        use vstd::prelude::*;
        #[verifier::external_body]
        fn slot() -> &'static mut *mut u8 { unimplemented!() }
        fn test(p: *mut u8) {
            let s = slot();
        }
    } => Err(err) => assert_vir_error_msg(err, "Verus does not support the result of `slot`")
}

test_verify_one_file! {
    #[test] raw_ptr_handover_static verus_code! {
        use vstd::prelude::*;
        pub struct SyncPtr { pub p: *mut u8 }
        #[verifier::external]
        unsafe impl Sync for SyncPtr {}
        exec static S: SyncPtr ensures true { SyncPtr { p: core::ptr::null_mut() } }
    } => Err(err) => assert_vir_error_msg(err, "Verus does not support a static of type `SyncPtr` in verified code")
}

test_verify_crates! {
    // the claim crosses crates
    #[test] raw_ptr_handover_claim_cross_crate [
        "a" => verus_code! {
            use vstd::prelude::*;
            #[verifier::writes_no_tracked_memory]
            #[verifier::external_body]
            pub fn ffi_use(h: *mut u8) {}
            #[verifier::external_body]
            pub fn ffi_write(h: *mut u8) {}
        },
        "b" => verus_code! {
            use vstd::prelude::*;
            fn ok(p: *mut u8) { a::ffi_use(p); }
            fn bad(p: *mut u8) { a::ffi_write(p); } // FAILS
        },
    ] => Err(err) => assert_vir_error_msg(err, "Verus does not support handing a raw pointer to `a::ffi_write`")
}

test_verify_one_file! {
    // a `dyn` value hands out what its trait's methods return: the code that gets it can call the
    // hidden type's impl, verified code's, which may return a raw pointer
    #[test] raw_ptr_handover_dyn_method verus_code! {
        use vstd::prelude::*;
        pub trait Get { fn get(&self) -> *mut u8; }
        pub trait Plain { fn v(&self) -> u8; }
        pub struct NoPtr { pub a: usize }
        impl Get for NoPtr { fn get(&self) -> *mut u8 { core::ptr::null_mut() } }
        impl Plain for NoPtr { fn v(&self) -> u8 { 0 } }
        #[verifier::external_body]
        fn ext(d: Box<dyn Get>) {}
        #[verifier::external_body]
        fn ext_plain(d: Box<dyn Plain>) {}
        fn bad(a: NoPtr) { ext(Box::new(a)); } // FAILS
        fn ok(a: NoPtr) { ext_plain(Box::new(a)); }
    } => Err(err) => assert_vir_error_msg(err, "Verus does not support handing a raw pointer to `ext`")
}

test_verify_one_file! {
    // a verified generic function that hands values of its type parameter to unverified code
    // (directly or through another verified function, or a closure) may not be instantiated with
    // a type that holds a raw pointer; other instantiations, and generic code that only keeps the
    // values among verified code and std, are fine (the hand-over summaries)
    #[test] raw_ptr_handover_summaries verus_code! {
        use vstd::prelude::*;
        #[verifier::external_body]
        fn log<T>(t: T) {}
        fn g<T>(t: T) { log(t); }
        fn h<T>(t: T) { g(t); }
        fn c<T>(t: T) { let f = move || log(t); f(); }
        fn id<T>(t: T) -> T { let v = vec![t]; v.into_iter().next().unwrap() }
        fn ok(p: *mut u8) {
            g(5u8);
            h(true);
            c(1u16);
            let q = id(p);
        }
        fn bad1(p: *mut u8) { g(p); } // FAILS
        fn bad2(p: *mut u8) { h(p); } // FAILS
        fn bad3(p: *mut u8) { h((1u8, Some(p))); } // FAILS
        fn bad4(p: *mut u8) { c(p); } // FAILS
    } => Err(err) => {
        assert_eq!(err.errors.len(), 4, "{:?}", err.errors);
        for e in err.errors.iter() {
            assert!(e.message.contains("which holds a raw pointer: `"), "{}", e.message);
        }
    }
}

test_verify_one_file! {
    // a verified impl method that hands values of its own type parameter to unverified code, run
    // through a bound for a type that holds a raw pointer: the method's type arguments are not
    // known there, so the use is rejected also where the argument (`u8` here) holds none
    #[test] raw_ptr_handover_summaries_through_bound verus_code! {
        use vstd::prelude::*;
        #[verifier::external_body]
        fn log<T>(t: T) {}
        pub struct Holder { pub p: *mut u8 }
        pub trait Put { fn put<U>(&self, u: U); }
        impl Put for Holder { fn put<U>(&self, u: U) { log(u); } }
        fn via<T: Put>(t: &T) { t.put(1u8); }
        fn bad(h: &Holder) { via(h); } // FAILS
    } => Err(err) => assert_vir_error_msg(err, "it is reached through a bound, where Verus does not see its type arguments")
}

test_verify_crates! {
    // the summaries cross crates
    #[test] raw_ptr_handover_summaries_cross_crate [
        "a" => verus_code! {
            use vstd::prelude::*;
            #[verifier::external_body]
            fn log<T>(t: T) {}
            pub fn g<T>(t: T) { log(t); }
            pub fn id<T>(t: T) -> T { t }
        },
        "b" => verus_code! {
            use vstd::prelude::*;
            fn ok(p: *mut u8) { a::g(1u8); let q = a::id(p); }
            fn bad(p: *mut u8) { a::g(p); } // FAILS
        },
    ] => Err(err) => assert_vir_error_msg(err, "Verus does not support this use of `a::g` with `*mut u8` for its type parameter `T`")
}

test_verify_one_file! {
    // std functions that vstd specifies and that take raw pointers write through none
    #[test] raw_ptr_handover_std_ok verus_code! {
        use vstd::prelude::*;
        use core::ptr::NonNull;
        fn test(p: *mut u8) {
            let a = p.addr();
            let n = NonNull::new(p);
            let mut v: Vec<*mut u8> = Vec::new();
            v.push(p);
            let q = v[0];
            let e = p == q;
        }
    } => Ok(())
}

test_verify_crates! {
    // an `assume_specification` of another crate's function does not make it verified
    #[test] raw_ptr_handover_proxy_cross_crate [
        "a" => verus_code! {
            use vstd::prelude::*;
            #[verifier::external]
            pub fn helper(p: *mut u8) { unsafe { *p = 7; } }
            pub assume_specification[helper](p: *mut u8);
        },
        "b" => verus_code! {
            use vstd::prelude::*;
            fn bad(p: *mut u8) { a::helper(p); } // FAILS
        },
    ] => Err(err) => assert_vir_error_msg(err, "Verus does not support handing a raw pointer to `a::helper`")
}

test_verify_crates! {
    // a verified function of another crate may get a raw pointer
    #[test] raw_ptr_handover_verified_fn_cross_crate [
        "a" => verus_code! {
            use vstd::prelude::*;
            pub fn keep(p: *mut u8) -> *mut u8 { p }
        },
        "b" => verus_code! {
            use vstd::prelude::*;
            fn ok(p: *mut u8) { let q = a::keep(p); }
        },
    ] => Ok(())
}

test_verify_one_file! {
    // the drop of a future runs the `Drop` impls of the values that it holds
    #[test] raw_ptr_handover_async_drop verus_code! {
        use vstd::prelude::*;
        pub struct Holder { pub p: *mut u8 }
        impl Drop for Holder {
            #[verifier::external_body]
            fn drop(&mut self) opens_invariants none no_unwind { unsafe { *self.p = 7; } }
        }
        fn consume<U>(u: U) {}
        async fn f(h: Holder) {} // FAILS
        fn drops(p: *mut u8) { let _fut = f(Holder { p }); } // FAILS
        fn passes(p: *mut u8) { consume(f(Holder { p })); } // FAILS
    } => Err(err) => assert_handover_at(err, &["async fn f(h: Holder)", "let _fut = f(", "consume(f("])
}

test_verify_one_file! {
    // a future hands out a raw pointer as its `Output`
    #[test] raw_ptr_handover_async_output verus_code! {
        use vstd::prelude::*;
        use core::future::Future;
        async fn get(p: *mut u8) -> *mut u8 { p }
        async fn unit(p: *mut u8) { }
        #[verifier::external_body]
        fn ext_fut<F: Future<Output = *mut u8>>(f: F) {}
        #[verifier::external_body]
        fn ext_unit<F: Future<Output = ()>>(f: F) {}
        fn bad(p: *mut u8) { ext_fut(get(p)); } // FAILS
        fn ok(p: *mut u8) { ext_unit(unit(p)); }
    } => Err(err) => assert_handover_at(err, &["ext_fut(get(p))"])
}

test_verify_one_file! {
    // an impl that Verus does not verify behind a `dyn` value's supertrait, and behind an opaque
    // type, and a `Drop` impl behind a std container
    #[test] raw_ptr_handover_supertrait_opaque_container verus_code! {
        use vstd::prelude::*;
        pub struct Holder { pub p: *mut u8 }
        pub trait Sup { fn s(&self); }
        pub trait Sub: Sup {}
        impl Sup for Holder { #[verifier::external_body] fn s(&self) { unsafe { *self.p = 7; } } }
        impl Sub for Holder {}
        fn supertrait(h: &Holder) { let d: &dyn Sub = h; } // FAILS
        fn opaque(p: *mut u8) -> impl Sup { Holder { p } } // FAILS
        pub struct DHolder { pub p: *mut u8 }
        impl Drop for DHolder {
            #[verifier::external_body]
            fn drop(&mut self) opens_invariants none no_unwind { unsafe { *self.p = 7; } }
        }
        fn container(p: *mut u8) { let mut v: Vec<DHolder> = Vec::new(); v.push(DHolder { p }); } // FAILS
    } => Err(err) => assert_handover_at(err, &["let d: &dyn Sub = h", "{ Holder { p } }", "let mut v: Vec<DHolder>", "v.push(DHolder { p })"])
}

test_verify_one_file! {
    // a place that code which Verus does not verify returns: shared state with interior mutability
    // (`AtomicPtr`, `Arc<Mutex<_>>`), or a channel's sender (whose receiver that code may hold)
    #[test] raw_ptr_handover_lends_shared_state verus_code! {
        use vstd::prelude::*;
        use std::sync::atomic::AtomicPtr;
        use std::sync::mpsc::{Sender, SyncSender};
        use std::sync::{Arc, Mutex};
        #[verifier::external_type_specification]
        #[verifier::external_body]
        #[verifier::reject_recursive_types(T)]
        pub struct ExSender<T>(Sender<T>);
        #[verifier::external_type_specification]
        #[verifier::external_body]
        #[verifier::reject_recursive_types(T)]
        pub struct ExSyncSender<T>(SyncSender<T>);
        #[verifier::external_type_specification]
        #[verifier::external_body]
        #[verifier::reject_recursive_types(T)]
        pub struct ExMutex<T: ?Sized>(Mutex<T>);
        #[verifier::external_body]
        fn atomic() -> &'static AtomicPtr<u8> { unimplemented!() }
        #[verifier::external_body]
        fn arc() -> Arc<Mutex<*mut u8>> { unimplemented!() }
        #[verifier::external_body]
        fn sender() -> Sender<*mut u8> { unimplemented!() }
        #[verifier::external_body]
        fn sync_sender() -> SyncSender<*mut u8> { unimplemented!() }
        #[verifier::external_body]
        fn sender_no_pointer() -> Sender<u8> { unimplemented!() }
        fn t1() { let s = atomic(); } // FAILS
        fn t2() { let s = arc(); } // FAILS
        fn t3() { let s = sender(); } // FAILS
        fn t4() { let s = sync_sender(); } // FAILS
        fn ok() { let s = sender_no_pointer(); }
    } => Err(err) => assert_handover_at(err, &["let s = atomic()", "let s = arc()", "let s = sender()", "let s = sync_sender()"])
}

test_verify_one_file! {
    // a raw pointer reaches an impl through a `dyn` value's trait argument, in generic code
    #[test] raw_ptr_handover_dyn_trait_argument verus_code! {
        use vstd::prelude::*;
        pub struct H3 { pub x: u8 }
        pub trait Sink<U> { fn put2(&self, u: U); }
        impl<U> Sink<U> for H3 { #[verifier::external_body] fn put2(&self, u: U) { } }
        fn g<W>(d: &dyn Sink<W>, w: W) { d.put2(w); }
        fn coerce(h: &H3) { let d: &dyn Sink<*mut u8> = h; } // FAILS
        fn bad(d: &dyn Sink<*mut u8>, p: *mut u8) { g(d, p); } // FAILS
        fn ok(h: &H3) { let d: &dyn Sink<u8> = h; g(d, 5u8); }
    } => Err(err) => assert_handover_at(err, &["let d: &dyn Sink<*mut u8> = h", "g(d, p)"])
}

test_verify_one_file! {
    // a raw pointer reaches a bound's impl through an associated type of a type argument
    #[test] raw_ptr_handover_assoc_type_bound verus_code! {
        use vstd::prelude::*;
        pub struct H3 { pub x: u8 }
        pub trait Has { type Out; }
        impl Has for H3 { type Out = *mut u8; }
        pub trait Put { fn put<U>(&self, u: U); }
        impl Put for H3 { #[verifier::external_body] fn put<U>(&self, u: U) { } }
        fn via<T: Put + Has>(t: &T, x: T::Out) { t.put(x); }
        fn bad(h: &H3, p: *mut u8) { via(h, p); } // FAILS
    } => Err(err) => assert_handover_at(err, &["via(h, p)"])
}

test_verify_one_file_with_options! {
    // a crate that is compiled with the name `core` is not std
    #[test] raw_ptr_handover_crate_named_core ["--crate-name=core"] => verus_code! {
        use vstd::prelude::*;
        pub struct Hide { pub p: *mut u8 }
        #[verifier::external_body]
        fn w(h: Hide) {}
        fn bad(p: *mut u8) { w(Hide { p }); } // FAILS
    } => Err(err) => assert_handover_at(err, &["w(Hide { p })"])
}

test_verify_one_file! {
    // a std datatype with a lifetime argument (the guards of std's locks and cells, an `IterMut`)
    // may give mutable access to a place that holds its type arguments' values
    #[test] raw_ptr_handover_lends_guards verus_code! {
        use vstd::prelude::*;
        use std::cell::RefMut;
        use std::sync::{MutexGuard, RwLockWriteGuard};
        #[verifier::external_type_specification]
        #[verifier::external_body]
        #[verifier::reject_recursive_types(T)]
        pub struct ExMutexGuard<'a, T: ?Sized + 'a>(MutexGuard<'a, T>);
        #[verifier::external_type_specification]
        #[verifier::external_body]
        #[verifier::reject_recursive_types(T)]
        pub struct ExRwLockWriteGuard<'a, T: ?Sized + 'a>(RwLockWriteGuard<'a, T>);
        #[verifier::external_type_specification]
        #[verifier::external_body]
        #[verifier::reject_recursive_types(T)]
        pub struct ExRefMut<'a, T: ?Sized + 'a>(RefMut<'a, T>);
        #[verifier::external_body]
        fn mutex_guard() -> MutexGuard<'static, *mut u8> { unimplemented!() }
        #[verifier::external_body]
        fn rw_guard() -> RwLockWriteGuard<'static, *mut u8> { unimplemented!() }
        #[verifier::external_body]
        fn ref_mut() -> RefMut<'static, *mut u8> { unimplemented!() }
        #[verifier::external_body]
        fn iter_mut() -> std::slice::IterMut<'static, *mut u8> { unimplemented!() }
        #[verifier::external_body]
        fn guard_no_pointer() -> MutexGuard<'static, u8> { unimplemented!() }
        fn t1() { let g = mutex_guard(); } // FAILS
        fn t2() { let g = rw_guard(); } // FAILS
        fn t3() { let g = ref_mut(); } // FAILS
        fn t4() { let g = iter_mut(); } // FAILS
        fn ok() { let g = guard_no_pointer(); }
    } => Err(err) => assert_handover_at(err, &["let g = mutex_guard()", "let g = rw_guard()", "let g = ref_mut()", "let g = iter_mut()"])
}

test_verify_one_file! {
    // `spawn` claims no tracked writes through its arguments and result, but the drop glue of
    // its type arguments is still checked (std drops the closure's result if it is not joined)
    #[test] raw_ptr_handover_thread_spawn_drop verus_code! {
        use vstd::prelude::*;
        pub struct Holder { pub p: *mut u8 }
        #[verifier::external]
        unsafe impl Send for Holder {}
        impl Drop for Holder {
            #[verifier::external_body]
            fn drop(&mut self) opens_invariants none no_unwind { unsafe { *self.p = 7; } }
        }
        pub struct SendPtr { pub p: *mut u8 }
        #[verifier::external]
        unsafe impl Send for SendPtr {}
        fn test(p: *mut u8) {
            let s = SendPtr { p };
            // (the drops of `h`, whose drop glue drops the result, fail too)
            let h = // FAILS
                vstd::thread::spawn(move || { let s = s; Holder { p: s.p } }); // FAILS
        } // FAILS
    } => Err(err) => assert_handover_at(err, &["let h =", "vstd::thread::spawn(move", "}"])
}

test_verify_one_file! {
    // vstd's `spawn` and `join` claim `writes_no_tracked_memory`: a closure that holds a raw pointer
    // (in a `Send` wrapper) may be spawned
    #[test] raw_ptr_handover_thread_spawn verus_code! {
        use vstd::prelude::*;
        pub struct SendPtr { pub p: *mut u8 }
        #[verifier::external]
        unsafe impl Send for SendPtr {}
        fn test(p: *mut u8) {
            let s = SendPtr { p };
            let h = vstd::thread::spawn(move || { let q = s; });
            let r = h.join();
        }
    } => Ok(())
}

test_verify_one_file! {
    // a `dyn Error` value can be downcast back to its type: a type that holds a raw pointer is
    // rejected, and so is the instantiation of generic code that makes such a value from a type
    // parameter
    #[test] raw_ptr_handover_summaries_downcast verus_code! {
        use vstd::prelude::*;
        #[verifier::external_trait_specification]
        pub trait ExErr: core::fmt::Debug + core::fmt::Display {
            type ExternalTraitSpecificationFor: core::error::Error;
        }
        #[derive(Debug)]
        pub struct E { pub p: *mut u8 }
        #[derive(Debug)]
        pub struct F { pub x: u8 }
        #[verifier::external]
        impl core::fmt::Display for E {
            fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result { Ok(()) }
        }
        #[verifier::external]
        impl core::error::Error for E {}
        #[verifier::external]
        impl core::fmt::Display for F {
            fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result { Ok(()) }
        }
        #[verifier::external]
        impl core::error::Error for F {}
        fn concrete(p: *mut u8) -> Box<dyn core::error::Error> { Box::new(E { p }) } // FAILS
        fn generic<T: core::error::Error + 'static>(t: T) -> Box<dyn core::error::Error> { Box::new(t) }
        fn ok() { let b = generic(F { x: 1 }); }
        fn bad(p: *mut u8) { let b = generic(E { p }); } // FAILS
    } => Err(err) => assert_handover_at(err, &["Box::new(E { p })", "generic(E { p })"])
}

test_verify_one_file! {
    // a bound's impl method with its own type parameter, which hands the values to unverified
    // code, reached through two generic functions: each level passes its type parameter on
    #[test] raw_ptr_handover_summaries_bound_two_levels verus_code! {
        use vstd::prelude::*;
        #[verifier::external_body]
        fn log<T>(t: T) {}
        pub struct H2 { pub x: u8 }
        pub trait Put { fn put<U>(&self, u: U); }
        impl Put for H2 { fn put<U>(&self, u: U) { log(u); } }
        fn via<T: Put, V>(t: &T, v: V) { t.put(v); }
        fn outer<V>(h: &H2, v: V) { via(h, v); }
        fn ok(h: &H2) { outer(h, 5u8); }
        fn bad(h: &H2, p: *mut u8) { outer(h, p); } // FAILS
    } => Err(err) => assert_handover_at(err, &["outer(h, p)"])
}

test_verify_one_file! {
    // the same with the type parameter in the trait's arguments, and a default method that the
    // impl inherits
    #[test] raw_ptr_handover_summaries_bound_trait_arg verus_code! {
        use vstd::prelude::*;
        #[verifier::external_body]
        fn log<T>(t: T) {}
        pub struct H2 { pub x: u8 }
        pub struct H3 { pub x: u8 }
        pub trait Sink<U> { fn put(&self, u: U); }
        impl<U> Sink<U> for H2 { fn put(&self, u: U) { log(u); } }
        pub trait Dflt<U> { fn put(&self, u: U) { log(u); } }
        impl<U> Dflt<U> for H3 {}
        fn via<T: Sink<V>, V>(t: &T, v: V) { t.put(v); }
        fn outer<V>(h: &H2, v: V) { via(h, v); }
        fn via_d<T: Dflt<V>, V>(t: &T, v: V) { t.put(v); }
        fn outer_d<V>(h: &H3, v: V) { via_d(h, v); }
        fn ok(h: &H2, h3: &H3) { outer(h, 5u8); outer_d(h3, 5u8); }
        fn bad(h: &H2, p: *mut u8) { outer(h, p); } // FAILS
        fn bad_d(h: &H3, p: *mut u8) { outer_d(h, p); } // FAILS
    } => Err(err) => assert_handover_at(err, &["outer(h, p)", "outer_d(h, p)"])
}

test_verify_one_file! {
    // an unverified impl method of a bound, and a generic type's unverified `Drop` impl, in
    // generic code: the type parameters go into the summary
    #[test] raw_ptr_handover_summaries_unverified_impls verus_code! {
        use vstd::prelude::*;
        pub struct H2 { pub x: u8 }
        pub trait Put { fn put<U>(&self, u: U); }
        impl Put for H2 { #[verifier::external_body] fn put<U>(&self, u: U) { } }
        fn via<T: Put, V>(t: &T, v: V) { t.put(v); }
        fn outer<V>(h: &H2, v: V) { via(h, v); }

        pub trait AsPtr { fn as_ptr(&self) -> *mut u8; }
        impl AsPtr for *mut u8 { fn as_ptr(&self) -> *mut u8 { *self } }
        impl AsPtr for u64 { fn as_ptr(&self) -> *mut u8 { core::ptr::null_mut() } }
        pub struct Wrap<T: AsPtr> { pub t: T }
        impl<T: AsPtr> Drop for Wrap<T> {
            #[verifier::external_body]
            fn drop(&mut self) opens_invariants none no_unwind { unsafe { *self.t.as_ptr() = 7; } }
        }
        fn drops<T: AsPtr>(t: T) { let _w = Wrap { t }; }

        fn consume<U>(u: U) {}
        fn passes<T: AsPtr>(t: T) { consume(Wrap { t }); }

        pub trait Sink<U> { fn put(&self, u: U); }
        impl<U> Sink<U> for H2 { #[verifier::external_body] fn put(&self, u: U) { } }
        fn via2<T: Sink<V>, V>(t: &T, v: V) { t.put(v); }
        fn outer2<V>(h: &H2, v: V) { via2(h, v); }

        fn ok(h: &H2) { outer(h, 5u8); outer2(h, 5u8); drops(5u64); passes(5u64); }
        fn bad(h: &H2, p: *mut u8) { outer(h, p); } // FAILS
        fn bad2(h: &H2, p: *mut u8) { outer2(h, p); } // FAILS
        fn bad_drop(p: *mut u8) { drops(p); } // FAILS
        fn bad_passes(p: *mut u8) { passes(p); } // FAILS
    } => Err(err) => assert_handover_at(err, &["outer(h, p)", "outer2(h, p)", "drops(p)", "passes(p)"])
}

test_verify_one_file! {
    // a blanket impl that Verus does not verify, behind a coercion to `dyn` or an opaque type
    // that is made from a type parameter
    #[test] raw_ptr_handover_summaries_dyn_and_opaque verus_code! {
        use vstd::prelude::*;
        pub trait AsPtr { fn as_ptr(&self) -> *mut u8; }
        impl AsPtr for *mut u8 { fn as_ptr(&self) -> *mut u8 { *self } }
        impl AsPtr for u64 { fn as_ptr(&self) -> *mut u8 { core::ptr::null_mut() } }
        pub trait Tr { fn m(&self); }
        impl<T: AsPtr> Tr for T {
            #[verifier::external_body]
            fn m(&self) { unsafe { *self.as_ptr() = 7; } }
        }
        fn to_dyn<T: AsPtr + 'static>(t: T) -> Box<dyn Tr> { Box::new(t) }
        fn to_opaque<T: AsPtr>(t: T) -> impl Tr { t }
        fn ok() { let a = to_dyn(5u64); let b = to_opaque(5u64); }
        fn bad_dyn(p: *mut u8) { let a = to_dyn(p); } // FAILS
        fn bad_opaque(p: *mut u8) { let b = to_opaque(p); } // FAILS
    } => Err(err) => assert_handover_at(err, &["to_dyn(p)", "to_opaque(p)"])
}

test_verify_one_file! {
    // a verified impl method with a type parameter of the impl that it hands to unverified code,
    // run behind a coercion to `dyn` or an opaque type: its summary applies to the impl's arguments
    #[test] raw_ptr_handover_summaries_dyn_and_opaque_verified verus_code! {
        use vstd::prelude::*;
        #[verifier::external_body]
        fn log<T>(t: &T) {}
        pub struct W<T> { pub t: T }
        pub trait Tr { fn m(&self); }
        impl<T> Tr for W<T> { fn m(&self) { log(&self.t); } }
        fn ok() -> Box<dyn Tr> { Box::new(W { t: 5u8 }) }
        fn bad_dyn(p: *mut u8) -> Box<dyn Tr> { Box::new(W { t: p }) } // FAILS
        fn bad_opaque(p: *mut u8) -> impl Tr { W { t: p } } // FAILS
    } => Err(err) => assert_handover_at(err, &["Box::new(W { t: p })", "-> impl Tr { W { t: p } }"])
}

test_verify_one_file! {
    // a function item passed as a function value: the summary of the verified function applies to
    // the item's type arguments
    #[test] raw_ptr_handover_summaries_function_item verus_code! {
        use vstd::prelude::*;
        #[verifier::external_body]
        fn log<T>(t: T) {}
        pub trait Mk { fn mk() -> Self; }
        impl Mk for *mut u8 { fn mk() -> *mut u8 { core::ptr::null_mut() } }
        impl Mk for u8 { fn mk() -> u8 { 0 } }
        fn make<T: Mk>() { log(T::mk()); }
        fn call_it<F: Fn()>(f: F) { f(); }
        fn ok() { call_it(make::<u8>); }
        fn bad() { call_it(make::<*mut u8>); } // FAILS
    } => Err(err) => assert_handover_at(err, &["call_it(make::<*mut u8>)"])
}

test_verify_one_file! {
    // functions that call each other: the summaries are a fixpoint
    #[test] raw_ptr_handover_summaries_mutual_recursion verus_code! {
        use vstd::prelude::*;
        #[verifier::external_body]
        fn log<T>(t: T) {}
        fn a<T>(t: T, n: u8) decreases n {
            if n > 0 { b(t, (n - 1) as u8); } else { log(t); }
        }
        fn b<T>(t: T, n: u8) decreases n, 0int {
            a(t, n);
        }
        fn ok() { b(5u8, 3); }
        fn bad(p: *mut u8) { b(p, 3); } // FAILS
    } => Err(err) => assert_handover_at(err, &["b(p, 3)"])
}

test_verify_one_file! {
    // a closure that is handed to unverified code hands its captures and its signature, not the
    // type parameters of the function that defines it
    #[test] raw_ptr_handover_summaries_closure verus_code! {
        use vstd::prelude::*;
        #[verifier::external_body]
        fn ext_closure<F: Fn()>(f: F) {}
        fn g<T, U>(u: U) { ext_closure(move || { let _q = &u; }); }
        fn ok(p: *mut u8) { g::<*mut u8, u8>(5); }
        fn bad(p: *mut u8) { g::<u8, *mut u8>(p); } // FAILS
    } => Err(err) => assert_handover_at(err, &["g::<u8, *mut u8>(p)"])
}

test_verify_one_file! {
    // a raw pointer in a callee's bound selects an impl method that Verus does not verify
    #[test] raw_ptr_handover_summaries_bound_concrete_arg verus_code! {
        use vstd::prelude::*;
        pub struct H2 { pub x: u8 }
        pub trait Sink<U> { fn put(&self, u: U); }
        impl<U> Sink<U> for H2 { #[verifier::external_body] fn put(&self, u: U) { } }
        fn via<T: Sink<*mut u8>>(t: &T, p: *mut u8) { t.put(p); }
        fn bad(h: &H2, p: *mut u8) { via(h, p); } // FAILS
    } => Err(err) => assert_handover_at(err, &["via(h, p)"])
}

test_verify_one_file! {
    // a type argument that holds no raw pointer supplies one through an associated type
    #[test] raw_ptr_handover_summaries_assoc_type verus_code! {
        use vstd::prelude::*;
        #[verifier::external_body]
        fn log<U>(u: U) {}
        pub trait Has { type Out; }
        pub struct H3 { pub x: u8 }
        impl Has for H3 { type Out = *mut u8; }
        pub struct H4 { pub x: u8 }
        impl Has for H4 { type Out = u8; }
        fn via<T: Has>(x: T::Out) { log(x); }
        fn bad(p: *mut u8) { via::<H3>(p); } // FAILS
        fn ok() { via::<H4>(5u8); }
    } => Err(err) => assert_handover_at(err, &["via::<H3>(p)"])
}

test_verify_one_file! {
    // a verified generic `Drop` impl that hands a field to code that Verus does not verify
    #[test] raw_ptr_handover_summaries_verified_drop verus_code! {
        use vstd::prelude::*;
        #[verifier::external_body]
        fn log<T>(t: &T) opens_invariants none no_unwind {}
        pub struct Wrap<T> { pub t: T }
        impl<T> Drop for Wrap<T> {
            fn drop(&mut self) opens_invariants none no_unwind { log(&self.t); }
        }
        fn bad(p: *mut u8) { let _w = Wrap { t: p }; } // FAILS
        fn ok() { let _w = Wrap { t: 5u8 }; }
    } => Err(err) => assert_handover_at(err, &["let _w = Wrap { t: p }"])
}

#[test]
// a crate built with `--no-lifetime` skips the hand-over check and exports no summaries: its
// generic functions count as handing every type parameter (`g` hands none)
fn raw_ptr_handover_summaries_no_lifetime_cross_crate() {
    let a = verus_code! {
        use vstd::prelude::*;
        pub fn g<T>(t: T) {}
    };
    let b = verus_code! {
        use vstd::prelude::*;
        fn ok() { a::g(5u8); }
        fn bad(p: *mut u8) { a::g(p); } // FAILS
    };
    let result = verify_crates_with_crate_options(
        "raw_ptr_handover_summaries_no_lifetime_cross_crate",
        vec![("a", None, a), ("b", None, b)],
        &[],
        &[("a", "--no-lifetime")],
    );
    match result {
        Err(err) => assert_handover_at(err, &["a::g(p)"]),
        Ok(_) => panic!("expected the hand-over check to reject the uses"),
    }
}

test_verify_one_file! {
    // the bound of an associated type (`type Out: Sink`) selects an impl that no bound of the
    // callee or the impl names; the raw pointer may be in the impl's type or in the bound's
    // trait argument
    #[test] raw_ptr_handover_assoc_item_bound verus_code! {
        use vstd::prelude::*;
        pub trait Sink { fn put(&self); }
        pub struct H2 { pub p: *mut u8 }
        impl Sink for H2 { #[verifier::external_body] fn put(&self) { unsafe { *self.p = 7; } } }
        pub trait Has { type Out: Sink; fn mk(&self) -> Self::Out; }
        pub struct H { pub p: *mut u8 }
        impl Has for H { type Out = H2; fn mk(&self) -> H2 { H2 { p: self.p } } }
        fn via<T: Has>(t: &T) { let o = t.mk(); o.put(); }
        fn bad(h: &H) { via(h); } // FAILS

        pub trait Sink2<U> { fn put2(&self, u: U); }
        pub struct H3 { pub x: u8 }
        impl<U> Sink2<U> for H3 { #[verifier::external_body] fn put2(&self, u: U) { } }
        pub trait Has2 { type Out: Sink2<*mut u8>; fn mk2(&self) -> Self::Out; }
        pub struct H4 { pub x: u8 }
        impl Has2 for H4 { type Out = H3; fn mk2(&self) -> H3 { H3 { x: 0 } } }
        fn via2<T: Has2>(t: &T, p: *mut u8) { let o = t.mk2(); o.put2(p); }
        fn bad2(h: &H4, p: *mut u8) { via2(h, p); } // FAILS

        pub struct H5 { pub x: u8 }
        impl Sink for H5 { #[verifier::external_body] fn put(&self) { } }
        impl Has for H5 { type Out = H5; fn mk(&self) -> H5 { H5 { x: self.x } } }
        fn ok(h: &H5) { via(h); }
    } => Err(err) => assert_handover_at(err, &["fn bad(h: &H) { via(h)", "fn bad2("])
}

test_verify_one_file! {
    // a verified generic `Drop` impl, and a verified generic function used as a value, run the
    // impls of their bounds: where they are used, the instantiation is checked too
    #[test] raw_ptr_handover_verified_generic_use verus_code! {
        use vstd::prelude::*;
        pub trait Show { fn show(&self) opens_invariants none no_unwind; }
        pub struct HR { pub p: *mut u8 }
        impl Show for HR {
            #[verifier::external_body]
            fn show(&self) { unsafe { *self.p = 7; } }
        }
        pub struct Wrap<T: Show> { pub t: T }
        impl<T: Show> Drop for Wrap<T> {
            fn drop(&mut self) opens_invariants none no_unwind { self.t.show(); }
        }
        fn bad_drop(p: *mut u8) {
            let w = Wrap { t: HR { p } };
        } // FAILS
        fn show_it<T: Show>(t: T) { t.show(); }
        fn apply<F: FnOnce(HR)>(f: F, h: HR) requires f.requires((h,)) { f(h); }
        fn bad_fn_item(p: *mut u8) {
            apply(show_it::<HR>, HR { p }); // FAILS
        }
        pub struct Plain { pub x: u8 }
        impl Show for Plain { fn show(&self) { } }
        fn ok() { let w = Wrap { t: Plain { x: 0 } }; }
    } => Err(err) => assert_handover_at(err, &["let w = Wrap { t: HR { p } }", "} // FAILS", "apply(show_it::<HR>"])
}

test_verify_one_file! {
    // the result of a bound's impl method that Verus does not verify lends a place
    #[test] raw_ptr_handover_bound_result_lends verus_code! {
        use vstd::prelude::*;
        use std::cell::Cell;
        #[verifier::external_type_specification]
        #[verifier::external_body]
        #[verifier::reject_recursive_types(T)]
        pub struct ExCell<T: ?Sized>(Cell<T>);
        pub trait Mk { fn mk() -> Self; }
        pub struct LendRef { pub c: &'static Cell<*mut u8> }
        impl Mk for LendRef { #[verifier::external_body] fn mk() -> Self { unimplemented!() } }
        fn make<T: Mk>() -> T { T::mk() }
        fn bad() { let l = make::<LendRef>(); } // FAILS
        fn direct() { let l = LendRef::mk(); } // FAILS
    } => Err(err) => assert_handover_at(err, &["let l = make::<LendRef>()", "let l = LendRef::mk()"])
}

test_verify_one_file! {
    // a shared reference lends if interior mutability is reachable anywhere behind it, not only
    // at the top (`Box<Cell<_>>`, `Vec<Cell<_>>`); std's owning containers lend nothing of their own
    #[test] raw_ptr_handover_lends_behind_pointers verus_code! {
        use vstd::prelude::*;
        use std::cell::Cell;
        #[verifier::external_type_specification]
        #[verifier::external_body]
        #[verifier::reject_recursive_types(T)]
        pub struct ExCell<T: ?Sized>(Cell<T>);
        #[verifier::external_body]
        fn boxed() -> &'static Box<Cell<*mut u8>> { unimplemented!() }
        #[verifier::external_body]
        fn vecd() -> &'static Vec<Cell<*mut u8>> { unimplemented!() }
        #[verifier::external_body]
        fn plain() -> &'static Box<*mut u8> { unimplemented!() }
        #[verifier::external_body]
        fn opt() -> Option<*mut u8> { unimplemented!() }
        #[verifier::external_body]
        fn vec_owned() -> Vec<*mut u8> { unimplemented!() }
        fn t1() { let s = boxed(); } // FAILS
        fn t2() { let s = vecd(); } // FAILS
        fn ok() { let a = plain(); let b = opt(); let c = vec_owned(); }
    } => Err(err) => assert_handover_at(err, &["let s = boxed()", "let s = vecd()"])
}

test_verify_one_file! {
    // std wrappers that a value owns (`UnsafeCell`, `MaybeUninit` inside a vstd `PCell`) lend nothing
    // when code that Verus does not verify returns them, also for a generic element type
    #[test] raw_ptr_handover_generic_pcell verus_code! {
        use vstd::prelude::*;
        use vstd::cell::PCell;
        fn make<V>() {
            let (c, p) = PCell::<V>::empty();
        }
    } => Ok(())
}

test_verify_one_file! {
    // a verified `Drop` impl whose parameters are in another order than the datatype's: its
    // summary applies to the impl's arguments
    #[test] raw_ptr_handover_summaries_drop_impl_param_order verus_code! {
        use vstd::prelude::*;
        #[verifier::external_body]
        fn log<T>(t: &T) opens_invariants none no_unwind {}
        pub struct S<A, B> { pub a: A, pub b: B }
        impl<B, A> Drop for S<A, B> {
            fn drop(&mut self) opens_invariants none no_unwind { log(&self.a); }
        }
        fn bad(p: *mut u8) { let _w = S { a: p, b: 0u8 }; } // FAILS
        fn ok(p: *mut u8) { let _w = S { a: 0u8, b: p }; }
    } => Err(err) => assert_handover_at(err, &["let _w = S { a: p, b: 0u8 }"])
}

test_verify_one_file! {
    // a raw associated type of a bound with a concrete self type counts for the type parameters
    // in the bound's trait arguments
    #[test] raw_ptr_handover_summaries_assoc_type_concrete_self verus_code! {
        use vstd::prelude::*;
        #[verifier::external_body]
        fn log<U>(u: U) {}
        pub trait Conv<T> { type Out; }
        pub struct H { pub x: u8 }
        impl Conv<H> for u8 { type Out = *mut u8; }
        impl Conv<u8> for u8 { type Out = u8; }
        fn via<T>(x: <u8 as Conv<T>>::Out) where u8: Conv<T> { log(x); }
        fn bad(p: *mut u8) { via::<H>(p); } // FAILS
        fn ok() { via::<u8>(5u8); }
    } => Err(err) => assert_handover_at(err, &["via::<H>(p)"])
}

test_verify_one_file! {
    // a type argument counts by what the callee's callers could do with it, a function item by
    // its signature, as for a direct call
    #[test] raw_ptr_handover_summaries_function_item_type_argument verus_code! {
        use vstd::prelude::*;
        #[verifier::external_body]
        fn log<X>(x: X) {}
        fn g<F>(f: F) { log(f); }
        fn get() -> *mut u8 { core::ptr::null_mut() }
        fn num() -> u8 { 0 }
        fn direct() { log(get); } // FAILS
        fn via_generic() { g(get); } // FAILS
        fn ok() { g(num); }
    } => Err(err) => assert_handover_at(err, &["fn direct()", "fn via_generic()"])
}

test_verify_one_file! {
    // the drop glue of a recursive `async fn`'s future, whose state holds its own type boxed
    #[test] raw_ptr_handover_recursive_async_drop verus_code! {
        use vstd::prelude::*;
        use core::pin::Pin;
        use core::future::Future;
        #[verifier::external_body]
        fn boxed<F: Future<Output = ()>>(f: F) -> Pin<Box<F>> { Box::pin(f) }
        #[verifier::exec_allows_no_decreases_clause]
        async fn rec(n: u8) {
            if n > 0 {
                let b = boxed(rec(n - 1));
                b.await;
            }
        }
    } => Ok(())
}

test_verify_one_file! {
    // a verified generic function item passed as a type argument: the impls of its bounds are
    // checked, also where no type argument holds a raw pointer
    #[test] raw_ptr_handover_function_item_type_argument verus_code! {
        use vstd::prelude::*;
        use std::cell::Cell;
        #[verifier::external_type_specification]
        #[verifier::external_body]
        #[verifier::reject_recursive_types(T)]
        pub struct ExCell<T: ?Sized>(Cell<T>);
        pub trait Mk { fn mk() -> Self; }
        pub struct LendRef { pub c: &'static Cell<*mut u8> }
        impl Mk for LendRef { #[verifier::external_body] fn mk() -> Self { unimplemented!() } }
        pub struct Plain { pub x: u8 }
        impl Mk for Plain { #[verifier::external_body] fn mk() -> Self { unimplemented!() } }
        fn make_it<T: Mk>() { let l = T::mk(); }
        fn apply<F: FnOnce()>(f: F) requires f.requires(()) { f(); }
        #[verifier::external_body]
        fn ext<F: FnOnce()>(f: F) { f() }
        fn via_apply() { apply(make_it::<LendRef>); } // FAILS
        fn via_ext() { ext(make_it::<LendRef>); } // FAILS
        fn ok() { apply(make_it::<Plain>); ext(make_it::<Plain>); }
    } => Err(err) => assert_handover_at(err, &["apply(make_it::<LendRef>)", "ext(make_it::<LendRef>)"])
}
