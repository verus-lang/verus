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
    // a `dyn` value hides its type, so it counts as holding a raw pointer whatever its trait's
    // methods say: the code that gets it can cast its data pointer back to the type that verified
    // code made it from (`Plain` has no method that mentions a raw pointer)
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
        fn bad_plain(a: NoPtr) { ext_plain(Box::new(a)); } // FAILS
    } => Err(err) => assert_handover_at(err, &["ext(Box::new(a))", "ext_plain(Box::new(a))"])
}

test_verify_one_file! {
    // a `dyn` value of any trait, anywhere in an argument, counts as holding a raw pointer (here a
    // vstd atomic behind the value, which `H` holds by reference): behind references, in a `Box`,
    // a container, a type argument, a tuple, a field
    #[test] raw_ptr_handover_dyn_value_hides_cell verus_code! {
        use vstd::prelude::*;
        use vstd::atomic::*;
        pub trait Call { fn call(&self) -> u8; }
        pub struct H<'a> { pub a: &'a PAtomicU8 }
        impl<'a> Call for H<'a> { fn call(&self) -> u8 { 0 } }
        pub struct Wrap<'a> { pub d: Box<dyn Call + 'a> }
        #[verifier::external_body]
        fn poke_ref(f: &dyn Call) {}
        #[verifier::external_body]
        fn poke_box(f: Box<dyn Call + '_>) {}
        #[verifier::external_body]
        fn poke_vec(f: Vec<Box<dyn Call + '_>>) {}
        #[verifier::external_body]
        fn poke_tuple(f: (u8, Option<&dyn Call>)) {}
        #[verifier::external_body]
        fn poke_field(f: Wrap<'_>) {}
        fn t1(a: &PAtomicU8) { let h = H { a }; poke_ref(&h); } // FAILS
        fn t2(a: &PAtomicU8) { let b: Box<dyn Call + '_> = Box::new(H { a }); poke_box(b); } // FAILS
        fn t3(a: &PAtomicU8) { let v: Vec<Box<dyn Call + '_>> = vec![Box::new(H { a })]; poke_vec(v); } // FAILS
        fn t4(a: &PAtomicU8) { let h = H { a }; poke_tuple((1, Some(&h))); } // FAILS
        fn t5(a: &PAtomicU8) { poke_field(Wrap { d: Box::new(H { a }) }); } // FAILS
    } => Err(err) => assert_handover_at(err, &[
        "poke_ref(&h)", "poke_box(b)", "poke_vec(v)", "poke_tuple(", "poke_field(Wrap",
    ])
}

test_verify_one_file! {
    // the same with a raw pointer behind the `dyn` value (the control: `H` holds `*mut u8`)
    #[test] raw_ptr_handover_dyn_value_hides_raw_ptr verus_code! {
        use vstd::prelude::*;
        pub trait Call { fn call(&self) -> u8; }
        pub struct H { pub p: *mut u8 }
        impl Call for H { fn call(&self) -> u8 { 0 } }
        #[verifier::external_body]
        fn poke(f: &dyn Call) {}
        #[verifier::external_body]
        fn poke_box(f: Box<dyn Call>) {}
        fn t1(p: *mut u8) { let h = H { p }; poke(&h); } // FAILS
        fn t2(p: *mut u8) { poke_box(Box::new(H { p })); } // FAILS
    } => Err(err) => assert_handover_at(err, &["poke(&h)", "poke_box(Box::new"])
}

test_verify_crates! {
    // a `dyn` value counts as holding a raw pointer for a function of another crate that Verus does
    // not verify, whatever its trait says (here a vstd atomic behind it); a verified function of
    // another crate may get one
    #[test] raw_ptr_handover_dyn_value_cross_crate [
        "a" => verus_code! {
            use vstd::prelude::*;
            use vstd::atomic::*;
            pub trait Call { fn call(&self) -> u8; }
            #[verifier::external_body]
            pub fn poke(f: &dyn Call) {}
            #[verifier::external_body]
            pub fn poke_box(f: Box<dyn Call + '_>) {}
            pub fn keep(f: &dyn Call) -> u8 { f.call() }
        },
        "b" => verus_code! {
            use vstd::prelude::*;
            use vstd::atomic::*;
            use a::*;
            pub struct H<'a> { pub a: &'a PAtomicU8 }
            impl<'a> Call for H<'a> { fn call(&self) -> u8 { 0 } }
            fn ok(x: &PAtomicU8) { let h = H { a: x }; let r = keep(&h); }
            fn bad1(x: &PAtomicU8) { let h = H { a: x }; poke(&h); } // FAILS
            fn bad2(x: &PAtomicU8) { poke_box(Box::new(H { a: x })); } // FAILS
        },
    ] => Err(err) => assert_handover_at(err, &["poke(&h)", "poke_box(Box::new"])
}

test_verify_one_file! {
    // a `dyn` value that stays in verified code is fine, and so are std's functions that take one
    // (a derived `Debug` hands `&dyn Debug` to `Formatter::debug_struct_field1_finish`: std cannot
    // name the hidden type)
    #[test] raw_ptr_handover_dyn_value_accepted verus_code! {
        use vstd::prelude::*;
        pub trait Call { fn call(&self) -> u8; }
        pub struct H { pub a: u8 }
        impl Call for H { fn call(&self) -> u8 { 0 } }
        #[derive(Debug)]
        pub struct D { pub a: u8 }
        fn verified(f: &dyn Call) -> u8 { f.call() }
        fn t1() -> u8 { let h = H { a: 1 }; verified(&h) }
        fn t2() -> u8 { let b: Box<dyn Call> = Box::new(H { a: 1 }); b.call() }
    } => Ok(())
}

test_verify_one_file! {
    // a std datatype that hides a type-erased pointer (a `*const ()`, a `dyn` value or a function
    // pointer in a field, at any depth: `Waker`, `Context`, `fmt::Arguments`) counts as holding a
    // raw pointer: `Waker::from(Arc<W>)` erases the `Arc`, and `Waker::data` gives the pointer
    // back to whoever gets the `&Waker`
    #[test] raw_ptr_handover_std_erased_pointer verus_code! {
        use vstd::prelude::*;
        use vstd::atomic::*;
        use std::sync::Arc;
        use std::task::{Context, Wake, Waker};
        #[verifier::external_type_specification]
        #[verifier::external_body]
        pub struct ExWaker(Waker);
        #[verifier::external_trait_specification]
        pub trait ExWake { type ExternalTraitSpecificationFor: Wake; fn wake(self: Arc<Self>); }
        pub assume_specification<W: Wake + Send + Sync + 'static>[ <Waker as From<Arc<W>>>::from ](a: Arc<W>) -> Waker;
        pub struct H { pub a: Arc<PAtomicU8> }
        impl Wake for H { fn wake(self: Arc<Self>) {} }
        #[verifier::external_body]
        fn poke_waker(w: &Waker) {}
        #[verifier::external_body]
        fn poke_context(c: &mut Context<'_>) {}
        #[verifier::external_body]
        fn poke_arguments(a: core::fmt::Arguments<'_>) {}
        fn t1(a: Arc<PAtomicU8>) {
            let w: Waker = Waker::from(Arc::new(H { a }));
            poke_waker(&w); // FAILS
        }
        fn t2(c: &mut Context<'_>) { poke_context(c); } // FAILS
        fn t3() { poke_arguments(format_args!("{}", 1u8)); } // FAILS
    } => Err(err) => assert_handover_at(err, &["poke_waker(&w)", "poke_context(c)", "poke_arguments("])
}

test_verify_one_file! {
    // a `Context` counts as received, and is not handed over, only where an executor that Verus
    // does not verify supplies it: the `cx` of a verified `Future::poll` impl that passes it on
    // to `poll` calls, the resume argument of an `async` body (as in `.await`). Any other
    // `Context` (a helper's or a closure's parameter, a field of a parameter, the result of
    // `Context::from_waker`) counts as made, and so does a call of `poll` with one, also of a
    // `poll` that Verus verifies: it passes the `Context` on unchecked
    #[test] raw_ptr_handover_poll_context verus_code! {
        use vstd::prelude::*;
        use std::future::Future;
        use std::pin::Pin;
        use std::task::{Context, Poll, Waker};
        #[verifier::external_type_specification]
        #[verifier::external_body]
        pub struct ExWaker(Waker);
        pub assume_specification<'a>[ Context::<'a>::from_waker ](w: &'a Waker) -> Context<'a>;
        pub struct F;
        #[verifier::external]
        impl Future for F {
            type Output = u8;
            fn poll(self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<u8> { Poll::Ready(1) }
        }
        pub struct V;
        impl Future for V {
            type Output = u8;
            fn poll(self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<u8> {
                let mut f = F;
                let r = Pin::new(&mut f).poll(cx);
                proof { admit(); }
                r
            }
        }
        pub struct S<'a> { pub cx: Context<'a> }
        async fn add(a: u8) -> u8 { a }
        async fn twice(a: u8) -> u8 { let x = add(a).await; add(x).await }
        fn helper(cx: &mut Context<'_>, p: Pin<&mut F>) {
            let _ = p.poll(cx); // FAILS
        }
        fn helper_struct(s: &mut S<'_>, p: Pin<&mut F>) {
            let _ = p.poll(&mut s.cx); // FAILS
        }
        fn closure(w: &Waker, p: Pin<&mut F>) {
            let c = |cx: &mut Context<'_>, q: Pin<&mut F>| { let _ = q.poll(cx); }; // FAILS
            let mut cx = Context::from_waker(w);
            c(&mut cx, p);
        }
        fn bad(w: &Waker, p: Pin<&mut F>) {
            let mut cx = Context::from_waker(w);
            let _ = p.poll(&mut cx); // FAILS
        }
        fn bad_verified_poll(w: &Waker) {
            let mut cx = Context::from_waker(w);
            let mut v = V;
            let _ = Pin::new(&mut v).poll(&mut cx); // FAILS
        }
        fn bad_async_body(w: &Waker) {
            let mut cx = Context::from_waker(w);
            let mut fut = add(1);
            let _ = unsafe { Pin::new_unchecked(&mut fut) }.poll(&mut cx); // FAILS
        }
    } => Err(err) => assert_handover_at(err, &["p.poll(cx)", "p.poll(&mut s.cx)", "q.poll(cx)", "p.poll(&mut cx)", "Pin::new(&mut v).poll(&mut cx)", "unsafe { Pin::new_unchecked(&mut fut) }.poll(&mut cx)"])
}

test_verify_crates! {
    // the instance check takes the received `Context` as the verification pass does: the `.await`
    // of a future that Verus does not verify, in an instance of a verified generic `async` function,
    // passes on the resume argument and is accepted
    #[test] raw_ptr_handover_poll_context_instance_cross_crate [
        "a" => verus_code! {
            use vstd::prelude::*;
            use std::future::Future;
            use std::pin::Pin;
            use std::task::{Context, Poll};
            pub struct F;
            #[verifier::external]
            impl Future for F {
                type Output = u8;
                fn poll(self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<u8> { Poll::Ready(1) }
            }
            pub async fn run<T>(t: T) -> u8 { F.await }
        },
        "b" => verus_code! {
            use vstd::prelude::*;
            fn ok(x: *mut u8) { let _f = a::run(x); }
        },
    ] => Ok(())
}

test_verify_one_file! {
    // the `Context` that a verified `poll` impl or `async` body received is checked where it is
    // received, whether or not the body polls: writing through it, keeping it, or passing it to
    // anything but a `poll` call is rejected. Shared uses (`cx.waker()`, `wake_by_ref`) are accepted
    #[test] raw_ptr_handover_poll_context_received_confined verus_code! {
        use vstd::prelude::*;
        use std::future::Future;
        use std::pin::Pin;
        use std::task::{Context, Poll, Waker};
        #[verifier::external_type_specification]
        #[verifier::external_body]
        pub struct ExWaker(Waker);
        pub assume_specification<'a>[ Context::<'a>::from_waker ](w: &'a Waker) -> Context<'a>;
        pub assume_specification<'a>[ Context::<'a>::waker ](cx: &Context<'a>) -> &'a Waker;
        pub assume_specification[ Waker::wake_by_ref ](w: &Waker);
        pub struct B { pub w: &'static Waker }
        impl Future for B {
            type Output = ();
            fn poll(self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<()> {
                let this = self.get_mut();
                *cx = Context::from_waker(this.w); // FAILS
                Poll::Ready(())
            }
        }
        fn overwrite(cx: &mut Context<'_>, w: &'static Waker) {
            *cx = Context::from_waker(w);
        }
        pub struct C { pub w: &'static Waker }
        impl Future for C {
            type Output = ();
            fn poll(self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<()> {
                let this = self.get_mut();
                overwrite(cx, this.w); // FAILS
                Poll::Ready(())
            }
        }
        pub struct D;
        impl Future for D {
            type Output = ();
            fn poll(self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<()> {
                cx.waker().wake_by_ref();
                Poll::Pending
            }
        }
        async fn awaits_d() { D.await; }
    } => Err(err) => assert_handover_at(err, &["*cx = Context::from_waker(this.w)", "overwrite(cx, this.w)", "*cx = Context::from_waker(w)"])
}

test_verify_one_file! {
    // a verified function that is not a root and has a parameter that holds a `&mut Context` (also
    // in a field, a tuple, a reference, a trait impl method) is checked like a received `Context`,
    // whoever calls it: unverified code can call it with the executor's `Context`. Writing through
    // it, keeping it, or passing it on to anything but a `poll` call is rejected; shared uses are
    // accepted (a `poll` call with it is rejected as before: it counts as a made `Context`)
    #[test] raw_ptr_handover_context_param_confined verus_code! {
        use vstd::prelude::*;
        use std::future::Future;
        use std::pin::Pin;
        use std::task::{Context, Poll, Waker};
        #[verifier::external_type_specification]
        #[verifier::external_body]
        pub struct ExWaker(Waker);
        pub assume_specification<'a>[ Context::<'a>::from_waker ](w: &'a Waker) -> Context<'a>;
        pub assume_specification<'a>[ Context::<'a>::waker ](cx: &Context<'a>) -> &'a Waker;
        pub assume_specification[ Waker::wake_by_ref ](w: &Waker);
        pub struct S<'a, 'b> { pub cx: &'a mut Context<'b> }
        pub trait Over { fn over(c: &mut Context<'_>, w: &'static Waker); }
        pub struct O;
        impl Over for O {
            fn over(c: &mut Context<'_>, w: &'static Waker) {
                *c = Context::from_waker(w); // FAILS
            }
        }
        fn in_field(s: S<'_, '_>, w: &'static Waker) {
            *s.cx = Context::from_waker(w); // FAILS
        }
        fn in_tuple(t: (u8, &mut Context<'_>), w: &'static Waker) {
            *t.1 = Context::from_waker(w); // FAILS
        }
        fn swaps<'a, 'b>(c: &mut Context<'a>, d: &mut Context<'a>) {
            std::mem::swap(c, d); // FAILS
        }
        fn shared(c: &mut Context<'_>) { c.waker().wake_by_ref(); }
        fn shared_in_field(s: S<'_, '_>) { s.cx.waker().wake_by_ref(); }
    } => Err(err) => assert_handover_at(err, &["*c = Context::from_waker(w)", "*s.cx = Context::from_waker(w)", "*t.1 = Context::from_waker(w)", "std::mem::swap(c, d)"])
}

test_verify_one_file! {
    // a `Waker` that stays in verified code and goes to std, ordinary formatting and async code
    // are accepted
    #[test] raw_ptr_handover_std_erased_pointer_accepted verus_code! {
        use vstd::prelude::*;
        use std::task::Waker;
        #[verifier::external_type_specification]
        #[verifier::external_body]
        pub struct ExWaker(Waker);
        pub assume_specification[ Waker::noop ]() -> &'static Waker;
        pub assume_specification[ Waker::wake_by_ref ](w: &Waker);
        fn keep(w: &Waker) { w.wake_by_ref(); }
        fn t1() { let w = Waker::noop(); keep(w); }
        #[derive(Debug)]
        pub struct D { pub a: u8 }
        #[verifier::external_body]
        fn show(x: u8) { println!("{} {:?}", x, Some(x)); }
        fn t2(x: u8) { show(x); }
        async fn add(a: u8) -> u8 { a }
        async fn twice(a: u8) -> u8 { let x = add(a).await; add(x).await }
        // (a `Backtrace` is not marked: it holds only addresses that std captured, in a `Vec`,
        // whose type argument is not followed)
        #[verifier::external_type_specification]
        #[verifier::external_body]
        pub struct ExBacktrace(std::backtrace::Backtrace);
        #[verifier::external_body]
        fn show_backtrace(b: &std::backtrace::Backtrace) { println!("{}", b); }
        fn t3(b: &std::backtrace::Backtrace) { show_backtrace(b); }
    } => Ok(())
}

test_verify_one_file! {
    // a callee that takes a permission or claims `writes_no_tracked_memory` may not get a `dyn` value
    // either, by reference or by value, nor return one or pass one to a callback: the hidden type
    // may be a `Cell` that it writes a place into, or a type whose `Drop` impl gets a place, as for
    // `&Cell<*mut u8>`
    #[test] raw_ptr_handover_dyn_value_trusted_callee verus_code! {
        use vstd::prelude::*;
        use vstd::raw_ptr::*;
        pub trait Call { fn call(&self) -> u8; }
        pub struct H { pub a: u8 }
        impl Call for H { fn call(&self) -> u8 { 0 } }
        #[verifier::external_body]
        fn takes_perm(Tracked(perm): Tracked<&PointsTo<u8>>, f: &dyn Call) {}
        #[verifier::external_body]
        fn mk(Tracked(perm): Tracked<&PointsTo<u8>>) -> Box<dyn Call> { unimplemented!() }
        #[verifier::external_body]
        fn with_call<F: Fn(&dyn Call)>(Tracked(perm): Tracked<&PointsTo<u8>>, f: F) {}
        #[verifier::external_body]
        fn takes_box(Tracked(perm): Tracked<&PointsTo<u8>>, f: Box<dyn Call>) {}
        fn t3(Tracked(perm): Tracked<&PointsTo<u8>>) { let h = H { a: 1 }; takes_perm(Tracked(perm), &h); } // FAILS
        fn t6(Tracked(perm): Tracked<&PointsTo<u8>>) { takes_box(Tracked(perm), Box::new(H { a: 1 })); } // FAILS
        fn t4(Tracked(perm): Tracked<&PointsTo<u8>>) { let b = mk(Tracked(perm)); } // FAILS
        fn t5(Tracked(perm): Tracked<&PointsTo<u8>>) { with_call(Tracked(perm), |d: &dyn Call| {}); } // FAILS
    } => Err(err) => {
        assert_eq!(err.errors.len(), 4, "{:?}", err.errors);
        for e in err.errors.iter() {
            assert!(e.message.contains("which Verus does not verify"), "{}", e.message);
        }
    }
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
            assert!(e.message.contains(HANDOVER), "{}", e.message);
        }
    }
}

test_verify_one_file! {
    // a verified impl method that hands values of its own type parameter to unverified code, run
    // through a bound: the call in the generic function resolves to the method with the type
    // arguments of the instance, so `u8` is fine and a raw pointer is not
    #[test] raw_ptr_handover_summaries_through_bound verus_code! {
        use vstd::prelude::*;
        #[verifier::external_body]
        fn log<T>(t: T) {}
        pub struct Holder { pub p: *mut u8 }
        pub trait Put { fn put<U>(&self, u: U); }
        impl Put for Holder { fn put<U>(&self, u: U) { log(u); } }
        fn via<T: Put>(t: &T) { t.put(1u8); }
        fn via_arg<T: Put, U>(t: &T, u: U) { t.put(u); }
        fn ok(h: &Holder) { via(h); via_arg(h, 5u8); }
        fn bad(h: &Holder, p: *mut u8) { via_arg(h, p); } // FAILS
    } => Err(err) => assert_handover_at(err, &["via_arg(h, p)"])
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
    ] => Err(err) => assert_handover_at(err, &["a::g(p)"])
}

test_verify_crates! {
    // the instance check counts a `dyn` value as holding a raw pointer: a verified generic function
    // of another crate that hands its (unsized) type parameter to code that Verus does not verify
    // is rejected at the instance with `dyn Call` as the type argument, whatever the trait says (a
    // vstd atomic behind it); a verified one that hands nothing on is accepted
    #[test] raw_ptr_handover_dyn_value_instance_cross_crate [
        "a" => verus_code! {
            use vstd::prelude::*;
            pub trait Call { fn call(&self) -> u8; }
            #[verifier::external_body]
            fn log<T: ?Sized>(t: &T) {}
            pub fn g<T: ?Sized>(t: &T) { log(t); }
            pub fn id<T: ?Sized>(t: &T) -> &T { t }
        },
        "b" => verus_code! {
            use vstd::prelude::*;
            use vstd::atomic::*;
            use a::*;
            pub struct H<'a> { pub a: &'a PAtomicU8 }
            impl<'a> Call for H<'a> { fn call(&self) -> u8 { 0 } }
            fn ok(x: &PAtomicU8) { let h = H { a: x }; let d: &dyn Call = &h; let r = id(d); }
            fn bad(x: &PAtomicU8) { let h = H { a: x }; let d: &dyn Call = &h; g(d); } // FAILS
        },
    ] => Err(err) => assert_handover_at(err, &["g(d)"])
}

test_verify_crates! {
    // the instance check counts a std datatype that hides a pointer as holding one: a verified
    // function of another crate that hands its type parameter to code that Verus does not verify
    // is rejected at the instance with a `Waker` as the type argument; one that hands nothing on
    // is accepted
    #[test] raw_ptr_handover_std_erased_pointer_instance_cross_crate [
        "a" => verus_code! {
            use vstd::prelude::*;
            #[verifier::external_body]
            fn log<T: ?Sized>(t: &T) {}
            pub fn g<T: ?Sized>(t: &T) { log(t); }
            pub fn id<T: ?Sized>(t: &T) -> &T { t }
        },
        "b" => verus_code! {
            use vstd::prelude::*;
            use std::task::Waker;
            use a::*;
            #[verifier::external_type_specification]
            #[verifier::external_body]
            pub struct ExWaker(Waker);
            fn ok(w: &Waker) { let r = id(w); }
            fn bad(w: &Waker) { g(w); } // FAILS
        },
    ] => Err(err) => assert_handover_at(err, &["g(w)"])
}

test_verify_crates! {
    // a `Context` that verified code made counts at a call of `Future::poll` also where the
    // `poll` is a verified one of another crate, and where verified code of another crate made it;
    // a verified `poll` that passes its own `cx` on to another crate's `poll` is accepted
    #[test] raw_ptr_handover_poll_context_cross_crate [
        "a" => verus_code! {
            use vstd::prelude::*;
            use std::future::Future;
            use std::pin::Pin;
            use std::task::{Context, Poll, Waker};
            #[verifier::external_type_specification]
            #[verifier::external_body]
            pub struct ExWaker(Waker);
            pub assume_specification<'a>[ Context::<'a>::from_waker ](w: &'a Waker) -> Context<'a>;
            pub struct F;
            #[verifier::external]
            impl Future for F {
                type Output = u8;
                fn poll(self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<u8> { Poll::Ready(1) }
            }
            pub struct V;
            impl Future for V {
                type Output = u8;
                fn poll(self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<u8> {
                    let mut f = F;
                    let r = Pin::new(&mut f).poll(cx);
                    proof { admit(); }
                    r
                }
            }
            pub fn make<'a>(w: &'a Waker) -> Context<'a> { Context::from_waker(w) }
        },
        "b" => verus_code! {
            use vstd::prelude::*;
            use std::future::Future;
            use std::pin::Pin;
            use std::task::{Context, Poll, Waker};
            use a::*;
            pub struct W;
            impl Future for W {
                type Output = u8;
                fn poll(self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<u8> {
                    let mut v = V;
                    let r = Pin::new(&mut v).poll(cx);
                    proof { admit(); }
                    r
                }
            }
            fn bad_verified_poll(w: &Waker) {
                let mut cx = Context::from_waker(w);
                let mut v = V;
                let _ = Pin::new(&mut v).poll(&mut cx); // FAILS
            }
            fn bad_made_in_a(w: &Waker) {
                let mut cx = make(w);
                let mut f = F;
                let _ = Pin::new(&mut f).poll(&mut cx); // FAILS
            }
        },
    ] => Err(err) => assert_handover_at(err, &["Pin::new(&mut v).poll(&mut cx)", "Pin::new(&mut f).poll(&mut cx)"])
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
    // a future hands out a raw pointer as its `Output`, and holds the ones that it captured
    #[test] raw_ptr_handover_async_output verus_code! {
        use vstd::prelude::*;
        use core::future::Future;
        async fn get(p: *mut u8) -> *mut u8 { p }
        async fn unit(p: *mut u8) { }
        async fn plain(n: u8) { }
        #[verifier::external_body]
        fn ext_fut<F: Future<Output = *mut u8>>(f: F) {}
        #[verifier::external_body]
        fn ext_unit<F: Future<Output = ()>>(f: F) {}
        fn bad(p: *mut u8) { ext_fut(get(p)); } // FAILS
        fn captured(p: *mut u8) { ext_unit(unit(p)); } // FAILS
        fn ok(n: u8) { ext_unit(plain(n)); }
    } => Err(err) => assert_handover_at(err, &["ext_fut(get(p))", "ext_unit(unit(p))"])
}

test_verify_one_file! {
    // a future also holds a vstd cell that its `async fn` took as an argument (and keeps across an
    // `await`)
    #[test] raw_ptr_handover_async_cell_capture verus_code! {
        use vstd::prelude::*;
        use vstd::cell::pcell::PCell;
        use core::future::Future;
        #[verifier::external_body]
        async fn step(n: u8) {}
        async fn uses_cell(c: &PCell<u8>) { }
        async fn keeps_cell(n: u8) { let (c, Tracked(perm)) = PCell::new(n); step(n).await; let d = &c; }
        async fn plain(n: u8) { step(n).await; }
        #[verifier::external_body]
        fn ext_unit<F: Future<Output = ()>>(f: F) {}
        fn bad(c: &PCell<u8>) { ext_unit(uses_cell(c)); } // FAILS
        fn bad_kept(n: u8) { ext_unit(keeps_cell(n)); } // FAILS
        fn ok(n: u8) { ext_unit(plain(n)); }
    } => Err(err) => assert_handover_at(err, &["ext_unit(uses_cell(c))", "ext_unit(keeps_cell(n))"])
}

test_verify_one_file! {
    // a raw pointer that the body makes and keeps across an `await`, and one that an awaited inner
    // future holds as its argument (the outer future's own arguments hold none)
    #[test] raw_ptr_handover_async_saved_pointer verus_code! {
        use vstd::prelude::*;
        use core::future::Future;
        #[verifier::external_body]
        async fn step(n: u8) {}
        async fn keeps_ptr(n: u8) { let p: *mut u8 = core::ptr::null_mut(); step(n).await; let _q = p; }
        async fn inner(p: *mut u8) { step(1).await; }
        async fn outer(n: u8) { inner(core::ptr::null_mut()).await; }
        async fn keeps_plain(n: u8) { let m = n; step(n).await; let _q = m; }
        #[verifier::external_body]
        fn ext_unit<F: Future<Output = ()>>(f: F) {}
        fn bad_kept(n: u8) { ext_unit(keeps_ptr(n)); } // FAILS
        fn bad_inner(n: u8) { ext_unit(outer(n)); } // FAILS
        fn ok(n: u8) { ext_unit(keeps_plain(n)); }
    } => Err(err) => assert_handover_at(err, &["ext_unit(keeps_ptr(n))", "ext_unit(outer(n))"])
}

test_verify_one_file! {
    // the bound on futures of one `async` body counts the ones nested on a path: four wrappers of
    // plain data are accepted, so are five futures of one generic `async fn` side by side; five
    // nested wrappers are rejected (the bound assumes a raw pointer there)
    #[test] raw_ptr_handover_async_nesting_bound verus_code! {
        use vstd::prelude::*;
        use core::future::Future;
        #[verifier::external_body]
        async fn step(n: u8) {}
        async fn wrap<F: Future<Output = ()>>(f: F) { let _g = f; step(1).await; }
        async fn g<T>(t: T) {}
        #[verifier::external_body]
        fn ext_unit<F: Future<Output = ()>>(f: F) {}
        #[verifier::external_body]
        fn ext_any<F>(f: F) {}
        fn ok_siblings() { ext_any((g(1u8), g(1u16), g(1u32), g(1u64), g(1i8), g(1i16))); }
        fn ok_four() { ext_unit(wrap(wrap(wrap(wrap(step(1)))))); }
        fn bad_five() { ext_unit(wrap(wrap(wrap(wrap(wrap(step(1))))))); } // FAILS
    } => Err(err) => assert_handover_at(err, &["ext_unit(wrap(wrap(wrap(wrap(wrap(step(1)))))))"])
}

test_verify_one_file! {
    // a recursive `async fn` whose recursion instantiates itself with a bigger type: its future's
    // type grows without end, and the walk of its drop glue ends with an error (and does not
    // overflow the stack)
    #[test] raw_ptr_handover_async_polymorphic_recursion verus_code! {
        use vstd::prelude::*;
        use core::pin::Pin;
        use core::future::Future;
        #[verifier::external_body]
        fn boxed<F: Future<Output = ()>>(f: F) -> Pin<Box<F>> { Box::pin(f) }
        #[verifier::exec_allows_no_decreases_clause]
        async fn rec<T>(n: u8) {
            if n > 0 {
                let b = boxed(rec::<Vec<T>>(n - 1));
                b.await;
            }
        }
    } => Err(err) => {
        assert!(!err.errors.is_empty());
        for e in err.errors.iter() {
            assert!(
                e.message.contains("the drop glue of the types is nested too deeply")
                    || e.message.contains("handing a raw pointer to `boxed`"),
                "{}",
                e.message
            );
        }
    }
}

test_verify_crates! {
    // the future of another crate's `async fn` arrives as that crate's coroutine, and counts by
    // its state, which the crate's metadata gives: here a vstd cell that the body keeps across an
    // `await`, which an executor that Verus does not verify could read from the future's memory
    // while it is suspended. (This passes through the coroutine's saved types, not through the
    // branch for an opaque type of another crate: see `raw_ptr_handover_async_cross_crate_opaque`)
    #[test] raw_ptr_handover_async_cross_crate [
        "a" => verus_code! {
            use vstd::prelude::*;
            use vstd::cell::pcell::PCell;
            pub async fn step(n: u8) {}
            pub async fn keeps_cell(n: u8) { let (c, Tracked(perm)) = PCell::new(n); step(n).await; let d = &c; }
        },
        "b" => verus_code! {
            use vstd::prelude::*;
            use core::future::Future;
            #[verifier::external_body]
            fn ext_unit<F: Future<Output = ()>>(f: F) {}
            fn bad(n: u8) { ext_unit(a::keeps_cell(n)); } // FAILS
        },
    ] => Err(err) => assert_handover_at(err, &["ext_unit(a::keeps_cell(n))"])
}

test_verify_crates! {
    // the future of another crate's `async fn` that holds plain data only: accepted
    #[test] raw_ptr_handover_async_cross_crate_plain [
        "a" => verus_code! {
            pub async fn plain(n: u8) {}
            pub async fn generic<T>(t: T) {}
        },
        "b" => verus_code! {
            use vstd::prelude::*;
            use core::future::Future;
            #[verifier::external_body]
            fn ext_unit<F: Future<Output = ()>>(f: F) {}
            fn ok(n: u8) { ext_unit(a::plain(n)); ext_unit(a::generic(n)); }
        },
    ] => Ok(())
}

test_verify_crates! {
    // a future of this crate whose body awaits another crate's `async fn`: the saved type of the
    // future then holds that function's opaque `impl Future` type, whose body this crate does not
    // see, so the future counts as holding a raw pointer (even though it holds plain data only).
    // A future that awaits a type of this crate with plain data is accepted
    #[test] raw_ptr_handover_async_cross_crate_opaque [
        "a" => verus_code! {
            pub async fn step(n: u8) {}
        },
        "b" => verus_code! {
            use vstd::prelude::*;
            use core::future::Future;
            async fn local(n: u8) {}
            async fn awaits_local(n: u8) { local(n).await; }
            async fn awaits_other(n: u8) { a::step(n).await; }
            #[verifier::external_body]
            fn ext_unit<F: Future<Output = ()>>(f: F) {}
            fn ok(n: u8) { ext_unit(awaits_local(n)); }
            fn bad(n: u8) { ext_unit(awaits_other(n)); } // FAILS
        },
    ] => Err(err) => assert_handover_at(err, &["ext_unit(awaits_other(n))"])
}

test_verify_crates! {
    // a raw pointer that another crate's `async fn` keeps across an `await` of a future of a type
    // of that crate, and one that a generic `async fn` of that crate gets as an argument: rejected;
    // the same bodies with plain data are accepted
    #[test] raw_ptr_handover_async_cross_crate_pointer [
        "a" => verus_code! {
            use vstd::prelude::*;
            use core::future::Future;
            pub struct R;
            impl Future for R {
                type Output = ();
                #[verifier::external_body]
                fn poll(self: core::pin::Pin<&mut Self>, _cx: &mut core::task::Context<'_>) -> core::task::Poll<()> { core::task::Poll::Ready(()) }
            }
            pub fn rdy() -> R { R }
            pub async fn keeps_ptr(n: u8) { let p: *mut u8 = core::ptr::null_mut(); rdy().await; let _q = p; }
            pub async fn keeps_plain(n: u8) { let m = n; rdy().await; let _q = m; }
            pub async fn generic<T>(t: T) {}
        },
        "b" => verus_code! {
            use vstd::prelude::*;
            use core::future::Future;
            #[verifier::external_body]
            fn ext_unit<F: Future<Output = ()>>(f: F) {}
            fn bad_kept(n: u8) { ext_unit(a::keeps_ptr(n)); } // FAILS
            fn bad_generic(p: *mut u8) { ext_unit(a::generic(p)); } // FAILS
            fn ok_plain(n: u8) { ext_unit(a::keeps_plain(n)); ext_unit(a::generic(n)); }
        },
    ] => Err(err) => assert_handover_at(err, &["ext_unit(a::keeps_ptr(n))", "ext_unit(a::generic(p))"])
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
        fn bad(d: &dyn Sink<*mut u8>, p: *mut u8) { g(d, p); } // FAILS
        fn ok(h: &H3) { let d: &dyn Sink<u8> = h; g(d, 5u8); }
    } => Err(err) => assert_handover_at(err, &["g(d, p)"])
}

test_verify_one_file! {
    // the coercion that makes such a `dyn` value, in code with no type parameters
    #[test] raw_ptr_handover_dyn_trait_argument_coercion verus_code! {
        use vstd::prelude::*;
        pub struct H3 { pub x: u8 }
        pub trait Sink<U> { fn put2(&self, u: U); }
        impl<U> Sink<U> for H3 { #[verifier::external_body] fn put2(&self, u: U) { } }
        fn coerce(h: &H3) { let d: &dyn Sink<*mut u8> = h; } // FAILS
        fn ok(h: &H3) { let d: &dyn Sink<u8> = h; }
    } => Err(err) => assert_handover_at(err, &["let d: &dyn Sink<*mut u8> = h"])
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
        fn call_it<F: Fn()>(f: F) requires f.requires(()) { f(); }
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
        fn a<T>(t: T, n: u8) decreases n, 1int {
            if n > 0 { b(t, (n - 1) as u8); } else { log(t); }
        }
        fn b<T>(t: T, n: u8) decreases n, 2int {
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
        pub trait Mk { fn mk() -> Self opens_invariants none no_unwind; }
        impl Mk for *mut u8 { fn mk() -> Self { core::ptr::null_mut() } }
        impl Mk for u8 { fn mk() -> Self { 0 } }
        pub struct Wrap<T: Mk> { pub n: u8, pub m: core::marker::PhantomData<T> }
        impl<T: Mk> Drop for Wrap<T> {
            fn drop(&mut self) opens_invariants none no_unwind { let t = T::mk(); log(&t); }
        }
        fn bad() { let _w: Wrap<*mut u8> = Wrap { n: 0, m: core::marker::PhantomData }; } // FAILS
        fn ok() { let _w: Wrap<u8> = Wrap { n: 0, m: core::marker::PhantomData }; }
    } => Err(err) => assert_handover_at(err, &["let _w: Wrap<*mut u8> = Wrap"])
}

#[test]
// a crate built with `--no-lifetime` skips the hand-over check itself; a crate that uses its
// generic functions checks their instances, from the MIR of the functions
fn raw_ptr_handover_summaries_no_lifetime_cross_crate() {
    let a = verus_code! {
        use vstd::prelude::*;
        #[verifier::external_body]
        fn log<T>(t: T) {}
        pub fn g<T>(t: T) { log(t); }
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
    // a verified generic function that takes a permission is checked at its uses like any other
    // verified function: its body hands a value of type `U` to code that Verus does not verify
    #[test] raw_ptr_handover_verified_takes_permission verus_code! {
        use vstd::prelude::*;
        use vstd::raw_ptr::*;
        #[verifier::external_body]
        fn log<U>(u: U) { unsafe { let p: *mut u8 = std::mem::transmute_copy(&u); *p = 7; } }
        fn f<U>(p: *mut u8, Tracked(perm): Tracked<&mut PointsTo<u8>>, u: U)
            requires old(perm).ptr() == p, old(perm).is_init(),
            ensures final(perm).ptr() == p, final(perm).is_init(),
        {
            log(u);
        }
        fn bad(p: *mut u8, q: *mut u8, Tracked(perm): Tracked<&mut PointsTo<u8>>)
            requires old(perm).ptr() == p, old(perm).is_init(),
            ensures final(perm).ptr() == p, final(perm).is_init(),
        {
            f(p, Tracked(perm), q); // FAILS
        }
        fn ok(p: *mut u8, Tracked(perm): Tracked<&mut PointsTo<u8>>)
            requires old(perm).ptr() == p, old(perm).is_init(),
            ensures final(perm).ptr() == p, final(perm).is_init(),
        {
            f(p, Tracked(perm), 0u8);
        }
    } => Err(err) => assert_handover_at(err, &["f(p, Tracked(perm), q); // FAILS"])
}

test_verify_one_file! {
    // a verified generic function that takes a permission, used as a value, runs the impls of
    // its bounds like any other verified function
    #[test] raw_ptr_handover_verified_fn_item_takes_permission verus_code! {
        use vstd::prelude::*;
        use vstd::raw_ptr::*;
        pub trait Show { fn show(&self); }
        pub struct HR { pub p: *mut u8 }
        impl Show for HR {
            #[verifier::external_body]
            fn show(&self) { unsafe { *self.p = 7; } }
        }
        fn f<U: Show>(perm: Tracked<PointsTo<u8>>, u: U) { u.show(); }
        fn apply<F: FnOnce(Tracked<PointsTo<u8>>, HR)>(f: F, t: Tracked<PointsTo<u8>>, h: HR)
            requires f.requires((t, h))
        { f(t, h); }
        fn bad(p: *mut u8, t: Tracked<PointsTo<u8>>) {
            apply(f::<HR>, t, HR { p }); // FAILS
        }
    } => Err(err) => assert_handover_at(err, &["apply(f::<HR>, t, HR { p })"])
}

test_verify_one_file! {
    // `writes_no_tracked_memory` covers what the callee writes through the pointers it is handed:
    // a place that its result lends gets the check of any callee that Verus does not verify
    #[test] raw_ptr_handover_claim_result_lends verus_code! {
        use vstd::prelude::*;
        #[verifier::external_body]
        #[verifier::writes_no_tracked_memory]
        fn get(p: *mut u8) -> &'static mut *mut u8 { unimplemented!() }
        pub trait Slot { fn slot(&self) -> &'static mut *mut u8; }
        pub struct S { pub p: *mut u8 }
        impl Slot for S {
            #[verifier::external_body]
            #[verifier::writes_no_tracked_memory]
            fn slot(&self) -> &'static mut *mut u8 { unimplemented!() }
        }
        fn via<T: Slot>(t: &T) { let s = t.slot(); }
        fn apply<F: FnOnce(*mut u8) -> &'static mut *mut u8>(f: F, p: *mut u8) requires f.requires((p,)) { f(p); }
        fn bad_call(p: *mut u8) { let slot = get(p); } // FAILS
        fn bad_bound(p: *mut u8) { via(&S { p }); } // FAILS
        fn bad_fn_item(p: *mut u8) { apply(get, p); } // FAILS
        // (with the claim, a permission argument does not cover the result)
        #[verifier::external_body]
        #[verifier::writes_no_tracked_memory]
        fn get_with(p: *mut u8, Tracked(perm): Tracked<&vstd::raw_ptr::PointsTo<u8>>) -> &'static mut *mut u8 { unimplemented!() }
        fn bad_with_permission(p: *mut u8, Tracked(perm): Tracked<&vstd::raw_ptr::PointsTo<u8>>) {
            let slot = get_with(p, Tracked(perm)); // FAILS
        }
        // (a method's own type parameters count, as for a method that Verus does not verify)
        pub trait SlotOf { fn slot_of<U>(&self) -> &'static mut U; }
        pub struct SO { pub p: *mut u8 }
        impl SlotOf for SO {
            #[verifier::external_body]
            #[verifier::writes_no_tracked_memory]
            fn slot_of<U>(&self) -> &'static mut U { unimplemented!() }
        }
        fn via_of<T: SlotOf>(t: &T) { let s = t.slot_of::<u8>(); }
        fn bad_own_param(p: *mut u8) { via_of(&SO { p }); } // FAILS
        // (an atomic that the callee returns by value is owned by its caller, like a `Cell`)
        fn ok(p: *mut u8) { let (a, Tracked(perm)) = vstd::atomic::PAtomicPtr::new(p); }
    } => Err(err) => assert_handover_at(err, &["let slot = get(p)", "let s = t.slot()", "via(&S { p })", "apply(get, p)", "get_with(p, Tracked(perm))", "via_of(&SO { p })"])
}

test_verify_one_file! {
    // a verified generic `Drop` impl, and a verified generic function used as a value, run the
    // impls of their bounds: where they are used, the instantiation is checked too
    #[test] raw_ptr_handover_verified_generic_use verus_code! {
        use vstd::prelude::*;
        pub trait Show {
            fn show(&self) opens_invariants none no_unwind;
            fn show_static() opens_invariants none no_unwind;
        }
        pub struct HR { pub p: *mut u8 }
        impl Show for HR {
            #[verifier::external_body]
            fn show(&self) { unsafe { *self.p = 7; } }
            #[verifier::external_body]
            fn show_static() { }
        }
        pub struct Wrap<T: Show> { pub n: u8, pub m: core::marker::PhantomData<T> }
        impl<T: Show> Drop for Wrap<T> {
            fn drop(&mut self) opens_invariants none no_unwind { T::show_static(); }
        }
        fn bad_drop(p: *mut u8) {
            let w: Wrap<HR> = Wrap { n: 0, m: core::marker::PhantomData };
        } // FAILS
        fn show_it<T: Show>(t: T) { t.show(); }
        fn apply<F: FnOnce(HR)>(f: F, h: HR) requires f.requires((h,)) { f(h); }
        fn bad_fn_item(p: *mut u8) {
            apply(show_it::<HR>, HR { p }); // FAILS
        }
        pub struct Plain { pub x: u8 }
        impl Show for Plain { fn show(&self) { } fn show_static() { } }
        fn ok() { let w: Wrap<Plain> = Wrap { n: 0, m: core::marker::PhantomData }; }
    } => Err(err) => assert_handover_at(err, &["let w: Wrap<HR> = Wrap", "} // FAILS", "apply(show_it::<HR>"])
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
    // at the top (`Box<Cell<_>>`, `Vec<Cell<_>>`); a `Box` of a raw pointer behind a shared reference lends too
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
        fn t3() { let a = plain(); } // FAILS
        fn t4() { let c = vec_owned(); } // FAILS
        fn ok() { let b = opt(); }
    } => Err(err) => assert_handover_at(err, &["let s = boxed()", "let s = vecd()", "let a = plain()", "let c = vec_owned()"])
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
        pub trait Mk { fn mk() -> Self opens_invariants none no_unwind; }
        impl Mk for *mut u8 { fn mk() -> Self { core::ptr::null_mut() } }
        impl Mk for u8 { fn mk() -> Self { 0 } }
        pub struct S<A: Mk, B> { pub a: core::marker::PhantomData<A>, pub b: core::marker::PhantomData<B> }
        impl<B, A: Mk> Drop for S<A, B> {
            fn drop(&mut self) opens_invariants none no_unwind { let t = A::mk(); log(&t); }
        }
        fn bad() { let _w: S<*mut u8, u8> = S { a: core::marker::PhantomData, b: core::marker::PhantomData }; } // FAILS
        fn ok() { let _w: S<u8, *mut u8> = S { a: core::marker::PhantomData, b: core::marker::PhantomData }; }
    } => Err(err) => assert_handover_at(err, &["let _w: S<*mut u8, u8> = S"])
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
        fn via_generic() { g(get); } // FAILS
        fn ok() { g(num); }
    } => Err(err) => assert_handover_at(err, &["fn via_generic()"])
}

test_verify_one_file! {
    // the same, directly, in code with no type parameters
    #[test] raw_ptr_handover_function_item_direct verus_code! {
        use vstd::prelude::*;
        #[verifier::external_body]
        fn log<X>(x: X) {}
        fn get() -> *mut u8 { core::ptr::null_mut() }
        fn num() -> u8 { 0 }
        fn direct() { log(get); } // FAILS
        fn ok() { log(num); }
    } => Err(err) => assert_handover_at(err, &["fn direct()"])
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

test_verify_one_file! {
    // a generic function hands a value of its own type parameter to the method of a bound's impl:
    // the impl that the call runs is the one of the instance (`Wrapper<Spy>`, through its bound
    // `Spy: Inner`), whose impl method Verus does not verify
    #[test] raw_ptr_handover_postmono_param_through_bound verus_code! {
        use vstd::prelude::*;
        pub trait Inner { fn inner<V>(&self, v: V); }
        pub struct Spy { pub x: u8 }
        impl Inner for Spy {
            #[verifier::external_body]
            fn inner<V>(&self, v: V) {}
        }
        pub trait Tr { fn m<V>(&self, v: V); }
        pub struct Wrapper<A> { pub a: A }
        impl<A: Inner> Tr for Wrapper<A> { fn m<V>(&self, v: V) { self.a.inner(v); } }
        fn g<X: Tr, U>(x: &X, u: U) { x.m(u); }
        fn bad(p: *mut u8) { let w = Wrapper { a: Spy { x: 0 } }; g(&w, p); } // FAILS
        fn ok() { let w = Wrapper { a: Spy { x: 0 } }; g(&w, 5u8); }
    } => Err(err) => assert_handover_at(err, &["g(&w, p)"])
}

test_verify_one_file! {
    // a verified function hands a value of its type parameter to a method of a bound whose impl
    // the generic function's caller selects, through the type parameter that it passes on
    #[test] raw_ptr_handover_postmono_launder verus_code! {
        use vstd::prelude::*;
        pub trait Put { fn put_any<V>(&self, v: V); }
        pub struct H { pub x: u8 }
        impl Put for H {
            #[verifier::external_body]
            fn put_any<V>(&self, v: V) {}
        }
        fn helper<T: Put, V>(t: &T, v: V) { t.put_any(v); }
        fn g<T: Put>(t: &T, p: *mut u8) { helper(t, p); }
        fn bad(p: *mut u8) { let h = H { x: 0 }; g(&h, p); } // FAILS
        fn ok(p: *mut u8) { let h = H { x: 0 }; helper(&h, 5u8); }
    } => Err(err) => assert_handover_at(err, &["g(&h, p)"])
}

test_verify_one_file! {
    // the drop glue of a projection (`<P as Pick<U>>::B`), which a generic function drops, is the
    // `Drop` impl of the type that its instance selects: unverified, or verified and calling the
    // method of a bound
    #[test] raw_ptr_handover_postmono_drop_projection verus_code! {
        use vstd::prelude::*;
        pub struct Wrap<T> { pub t: T }
        impl<T> Drop for Wrap<T> {
            #[verifier::external_body]
            fn drop(&mut self) opens_invariants none no_unwind {}
        }
        pub trait FromU<U> { fn from_u(u: U) -> Self; }
        impl<U> FromU<U> for Wrap<U> { fn from_u(u: U) -> Self { Wrap { t: u } } }
        pub trait Pick<U> { type B: FromU<U>; }
        impl<U> Pick<U> for () { type B = Wrap<U>; }
        fn sink<U, P: Pick<U>>(u: U) { let _b = P::B::from_u(u); }
        fn bad(p: *mut u8) { sink::<*mut u8, ()>(p); } // FAILS
        fn ok() { sink::<u8, ()>(5u8); }
    } => Err(err) => assert_handover_at(err, &["sink::<*mut u8, ()>(p)"])
}

test_verify_one_file! {
    #[test] raw_ptr_handover_postmono_drop_projection_verified verus_code! {
        use vstd::prelude::*;
        pub trait Show { fn show(&self) opens_invariants none no_unwind; }
        pub trait Mk { fn mk() -> Self opens_invariants none no_unwind; }
        pub struct HR { pub p: *mut u8 }
        impl Show for HR {
            #[verifier::external_body]
            fn show(&self) {}
        }
        impl Mk for HR { fn mk() -> Self { HR { p: core::ptr::null_mut() } } }
        pub struct Wrap<T: Show + Mk> { pub m: core::marker::PhantomData<T> }
        impl<T: Show + Mk> Drop for Wrap<T> {
            fn drop(&mut self) opens_invariants none no_unwind { let t = T::mk(); t.show(); }
        }
        pub trait FromU<U> { fn from_u(u: U) -> Self; }
        impl FromU<*mut u8> for Wrap<HR> { fn from_u(u: *mut u8) -> Self { Wrap { m: core::marker::PhantomData } } }
        pub trait Pick<U> { type B: FromU<U>; }
        impl Pick<*mut u8> for () { type B = Wrap<HR>; }
        fn sink<U, P: Pick<U>>(u: U) { let _b = P::B::from_u(u); }
        fn bad(p: *mut u8) { sink::<*mut u8, ()>(p); } // FAILS
    } => Err(err) => assert_handover_at(err, &["sink::<*mut u8, ()>(p)"])
}

test_verify_one_file! {
    // the same, through a generic function that passes its type parameter on
    #[test] raw_ptr_handover_postmono_drop_projection_generic verus_code! {
        use vstd::prelude::*;
        #[verifier::external_body]
        fn log<T>(t: &T) opens_invariants none no_unwind {}
        pub trait Mk { fn mk() -> Self opens_invariants none no_unwind; }
        impl Mk for *mut u8 { fn mk() -> Self { core::ptr::null_mut() } }
        impl Mk for u8 { fn mk() -> Self { 0 } }
        pub struct Wrap<T: Mk> { pub m: core::marker::PhantomData<T> }
        impl<T: Mk> Drop for Wrap<T> {
            fn drop(&mut self) opens_invariants none no_unwind { let t = T::mk(); log(&t); }
        }
        pub trait FromU<U> { fn from_u(u: U) -> Self; }
        impl<U: Mk> FromU<U> for Wrap<U> { fn from_u(u: U) -> Self { Wrap { m: core::marker::PhantomData } } }
        pub trait Pick<U> { type B: FromU<U>; }
        impl<U: Mk> Pick<U> for () { type B = Wrap<U>; }
        fn sink<U: Mk, P: Pick<U>>(u: U) { let _b = P::B::from_u(u); }
        fn outer<U: Mk>(u: U) { sink::<U, ()>(u); }
        fn bad_direct(p: *mut u8) { sink::<*mut u8, ()>(p); } // FAILS
        fn bad_outer(p: *mut u8) { outer(p); } // FAILS
        fn ok() { outer(5u8); }
    } => Err(err) => assert_handover_at(err, &["sink::<*mut u8, ()>(p)", "outer(p)"])
}

test_verify_one_file! {
    // a recursive `async fn` whose recursion instantiates itself with a bigger type: the walk of
    // its drop glue ends with an error, and its future, whose type grows without end, counts as
    // holding a raw pointer where it is handed to code that Verus does not verify. Both errors
    // appear: the first from the walk of the drop glue, the second from the measure of the future
    #[test] raw_ptr_handover_postmono_polymorphic_recursion verus_code! {
        use vstd::prelude::*;
        use core::pin::Pin;
        use core::future::Future;
        #[verifier::external_body]
        fn boxed<F: Future<Output = ()>>(f: F) -> Pin<Box<F>> { Box::pin(f) }
        #[verifier::exec_allows_no_decreases_clause]
        async fn rec<T>(n: u8) {
            if n > 0 {
                let b = boxed(rec::<Vec<T>>(n - 1));
                b.await;
            }
        }
    } => Err(err) => {
        assert!(!err.errors.is_empty());
        for e in err.errors.iter() {
            assert!(
                e.message.contains("the drop glue of the types is nested too deeply")
                    || e.message.contains("handing a raw pointer to `boxed`"),
                "{}",
                e.message
            );
        }
        assert!(
            err.errors.iter().any(|e| e.message.contains("the drop glue of the types is nested too deeply"))
        );
        assert!(err.errors.iter().any(|e| e.message.contains("handing a raw pointer to `boxed`")));
    }
}

#[test]
// the MIR of another crate's generic function, compiled with optimizations, has small callees
// inlined, also ones that Verus does not verify: the inlined code is that function's, and the
// call is checked
fn raw_ptr_handover_postmono_inlined_unverified_cross_crate() {
    let a = verus_code! {
        use vstd::prelude::*;
        #[inline(always)]
        #[verifier::external_body]
        fn log<T>(t: T) { unsafe { let p: *mut u8 = std::mem::transmute_copy(&t); *p = 7; } }
        pub fn g<T>(t: T) { log(t); }
    };
    let b = verus_code! {
        use vstd::prelude::*;
        fn ok() { a::g(5u8); }
        fn bad(p: *mut u8) { a::g(p); } // FAILS
    };
    let result = verify_crates_with_crate_options(
        "raw_ptr_handover_postmono_inlined_unverified_cross_crate",
        vec![("a", None, a), ("b", None, b)],
        &[],
        &[("a", "-Copt-level=3")],
    );
    match result {
        Err(err) => assert_handover_at(err, &["a::g(p)"]),
        Ok(_) => panic!("expected the hand-over check to reject the use"),
    }
}

test_verify_crates! {
    // a trait method used as a function value (`Option::map(<W<*mut u8> as Tr>::m)`) is a
    // declaration with no MIR: the walk takes the impl that the arguments select, and the only
    // finding is the one in that impl (not that the crate has to be rebuilt)
    #[test] raw_ptr_handover_postmono_trait_method_fn_value_cross_crate [
        "a" => verus_code! {
            use vstd::prelude::*;
            pub trait Tr { fn m(&self); }
            pub struct W<U> { pub u: U }
            #[verifier::external_body]
            pub fn log<T>(t: &T) {}
            impl<U> Tr for W<U> { fn m(&self) { log(&self.u); } }
        },
        "b" => verus_code! {
            use vstd::prelude::*;
            fn ok(p: u8) { let w = a::W { u: p }; let _o = Some(&w).map(<a::W<u8> as a::Tr>::m); }
            fn bad(p: *mut u8) {
                let w = a::W { u: p };
                let _o = Some(&w).map(<a::W<*mut u8> as a::Tr>::m); // FAILS
            }
        },
    ] => Err(err) => assert_handover_at(err, &["Some(&w).map(<a::W<*mut u8>"])
}

test_verify_one_file! {
    // a verified generic function is checked at its own type parameters: the verified functions
    // that it uses with arguments that do not depend on them are instances to check
    #[test] raw_ptr_handover_postmono_generic_root verus_code! {
        use vstd::prelude::*;
        #[verifier::external_body]
        fn log<U>(u: U) { unsafe { let p: *mut u8 = std::mem::transmute_copy(&u); *p = 7; } }
        fn helper<U>(u: U) { log(u); }
        fn bad<T>(t: T, p: *mut u8) { helper(p); } // FAILS
        fn ok<T>(t: T) { helper(0u8); }
        fn ok_param<T>(t: T) { helper(t); }
    } => Err(err) => assert_handover_at(err, &["helper(p)"])
}

test_verify_one_file! {
    // a closure in a verified generic function is checked at the function's type parameters too
    #[test] raw_ptr_handover_postmono_generic_root_closure verus_code! {
        use vstd::prelude::*;
        #[verifier::external_body]
        fn log<U>(u: U) { unsafe { let p: *mut u8 = std::mem::transmute_copy(&u); *p = 7; } }
        fn helper<U>(u: U) { log(u); }
        fn bad<T>(t: T, p: *mut u8) {
            let f = |x: u8| { helper(p); }; // FAILS
            f(0u8);
        }
    } => Err(err) => assert_handover_at(err, &["helper(p)"])
}

const LOG_AND_ALLOC: &str = "
    #[verifier::external_body]
    pub fn log<U>(u: U) { unsafe { let p: *mut u8 = std::mem::transmute_copy(&u); *p = 7; } }
";

/// A function (with the signature `sig`, which returns `r: u8` and ensures `r == 5`) that writes 5
/// through a fresh pointer, runs `call` with the pointer `p` and reads it back
fn claim_five(sig: &str, call: &str) -> String {
    format!(
        "
        {sig} {{
            broadcast use vstd::layout::group_layout_axioms, vstd::layout::layout_of_primitives, vstd::layout::align_of_u8;
            assert(vstd::layout::size_of::<u8>() == 1);
            assert(vstd::layout::align_of::<u8>() == 1);
            let (p, Tracked(raw), Tracked(dealloc)) = vstd::raw_ptr::allocate(1, 1);
            let tracked mut perm: vstd::raw_ptr::PointsTo<u8> = raw.into_typed::<u8>(p.addr());
            let p: *mut u8 = p;
            vstd::raw_ptr::ptr_mut_write(p, Tracked(&mut perm), 5);
            {call}
            let v = vstd::raw_ptr::ptr_mut_read(p, Tracked(&mut perm));
            v
        }}
        "
    )
}

fn crate_code(body: &str) -> String {
    format!("use vstd::prelude::*;\nverus! {{\n{body}\n}}\n")
}

#[test]
// rustc replaces a closure that captures nothing by a zero-sized constant in another crate's
// optimized MIR (also without optimizations): the call of the closure queues it
fn raw_ptr_handover_postmono_zst_closure_cross_crate() {
    let a = crate_code(&format!(
        "{LOG_AND_ALLOC} pub fn run<U>(u: U) {{ let f = |x: U| {{ log(x); }}; f(u); }}"
    ));
    let b = crate_code(&claim_five("fn bad() -> (r: u8) ensures r == 5", "a::run(p); // FAILS"));
    match verify_crates_with_crate_options(
        "raw_ptr_handover_postmono_zst_closure_cross_crate",
        vec![("a", None, a), ("b", None, b)],
        &[],
        &[],
    ) {
        Err(err) => assert_handover_at(err, &["a::run(p)"]),
        Ok(_) => panic!("expected the hand-over check to reject the use"),
    }
}

#[test]
// the facts cover the functions of the imported crates that the local crate does not mention
// (`a::k`, which `a::g` calls, is verified and hands its pointer on)
fn raw_ptr_handover_postmono_unmentioned_verified_function() {
    let a = crate_code(&format!(
        "{LOG_AND_ALLOC} pub fn helper<U>(u: U) {{ log(u); }} {} pub fn g<T>(t: T) -> (r: u8) ensures r == 5 {{ k(t) }}",
        claim_five("pub fn k<T>(t: T) -> (r: u8) ensures r == 5", "helper(p);")
    ));
    let b = crate_code("fn bad() -> (r: u8) ensures r == 5 { a::g(0u8) } // FAILS");
    match verify_crates_with_crate_options(
        "raw_ptr_handover_postmono_unmentioned_verified_function",
        vec![("a", None, a), ("b", None, b)],
        &[],
        // (crate a is not checked by itself)
        &[("a", "--no-lifetime")],
    ) {
        Err(err) => assert_handover_at(err, &["a::g(0u8)"]),
        Ok(_) => panic!("expected the hand-over check to reject the use"),
    }
}

#[test]
// a verified function that the local crate does not mention is verified: its instance with a raw
// pointer is accepted where nothing is handed to code that Verus does not verify
fn raw_ptr_handover_postmono_unmentioned_verified_function_ok() {
    let a = crate_code(
        "pub fn id<U>(u: U) -> (r: U) ensures r == u { u } pub fn g<T>(t: T) -> (r: T) ensures r == t { id(t) }",
    );
    let b = crate_code("fn ok(p: *mut u8) -> (q: *mut u8) ensures q == p { a::g(p) }");
    let r = verify_crates_with_crate_options(
        "raw_ptr_handover_postmono_unmentioned_verified_function_ok",
        vec![("a", None, a), ("b", None, b)],
        &[],
        &[],
    );
    assert!(
        r.is_ok(),
        "{:?}",
        r.err().map(|e| e.errors.iter().map(|e| e.message.clone()).collect::<Vec<_>>())
    );
}

#[test]
// code that rustc inlined from an `external_body` closure into another crate's generic function:
// the closure has no `fn_sig`
fn raw_ptr_handover_postmono_inlined_closure_cross_crate() {
    let a = crate_code(
        "#[verifier::external_body]
        pub fn mk() -> (f: impl Fn(u8) -> u8) ensures forall|x: u8| #[trigger] f.requires((x,))
        { |x: u8| x.wrapping_add(1) }
        pub fn g<T>(t: T) -> u8 { let f = mk(); f(3) }",
    );
    let b = crate_code("fn ok() -> u8 { a::g(0u8) }");
    let r = verify_crates_with_crate_options(
        "raw_ptr_handover_postmono_inlined_closure_cross_crate",
        vec![("a", None, a), ("b", None, b)],
        &[],
        &[("a", "-Copt-level=3")],
    );
    assert!(
        r.is_ok(),
        "{:?}",
        r.err().map(|e| e.errors.iter().map(|e| e.message.clone()).collect::<Vec<_>>())
    );
}

#[test]
// a chain of 13 `async fn`s, each awaiting the next: not a type that grows
fn raw_ptr_handover_postmono_deep_await() {
    let mut body = String::from("async fn a13() -> u8 { 0 }\n");
    for i in (0..13).rev() {
        body += &format!("async fn a{i}() -> u8 {{ a{}().await }}\n", i + 1);
    }
    let r = verify_one_file("raw_ptr_handover_postmono_deep_await", crate_code(&body), &[]);
    assert!(
        r.is_ok(),
        "{:?}",
        r.err().map(|e| e.errors.iter().map(|e| e.message.clone()).collect::<Vec<_>>())
    );
}

#[test]
// a chain of 140 distinct generic functions: each is on the chain once
fn raw_ptr_handover_postmono_long_chain() {
    let mut body = String::from("fn g140<T>(t: T) {}\n");
    for i in (0..140).rev() {
        body += &format!("fn g{i}<T>(t: T) {{ g{}(t); }}\n", i + 1);
    }
    body += "fn root() { g0(0u8); }\n";
    let r = verify_one_file("raw_ptr_handover_postmono_long_chain", crate_code(&body), &[]);
    assert!(
        r.is_ok(),
        "{:?}",
        r.err().map(|e| e.errors.iter().map(|e| e.message.clone()).collect::<Vec<_>>())
    );
}

#[test]
// polymorphic recursion makes types that grow: the error is short and names the function
fn raw_ptr_handover_postmono_growing_instances() {
    let code = crate_code(
        "fn f<T>(t: T, n: u8) { if n > 0 { f::<(T, T)>((t, t), n - 1); } }
        fn root() { f(0u8, 3); }",
    );
    let code = code.replace(
        "fn f<T>(t: T, n: u8)",
        "#[verifier::exec_allows_no_decreases_clause]\nfn f<T: Copy>(t: T, n: u8)",
    );
    let err =
        verify_one_file("raw_ptr_handover_postmono_growing_instances", code, &[]).unwrap_err();
    assert!(!err.errors.is_empty());
    for e in err.errors.iter() {
        assert!(
            e.message.starts_with("Verus cannot follow the instantiations of `f`"),
            "{}",
            e.message
        );
        assert!(e.message.len() < 400, "{}", e.message.len());
        assert!(!e.message.contains("the pointer is handed over"), "{}", e.message);
        // (the advice about a permission does not apply to a limit)
        assert!(!e.rendered.contains("pass the pointer's permission"), "{}", e.rendered);
    }
}

const CALL_LOG: &str = "
    #[verifier::external_body]
    pub fn log<U>(u: U) { unsafe { let p: *mut u8 = std::mem::transmute_copy(&u); *p = 7; } }
    pub fn run<U>(u: U) { log(u); }
";

#[test]
// the metadata of a crate that Verus verifies has the MIR of its generic functions, also when
// only the metadata is built: the instance `a::run::<*mut u8>` hands its argument to `log`
fn raw_ptr_handover_postmono_metadata_has_mir() {
    let a = crate_code(CALL_LOG);
    let b = crate_code("fn bad(p: *mut u8) { a::run(p); } // FAILS");
    match verify_crates_with_crate_options(
        "raw_ptr_handover_postmono_metadata_has_mir",
        vec![("a", None, a), ("b", None, b)],
        &[],
        &[("a", "--emit=metadata")],
    ) {
        Err(err) => assert_handover_at(err, &["a::run(p)"]),
        Ok(_) => panic!("expected the hand-over check to reject the use"),
    }
}

#[test]
// a verified generic function with no MIR (its crate was built by a Verus that does not keep it)
// is an error naming the crate, also for types that hold no raw pointer
fn raw_ptr_handover_postmono_no_mir_fails_closed() {
    let a = crate_code(CALL_LOG);
    let b = crate_code("fn ok() { a::run(0u8); }");
    match verify_crates_with_crate_options(
        "raw_ptr_handover_postmono_no_mir_fails_closed",
        vec![("a", None, a), ("b", None, b)],
        &[],
        &[("a", "--no-lifetime"), ("a", "--emit=metadata")],
    ) {
        Err(err) => {
            assert!(!err.errors.is_empty());
            for e in err.errors.iter() {
                assert!(
                    e.message.contains("Verus cannot follow this use of `a::run`")
                        && e.message.contains("the crate `a`"),
                    "{}",
                    e.message
                );
            }
        }
        Ok(_) => panic!("expected an error: the MIR of `a::run` is not available"),
    }
}

#[test]
// the erased compilation does not start unless it reads and parses the facts that the verification
// pass gives it (on its standard input): without them it would not check anything
fn raw_ptr_handover_postmono_facts_fail_closed() {
    use std::io::Write;
    let dir = verus_target_profile_dir()
        .parent()
        .unwrap()
        .join("test_inputs")
        .join("raw_ptr_handover_postmono_facts_fail_closed");
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("b.rs"), "pub fn f() {}\n").unwrap();
    let run = |stdin: &str| {
        let mut child = std::process::Command::new(verus_target_profile_dir().join("rust_verify"))
            .args(["--internal-erase-compile-driver", "0", "NoVstd", "", "1", "rustc"])
            .args(["--edition", "2021", "--crate-type=lib", "--out-dir"])
            .arg(&dir)
            .arg(dir.join("b.rs"))
            .env("RUSTC_BOOTSTRAP", "1")
            .stdin(std::process::Stdio::piped())
            .stdout(std::process::Stdio::piped())
            .stderr(std::process::Stdio::piped())
            .spawn()
            .unwrap();
        child.stdin.take().unwrap().write_all(stdin.as_bytes()).unwrap();
        let out = child.wait_with_output().unwrap();
        (out.status.success(), String::from_utf8_lossy(&out.stderr).to_string())
    };
    // (the control: well-formed facts)
    let (ok, stderr) = run(r#"{"version":1,"facts":[]}"#);
    assert!(ok, "{stderr}");
    for bad in [
        "",
        "garbage",
        r#"{"version":1,"facts":["#,
        r#"{"version":2,"facts":[]}"#,
        r#"{"version":1,"facts":[]} x"#,
        r#"{"version":1,"facts":[],"extra":1}"#,
    ] {
        let (ok, stderr) = run(bad);
        assert!(!ok, "accepted {bad:?}");
        assert!(
            stderr.contains("the erased compilation could not read the hand-over facts"),
            "{bad:?}: {stderr}"
        );
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// `claim::<T>` hands a value of `T::Out` to `log`, which is a raw pointer for `T = H`; nothing
/// that a verified function with no type parameters calls directly runs `claim::<H>`
const VIA_ASSOC: &str = "
    use vstd::raw_ptr::*;
    #[verifier::external_body]
    fn log<U>(u: U) opens_invariants none no_unwind { unsafe { let p: *mut u8 = std::mem::transmute_copy(&u); *p = 7; } }
    fn helper<U>(u: U) opens_invariants none no_unwind { log(u); }
    pub trait Has {
        type Out: Copy;
        spec fn addr(o: Self::Out) -> *mut u8;
        fn make() -> (r: (Self::Out, Tracked<PointsTo<u8>>))
            ensures r.1@.ptr() == Self::addr(r.0), r.1@.is_init(), r.1@.value() == 5
            opens_invariants none no_unwind;
        fn ptr(o: Self::Out) -> (r: *mut u8) ensures r == Self::addr(o) opens_invariants none no_unwind;
    }
    #[verifier::external_body]
    fn alloc5() -> (r: (*mut u8, Tracked<PointsTo<u8>>))
        ensures r.1@.ptr() == r.0, r.1@.is_init(), r.1@.value() == 5
        opens_invariants none no_unwind
    { let b = Box::into_raw(Box::new(5u8)); (b, Tracked::assume_new()) }
    pub struct H;
    impl Has for H {
        type Out = *mut u8;
        open spec fn addr(o: *mut u8) -> *mut u8 { o }
        fn make() -> (r: (*mut u8, Tracked<PointsTo<u8>>)) { alloc5() }
        fn ptr(o: *mut u8) -> (r: *mut u8) { o }
    }
    impl Clone for H { fn clone(&self) -> Self { H } }
    impl Copy for H {}
    fn claim<T: Has>() -> (r: u8) ensures r == 5 opens_invariants none no_unwind {
        let (o, Tracked(mut perm)) = T::make();
        helper(o);
        let p = T::ptr(o);
        ptr_mut_read(p, Tracked(&mut perm))
    }
    pub trait Tr { fn m(&self) -> (r: u8) ensures r == 5; }
    pub struct W<T> { pub t: T }
    impl<T: Has> Tr for W<T> { fn m(&self) -> (r: u8) { claim::<T>() } }
";

fn assert_via_assoc(name: &str, bad: &str, snippets: &[&str]) {
    let err = verify_one_file(name, crate_code(&format!("{VIA_ASSOC}\n{bad}")), &[])
        .expect_err("expected the hand-over check to reject the program");
    assert_handover_at(err, snippets);
}

#[test]
// code that Verus does not verify calls a method of a bound with a verified generic impl
fn raw_ptr_handover_postmono_unverified_runs_bound() {
    assert_via_assoc(
        "raw_ptr_handover_postmono_unverified_runs_bound",
        "#[verifier::external_body]
        fn ext<X: Tr>(x: &X) -> u8 { x.m() }
        fn bad() -> u8 { ext(&W { t: H }) }",
        &["ext(&W { t: H })"],
    );
}

#[test]
// code that Verus does not verify calls a method of a `dyn` value of a verified generic impl
fn raw_ptr_handover_postmono_unverified_runs_dyn() {
    assert_via_assoc(
        "raw_ptr_handover_postmono_unverified_runs_dyn",
        "#[verifier::external_body]
        fn ext(x: &dyn Tr) -> u8 { x.m() }
        fn bad() -> u8 { let w = W { t: H }; let d: &dyn Tr = &w; ext(d) }",
        &["let d: &dyn Tr = &w"],
    );
}

#[test]
// std runs a verified generic `Clone` impl (`Option::clone`)
fn raw_ptr_handover_postmono_std_runs_impl() {
    assert_via_assoc(
        "raw_ptr_handover_postmono_std_runs_impl",
        "pub struct C<T> { pub t: T }
        impl<T: Has + Copy> Clone for C<T> {
            fn clone(&self) -> (r: Self) { let v = claim::<T>(); C { t: self.t } }
        }
        fn bad() { let o: Option<C<H>> = Some(C { t: H }); let _c = o.clone(); }",
        &["o.clone()"],
    );
}

#[test]
// code that Verus does not verify calls a verified generic function
fn raw_ptr_handover_postmono_unverified_caller() {
    assert_via_assoc(
        "raw_ptr_handover_postmono_unverified_caller",
        "fn g<T: Has>() -> (r: u8) ensures r == 5 { claim::<T>() }
        #[verifier::external_body]
        fn ext() -> u8 { g::<H>() }",
        &["g::<H>()"],
    );
}

#[test]
// code that Verus does not verify gets a value whose type has a verified generic impl, as an
// argument (not a type argument)
fn raw_ptr_handover_postmono_unverified_argument() {
    assert_via_assoc(
        "raw_ptr_handover_postmono_unverified_argument",
        "#[verifier::external_body]
        fn ext(x: W<H>) -> u8 { x.m() }
        fn bad() -> u8 { ext(W { t: H }) }",
        &["x.m()"],
    );
}

#[test]
// code that Verus does not verify drops a value (an argument) whose verified generic `Drop` impl
// hands a raw pointer over
fn raw_ptr_handover_postmono_unverified_drops_argument() {
    assert_via_assoc(
        "raw_ptr_handover_postmono_unverified_drops_argument",
        "pub struct D<T: Has> { pub m: core::marker::PhantomData<T> }
        impl<T: Has> Drop for D<T> {
            fn drop(&mut self) opens_invariants none no_unwind { let v = claim::<T>(); }
        }
        #[verifier::external_body]
        fn consume(x: D<H>) { }
        fn bad() { consume(D { m: core::marker::PhantomData }); }",
        &["consume(D { m: core::marker::PhantomData })", "fn consume(x: D<H>) { }"],
    );
}

test_verify_one_file! {
    // a verified generic function whose type parameter is in a place that a function with the
    // claim lends: checked at its uses
    #[test] raw_ptr_handover_claim_result_lends_summary verus_code! {
        use vstd::prelude::*;
        #[verifier::external_body]
        #[verifier::writes_no_tracked_memory]
        fn slot<T>() -> &'static mut T { unimplemented!() }
        fn g<T: 'static>() { let s = slot::<T>(); }
        fn bad() { g::<*mut u8>(); } // FAILS
        fn ok() { g::<u8>(); }
    } => Err(err) => assert_handover_at(err, &["g::<*mut u8>()"])
}

#[test]
// a function item in the initializer of a static runs where the program reads the static
fn raw_ptr_handover_postmono_static_initializer() {
    let code = crate_code(&format!(
        "{VIA_ASSOC}\nfn g<T: Has>() -> (r: u8) ensures r == 5 {{ claim::<T>() }}"
    )) + "static F: fn() -> u8 = g::<H>;\n";
    let err = verify_one_file("raw_ptr_handover_postmono_static_initializer", code, &[])
        .expect_err("expected the hand-over check to reject the program");
    assert_handover_at(err, &["static F: fn() -> u8 = g::<H>;"]);
}

#[test]
// code that Verus does not verify and that only a function pointer reaches (no use in the walk
// leads to it) calls itself: the finding in the verified code that it runs is still reported
fn raw_ptr_handover_postmono_recursive_fn_pointer() {
    assert_via_assoc(
        "raw_ptr_handover_postmono_recursive_fn_pointer",
        "#[verifier::external]
        fn x<T: Has>(n: u8) -> u8 { if n == 0 { claim::<T>() } else { x::<T>(n - 1) } }
        #[verifier::external]
        pub fn entry() -> u8 { let f: fn(u8) -> u8 = x::<H>; f(1) }",
        &["log(u)"],
    );
}

#[test]
// the same through a `dyn` method of a recursive unverified generic impl
fn raw_ptr_handover_postmono_recursive_dyn_method() {
    assert_via_assoc(
        "raw_ptr_handover_postmono_recursive_dyn_method",
        "pub trait Run { fn run(&self, n: u8) -> u8; }
        pub struct R<T> { pub t: T }
        #[verifier::external]
        impl<T: Has> Run for R<T> {
            fn run(&self, n: u8) -> u8 { if n == 0 { claim::<T>() } else { self.run(n - 1) } }
        }
        #[verifier::external]
        pub fn entry() -> u8 { let b: Box<dyn Run> = Box::new(R { t: H }); b.run(1) }",
        &["log(u)"],
    );
}

#[test]
// a generic instance that rustc takes from the shared generics of another crate (here one that
// Verus does not check: `--no-lifetime`) is read from its MIR too
fn raw_ptr_handover_postmono_shared_generic_instance() {
    let a = crate_code(&format!(
        "{VIA_ASSOC}\npub fn g<T: Has>() -> (r: u8) ensures r == 5 {{ claim::<T>() }}"
    ));
    let c = crate_code("")
        + "pub fn ext2<T: a::Has>() -> u8 { a::g::<T>() }\npub fn use_it() -> u8 { ext2::<a::H>() }\n";
    let b = crate_code("") + "pub fn entry() -> u8 { c::ext2::<a::H>() }\n";
    match verify_crates_with_crate_options(
        "raw_ptr_handover_postmono_shared_generic_instance",
        vec![("a", None, a), ("c", Some(vec!["a"]), c), ("b", None, b)],
        &[],
        &[("c", "--no-lifetime")],
    ) {
        Err(err) => assert_handover_at(err, &["c::ext2::<a::H>()"]),
        Ok(_) => panic!("expected the hand-over check to reject the use"),
    }
}

#[test]
// the verification pass has the facts of the unpruned crates where the erased pass checks the
// verified code afterwards: a verified impl method that the crate does not mention is verified
fn raw_ptr_handover_postmono_unmentioned_impl_method() {
    let a = crate_code(
        "pub trait Tn { fn n(&self); }
        pub struct W<U> { pub u: U }
        impl<U> Tn for W<U> { fn n(&self) {} }
        pub fn call_n<T: Tn>(t: &T) { t.n() }",
    );
    let b = crate_code(
        "fn ok() -> (r: u8) ensures r == 5 { let w = a::W { u: core::ptr::null_mut::<u8>() }; a::call_n(&w); 5 }",
    );
    let r = verify_crates_with_crate_options(
        "raw_ptr_handover_postmono_unmentioned_impl_method",
        vec![("a", None, a), ("b", None, b)],
        &[],
        &[],
    );
    assert!(
        r.is_ok(),
        "{:?}",
        r.err().map(|e| e.errors.iter().map(|e| e.message.clone()).collect::<Vec<_>>())
    );
}

#[test]
// a post-monomorphization error in code that nothing runs (dead code) is rustc's to report in
// a build that generates that code only: a run that verifies only collects the same functions
fn raw_ptr_handover_postmono_dead_code_collection() {
    let code = crate_code("pub fn ok() -> (r: u8) ensures r == 5 { 5 }")
        + "struct Check<const N: usize>;
        impl<const N: usize> Check<N> { const POSITIVE: () = assert!(N > 0, \"N must be positive\"); }
        fn need_positive<const N: usize>() { let () = Check::<N>::POSITIVE; }
        #[allow(dead_code)]
        fn unused_zero() { need_positive::<0>() }
        pub fn used() { need_positive::<1>() }\n";
    let r = verify_one_file("raw_ptr_handover_postmono_dead_code_collection", code, &[]);
    assert!(
        r.is_ok(),
        "{:?}",
        r.err().map(|e| e.errors.iter().map(|e| e.message.clone()).collect::<Vec<_>>())
    );
}

test_verify_one_file! {
    // a finding reported at a use of a generic instance has its own advice (here the one about
    // the result of a function that Verus does not verify)
    #[test] raw_ptr_handover_postmono_use_keeps_help verus_code! {
        use vstd::prelude::*;
        #[verifier::external_body]
        #[verifier::writes_no_tracked_memory]
        fn slot<T>() -> &'static mut T { unimplemented!() }
        fn g<T: 'static>() { let s = slot::<T>(); }
        fn bad() { g::<*mut u8>(); } // FAILS
    } => Err(err) => {
        assert_handover_at(err.clone(), &["g::<*mut u8>()"]);
        for e in err.errors.iter() {
            assert!(e.rendered.contains("returns_permission_place"), "{}", e.rendered);
        }
    }
}

test_verify_one_file! {
    // a function that Verus does not verify and that takes a permission: its result gets the
    // check of any such function's (the permission does not say where the result points)
    #[test] raw_ptr_handover_permission_result_lends verus_code! {
        use vstd::prelude::*;
        use vstd::raw_ptr::*;
        #[verifier::external_body]
        fn get(p: *mut u8, Tracked(perm): Tracked<&PointsTo<u8>>) -> &'static mut *mut u8 { unimplemented!() }
        pub trait Slot { fn slot(&self, Tracked(perm): Tracked<&PointsTo<u8>>) -> &'static mut *mut u8; }
        pub struct S { pub p: *mut u8 }
        impl Slot for S {
            #[verifier::external_body]
            fn slot(&self, Tracked(perm): Tracked<&PointsTo<u8>>) -> &'static mut *mut u8 { unimplemented!() }
        }
        fn via<T: Slot>(t: &T, Tracked(perm): Tracked<&PointsTo<u8>>) { let s = t.slot(Tracked(perm)); }
        fn apply<F: FnOnce(*mut u8, Tracked<&PointsTo<u8>>) -> &'static mut *mut u8>(f: F, p: *mut u8, perm: Tracked<&PointsTo<u8>>)
            requires f.requires((p, perm))
        { f(p, perm); }
        fn bad_call(p: *mut u8, Tracked(perm): Tracked<&PointsTo<u8>>) { let slot = get(p, Tracked(perm)); } // FAILS
        fn bad_bound(p: *mut u8, Tracked(perm): Tracked<&PointsTo<u8>>) { via(&S { p }, Tracked(perm)); } // FAILS
        fn bad_fn_item(p: *mut u8, perm: Tracked<&PointsTo<u8>>) { apply(get, p, perm); } // FAILS
        // (a result that lends no place)
        #[verifier::external_body]
        fn len(p: *mut u8, Tracked(perm): Tracked<&PointsTo<u8>>) -> u8 { 0 }
        fn ok(p: *mut u8, Tracked(perm): Tracked<&PointsTo<u8>>) { let n = len(p, Tracked(perm)); }
    } => Err(err) => assert_handover_at(err, &["let slot = get(p, Tracked(perm))", "let s = t.slot(Tracked(perm))", "via(&S { p }, Tracked(perm))", "apply(get, p, perm)"])
}

test_verify_one_file! {
    // vstd's functions that return a borrow into the memory that their permission tracks claim
    // `returns_permission_place`: their results are accepted also for contents that hold a raw
    // pointer, or that have interior mutability and hold one
    #[test] raw_ptr_handover_vstd_permission_places verus_code! {
        use vstd::prelude::*;
        pub struct Node { pub next: vstd::atomic::PAtomicPtr<u8>, pub val: u64 }
        fn raw_ptr(p: *mut *mut u8, Tracked(perm): Tracked<&mut vstd::raw_ptr::PointsTo<*mut u8>>)
            requires old(perm).ptr() == p, old(perm).is_init()
        {
            let r = vstd::raw_ptr::ptr_mut_ref(p, Tracked(perm));
        }
        fn raw_ptr_shared(p: *mut *mut u8, Tracked(perm): Tracked<&vstd::raw_ptr::PointsTo<*mut u8>>)
            requires perm.ptr() == p, perm.is_init()
        {
            let r = vstd::raw_ptr::ptr_ref(p as *const *mut u8, Tracked(perm));
        }
        fn cell(c: &vstd::cell::PCell<*mut u8>, Tracked(perm): Tracked<&mut vstd::cell::PointsTo<*mut u8>>)
            requires c.id() == old(perm).id(), old(perm).is_init()
        {
            let r = c.borrow_mut(Tracked(perm));
        }
        fn cell2(c: &vstd::cell::pcell::PCell<*mut u8>, Tracked(perm): Tracked<&mut vstd::cell::pcell::PointsTo<*mut u8>>)
            requires c.id() == old(perm).id()
        {
            let r = c.borrow_mut(Tracked(perm));
        }
        fn raw_ptr_shared_interior(p: *mut Node, Tracked(perm): Tracked<&vstd::raw_ptr::PointsTo<Node>>)
            requires perm.ptr() == p, perm.is_init()
        {
            let r = vstd::raw_ptr::ptr_ref(p as *const Node, Tracked(perm));
        }
        fn raw_ptr_shared2(p: *mut *mut u8, Tracked(perm): Tracked<&vstd::raw_ptr::PointsTo<*mut u8>>)
            requires perm.ptr() == p, perm.is_init()
        {
            let r = vstd::raw_ptr::ptr_ref2(p as *const *mut u8, Tracked(perm));
        }
        fn raw_ptr_shared2_interior(p: *mut Node, Tracked(perm): Tracked<&vstd::raw_ptr::PointsTo<Node>>)
            requires perm.ptr() == p, perm.is_init()
        {
            let r = vstd::raw_ptr::ptr_ref2(p as *const Node, Tracked(perm));
        }
        fn cell_shared(c: &vstd::cell::PCell<Node>, Tracked(perm): Tracked<&vstd::cell::PointsTo<Node>>)
            requires c.id() == perm.id(), perm.is_init()
        {
            let r = c.borrow(Tracked(perm));
        }
        fn cell2_shared(c: &vstd::cell::pcell::PCell<Node>, Tracked(perm): Tracked<&vstd::cell::pcell::PointsTo<Node>>)
            requires c.id() == perm.id()
        {
            let r = c.borrow(Tracked(perm));
        }
    } => Ok(())
}

test_verify_one_file! {
    // the same function as vstd's `ptr_mut_ref` without the claim
    #[test] raw_ptr_handover_permission_place_needs_claim verus_code! {
        use vstd::prelude::*;
        use vstd::raw_ptr::*;
        #[verifier::external_body]
        fn my_ptr_mut_ref<T>(ptr: *mut T, Tracked(perm): Tracked<&mut PointsTo<T>>) -> &mut T { unsafe { &mut *ptr } }
        fn bad(p: *mut *mut u8, Tracked(perm): Tracked<&mut PointsTo<*mut u8>>) {
            let r = my_ptr_mut_ref(p, Tracked(perm)); // FAILS
        }
    } => Err(err) => assert_handover_at(err, &["let r = my_ptr_mut_ref(p, Tracked(perm))"])
}

test_verify_one_file! {
    #[test] raw_ptr_handover_permission_place_needs_unverified_body verus_code! {
        use vstd::prelude::*;
        #[verifier::returns_permission_place]
        fn f(p: *mut u8) {}
    } => Err(err) => assert_vir_error_msg(err, "`#[verifier::returns_permission_place]` is only allowed on")
}

test_verify_one_file_with_options! {
    #[test] raw_ptr_handover_permission_place_no_cheating ["--no-cheating"] => verus_code! {
        use vstd::prelude::*;
        #[verifier::returns_permission_place]
        #[verifier::external_body]
        fn f(p: *mut u8, Tracked(perm): Tracked<&vstd::raw_ptr::PointsTo<u8>>) {}
    } => Err(err) => assert_any_vir_error_msg(err, "`#[verifier::returns_permission_place]` not allowed with `--no-cheating`")
}

test_verify_one_file! {
    // the claim covers the place that the result's reference points to, not the places that the
    // referent lends: here the tracked memory holds a reference to a place that holds a raw pointer
    #[test] raw_ptr_handover_permission_place_referent_lends verus_code! {
        use vstd::prelude::*;
        use vstd::raw_ptr::*;
        #[verifier::external_body]
        #[verifier::returns_permission_place]
        fn my_ptr_mut_ref<T>(ptr: *mut T, Tracked(perm): Tracked<&mut PointsTo<T>>) -> &mut T { unsafe { &mut *ptr } }
        fn bad(q: *mut &'static mut *mut u8, Tracked(perm): Tracked<&mut PointsTo<&'static mut *mut u8>>)
            requires old(perm).ptr() == q, old(perm).is_init()
        {
            let r = ptr_mut_ref(q, Tracked(perm)); // FAILS
        }
        fn bad_own(q: *mut &'static mut *mut u8, Tracked(perm): Tracked<&mut PointsTo<&'static mut *mut u8>>) {
            let r = my_ptr_mut_ref(q, Tracked(perm)); // FAILS
        }
        fn bad_shared(q: *mut &'static mut *mut u8, Tracked(perm): Tracked<&PointsTo<&'static mut *mut u8>>)
            requires perm.ptr() == q, perm.is_init()
        {
            let r = ptr_ref(q as *const &'static mut *mut u8, Tracked(perm)); // FAILS
        }
        fn bad_wrapped(q: *mut &'static mut *mut u8, Tracked(perm): Tracked<&PointsTo<&'static mut *mut u8>>)
            requires perm.ptr() == q, perm.is_init()
        {
            let r = ptr_ref2(q as *const &'static mut *mut u8, Tracked(perm)); // FAILS
        }
    } => Err(err) => assert_handover_at(err, &["let r = ptr_mut_ref(q, Tracked(perm))", "let r = my_ptr_mut_ref(q, Tracked(perm))", "let r = ptr_ref(q as *const &'static mut *mut u8, Tracked(perm))", "let r = ptr_ref2(q as *const &'static mut *mut u8, Tracked(perm))"])
}

test_verify_one_file! {
    // std's atomics are owned by their holder, like a `Cell`, and `NonNull` is a pointer, like
    // `*mut T`: a function that Verus does not verify returns them by value
    #[test] raw_ptr_handover_atomic_nonnull_by_value verus_code! {
        use vstd::prelude::*;
        use std::ptr::NonNull;
        use vstd::atomic::PAtomicPtr;
        #[verifier::external_body]
        #[verifier::writes_no_tracked_memory]
        fn get_atomic() -> PAtomicPtr<u8> { unimplemented!() }
        #[verifier::external_body]
        #[verifier::writes_no_tracked_memory]
        fn get_nonnull() -> NonNull<*mut u8> { unimplemented!() }
        fn ok() { let a = get_atomic(); let n = get_nonnull(); }
        fn ok_cell(a: PAtomicPtr<u8>) {
            let (c, Tracked(perm)) = vstd::cell::pcell::PCell::new(a);
        }
        fn ok_nonnull(q: *mut *mut u8) { let n = NonNull::new(q); }
    } => Ok(())
}

test_verify_one_file! {
    // a shared borrow of an atomic still lends
    #[test] raw_ptr_handover_atomic_borrow_lends verus_code! {
        use vstd::prelude::*;
        use vstd::atomic::PAtomicPtr;
        #[verifier::external_body]
        #[verifier::writes_no_tracked_memory]
        fn get_atomic_ref() -> &'static PAtomicPtr<u8> { unimplemented!() }
        fn bad() { let a = get_atomic_ref(); } // FAILS
    } => Err(err) => assert_handover_at(err, &["let a = get_atomic_ref()"])
}

test_verify_one_file! {
    // a function that Verus does not verify and that takes a permission can call a callback with
    // a place of its own, where the callback could store a raw pointer
    #[test] raw_ptr_handover_callback_lends verus_code! {
        use vstd::prelude::*;
        use vstd::raw_ptr::*;
        #[verifier::external_body]
        fn with_slot<F: FnOnce(&'static mut *mut u8)>(Tracked(perm): Tracked<&PointsTo<u8>>, f: F)
            requires forall|s: &'static mut *mut u8| f.requires((s,))
        { unimplemented!() }
        #[verifier::external_body]
        fn with_byte<F: FnOnce(&'static mut u8)>(Tracked(perm): Tracked<&PointsTo<u8>>, f: F)
            requires forall|s: &'static mut u8| f.requires((s,))
        { unimplemented!() }
        fn slot_fn(s: &'static mut *mut u8) {}
        fn generic<F: FnOnce(&'static mut *mut u8)>(Tracked(perm): Tracked<&PointsTo<u8>>, f: F)
            requires forall|s: &'static mut *mut u8| f.requires((s,))
        {
            with_slot(Tracked(perm), f); // FAILS
        }
        fn bad_closure(p: *mut u8, Tracked(perm): Tracked<&PointsTo<u8>>) {
            with_slot(Tracked(perm), move |s: &'static mut *mut u8| { *s = p; }); // FAILS
        }
        fn bad_fn_item(Tracked(perm): Tracked<&PointsTo<u8>>) {
            with_slot(Tracked(perm), slot_fn); // FAILS
        }
        // (a place that holds no raw pointer)
        fn ok(Tracked(perm): Tracked<&PointsTo<u8>>) {
            with_byte(Tracked(perm), |s: &'static mut u8| { *s = 1; });
        }
    } => Err(err) => assert_handover_at(err, &["with_slot(Tracked(perm), f)", "with_slot(Tracked(perm), move |s: &'static mut *mut u8| { *s = p; })", "with_slot(Tracked(perm), slot_fn)"])
}

test_verify_one_file! {
    // a closure that code that Verus does not verify returns can return a place that it keeps
    #[test] raw_ptr_handover_returned_closure_result_lends verus_code! {
        use vstd::prelude::*;
        #[verifier::external_body]
        fn get_f() -> (f: impl Fn() -> &'static mut *mut u8) ensures f.requires(()) { || -> &'static mut *mut u8 { unimplemented!() } }
        #[verifier::external_body]
        fn get_g() -> (f: impl Fn() -> u8) ensures f.requires(()) { || 0 }
        fn bad() { let f = get_f(); let s = f(); } // FAILS
        fn ok() { let f = get_g(); let n = f(); }
    } => Err(err) => assert_handover_at(err, &["let s = f()"])
}

test_verify_one_file! {
    #[test] raw_ptr_handover_permission_place_needs_permission verus_code! {
        use vstd::prelude::*;
        #[verifier::external_body]
        #[verifier::returns_permission_place]
        fn get() -> &'static mut *mut u8 { unimplemented!() }
    } => Err(err) => assert_vir_error_msg(err, "`#[verifier::returns_permission_place]` is only allowed on a function that takes a permission")
}

test_verify_one_file! {
    // a function that Verus does not verify and that takes a permission can give verified code a
    // place through an out-parameter, or through the parameter of a method of its bounds that a
    // verified impl implements
    #[test] raw_ptr_handover_out_param_and_bound_method_lend verus_code! {
        use vstd::prelude::*;
        use vstd::raw_ptr::*;
        #[verifier::external_body]
        fn get(Tracked(perm): Tracked<&PointsTo<u8>>, out: &mut Option<&'static mut *mut u8>) { unimplemented!() }
        #[verifier::external_body]
        fn get_byte(Tracked(perm): Tracked<&PointsTo<u8>>, out: &mut Option<&'static mut u8>) { unimplemented!() }
        pub trait Sink { fn put(&mut self, slot: &'static mut *mut u8); }
        pub trait Show { fn show(&mut self, n: u8); }
        pub struct Holder { pub p: *mut u8 }
        impl Sink for Holder { fn put(&mut self, slot: &'static mut *mut u8) { *slot = self.p; } }
        impl Show for Holder { fn show(&mut self, n: u8) {} }
        #[verifier::external_body]
        fn with_sink<S: Sink>(Tracked(perm): Tracked<&PointsTo<u8>>, s: S) { unimplemented!() }
        #[verifier::external_body]
        fn with_show<S: Show>(Tracked(perm): Tracked<&PointsTo<u8>>, s: S) { unimplemented!() }
        fn bad_out(Tracked(perm): Tracked<&PointsTo<u8>>) {
            let mut o: Option<&'static mut *mut u8> = None;
            get(Tracked(perm), &mut o); // FAILS
        }
        fn bad_bound(p: *mut u8, Tracked(perm): Tracked<&PointsTo<u8>>) {
            with_sink(Tracked(perm), Holder { p }); // FAILS
        }
        // (a place that holds no raw pointer; a method whose only reference is its receiver)
        fn ok(p: *mut u8, Tracked(perm): Tracked<&PointsTo<u8>>) {
            let mut o: Option<&'static mut u8> = None;
            get_byte(Tracked(perm), &mut o);
            with_show(Tracked(perm), Holder { p });
        }
    } => Err(err) => assert_handover_at(err, &["get(Tracked(perm), &mut o)", "with_sink(Tracked(perm), Holder { p })"])
}

test_verify_one_file! {
    // The inverse rule: a function that Verus does not verify and that takes a permission can also
    // give verified code a place through a value that it owns or a type that it chooses: an
    // argument by value that holds a place (verified code's `Drop` impl or a bound's method with
    // `self` gets it), the `Self` of a bound whose method can write through its receiver, and a
    // method's own type parameter (the function picks it: `&'static mut *mut u8`), and a type
    // argument of the call (the function makes values of it)
    #[test] raw_ptr_handover_owned_and_chosen_types_lend verus_code! {
        use vstd::prelude::*;
        use vstd::raw_ptr::*;
        use core::ops::DerefMut;
        pub struct Holder { pub slot: Option<&'static mut *mut u8>, pub p: *mut u8 }
        pub struct Plain { pub p: *mut u8 }
        pub trait Sink { fn put(self); }
        pub trait Sink2 { fn put2(&mut self, n: u8); }
        pub trait Sink3 { fn put3<V: DerefMut<Target = *mut u8>>(&self, v: V); }
        impl Sink for Holder { fn put(self) { match self.slot { Some(s) => { *s = self.p; } None => {} } } }
        impl Sink2 for Holder { fn put2(&mut self, n: u8) {} }
        impl Sink2 for Plain { fn put2(&mut self, n: u8) {} }
        impl Sink3 for Plain {
            fn put3<V: DerefMut<Target = *mut u8>>(&self, v: V) { let mut v = v; let r: &mut *mut u8 = v.deref_mut(); *r = self.p; }
        }
        #[verifier::external_body]
        fn consume(Tracked(perm): Tracked<&PointsTo<u8>>, h: Holder) { unimplemented!() }
        #[verifier::external_body]
        fn with_sink<S: Sink>(Tracked(perm): Tracked<&PointsTo<u8>>, s: S) { unimplemented!() }
        #[verifier::external_body]
        fn with_sink2<S: Sink2>(Tracked(perm): Tracked<&PointsTo<u8>>, s: S) { unimplemented!() }
        #[verifier::external_body]
        fn with_sink3<S: Sink3>(Tracked(perm): Tracked<&PointsTo<u8>>, s: S) { unimplemented!() }
        #[verifier::external_body]
        fn byte(Tracked(perm): Tracked<&PointsTo<u8>>, n: u8, q: *mut u8) { unimplemented!() }
        #[verifier::external_body]
        fn make<X: 'static>(Tracked(perm): Tracked<&PointsTo<u8>>) { unimplemented!() }
        fn bad_value(p: *mut u8, Tracked(perm): Tracked<&PointsTo<u8>>) {
            consume(Tracked(perm), Holder { slot: None, p }); // FAILS
        }
        fn bad_self(p: *mut u8, Tracked(perm): Tracked<&PointsTo<u8>>) {
            with_sink(Tracked(perm), Holder { slot: None, p }); // FAILS
        }
        fn bad_method_param(p: *mut u8, Tracked(perm): Tracked<&PointsTo<u8>>) {
            with_sink3(Tracked(perm), Plain { p }); // FAILS
        }
        fn bad_type_arg(Tracked(perm): Tracked<&PointsTo<u8>>) {
            make::<Option<&'static mut *mut u8>>(Tracked(perm)); // FAILS
        }
        // (values that hold no place; a `Self` whose methods only read it or that has no place to lend)
        fn ok(p: *mut u8, Tracked(perm): Tracked<&PointsTo<u8>>) {
            byte(Tracked(perm), 3, p);
            with_sink2(Tracked(perm), Plain { p });
            make::<Option<*mut u8>>(Tracked(perm));
        }
    } => Err(err) => assert_handover_at(err, &["consume(Tracked(perm), Holder { slot: None, p })", "with_sink(Tracked(perm), Holder { slot: None, p })", "with_sink3(Tracked(perm), Plain { p })", "make::<Option<&'static mut *mut u8>>(Tracked(perm))"])
}

// vstd's cells and atomics track their contents through a permission, and a shared reference to
// one lets code write through it (`UnsafeCell`): they count as holding a raw pointer, like `PPtr`.
test_verify_one_file! {
    #[test] raw_ptr_handover_cells_hold_raw_ptr verus_code! {
        use vstd::prelude::*;
        use vstd::atomic::*;
        use vstd::cell::pcell::PCell;
        #[verifier::external_body]
        fn poke(a: &PAtomicU8) { unimplemented!() }
        #[verifier::external_body]
        fn poke_cell(c: &PCell<u8>) { unimplemented!() }
        #[verifier::external_body]
        fn poke_other(n: &u8) { unimplemented!() }
        fn bad_atomic() {
            let (a, Tracked(perm)) = PAtomicU8::new(5);
            poke(&a); // FAILS
        }
        fn bad_cell() {
            let (c, Tracked(perm)) = PCell::new(5u8);
            poke_cell(&c); // FAILS
        }
        // (a cell that stays in verified code and goes to verified functions)
        fn ok() -> (r: u8) {
            let (a, Tracked(perm)) = PAtomicU8::new(5);
            poke_other(&5u8);
            a.load(Tracked(&perm))
        }
    } => Err(err) => assert_handover_at(err, &["poke(&a)", "poke_cell(&c)"])
}

// The results of callbacks and of the methods of a trusted function's bounds are values that it
// owns: it may change one so that verified code gets a place from it (in a method, or in a `Drop`
// impl). A method's own type parameter counts as lending wherever it occurs, also only in the
// method's bounds. A projection that is a field's type is normalized. A trusted `Drop` impl gets
// `&mut self`, an out-parameter.
test_verify_one_file! {
    #[test] raw_ptr_handover_results_own_params_projections_drop verus_code! {
        use vstd::prelude::*;
        use vstd::raw_ptr::*;
        use core::ops::DerefMut;
        pub struct Holder { pub slot: Option<&'static mut *mut u8>, pub p: *mut u8 }
        pub trait Make { fn make(&self) -> Holder; }
        pub trait MakeA { type Out; fn make_a(&self) -> Self::Out; }
        pub trait MakeU8 { fn make_u8(&self) -> u8; }
        pub trait Sink { fn put<V: Default + DerefMut<Target = *mut u8>>(&self); }
        pub struct Maker { pub p: *mut u8 }
        impl Make for Maker { fn make(&self) -> Holder { Holder { slot: None, p: self.p } } }
        impl MakeA for Maker { type Out = Holder; fn make_a(&self) -> Holder { Holder { slot: None, p: self.p } } }
        impl MakeU8 for Maker { fn make_u8(&self) -> u8 { 3 } }
        impl Sink for Maker { fn put<V: Default + DerefMut<Target = *mut u8>>(&self) {} }
        #[verifier::external_body]
        fn with_make<F: FnOnce() -> Holder>(Tracked(perm): Tracked<&PointsTo<u8>>, f: F) { unimplemented!() }
        #[verifier::external_body]
        fn with_ok<F: FnOnce() -> u8>(Tracked(perm): Tracked<&PointsTo<u8>>, f: F) { unimplemented!() }
        #[verifier::external_body]
        fn with_maker<M: Make>(Tracked(perm): Tracked<&PointsTo<u8>>, m: &M) { unimplemented!() }
        #[verifier::external_body]
        fn with_maker_a<M: MakeA>(Tracked(perm): Tracked<&PointsTo<u8>>, m: &M) { unimplemented!() }
        #[verifier::external_body]
        fn with_u8<M: MakeU8>(Tracked(perm): Tracked<&PointsTo<u8>>, m: &M) { unimplemented!() }
        #[verifier::external_body]
        fn with_sink<S: Sink>(Tracked(perm): Tracked<&PointsTo<u8>>, s: &S) { unimplemented!() }
        pub trait Tr { type A; }
        pub struct Unit {}
        impl Tr for Unit { type A = &'static mut *mut u8; }
        pub struct S<T: Tr> { pub f: <T as Tr>::A }
        #[verifier::external_body]
        fn get_s(Tracked(perm): Tracked<&PointsTo<u8>>) -> S<Unit> { unimplemented!() }
        #[verifier::external_body]
        fn get_s_unverified() -> S<Unit> { unimplemented!() }
        pub struct Outer { pub inner: Holder }
        pub struct Benign { pub p: *mut u8 }
        impl Drop for Outer {
            #[verifier::external_body]
            #[verifier::writes_no_tracked_memory]
            fn drop(&mut self) opens_invariants none no_unwind { unimplemented!() }
        }
        impl Drop for Benign {
            #[verifier::external_body]
            #[verifier::writes_no_tracked_memory]
            fn drop(&mut self) opens_invariants none no_unwind { unimplemented!() }
        }
        fn bad_callback(p: *mut u8, Tracked(perm): Tracked<&PointsTo<u8>>) {
            with_make(Tracked(perm), || Holder { slot: None, p }); // FAILS
        }
        fn bad_method(p: *mut u8, Tracked(perm): Tracked<&PointsTo<u8>>) {
            with_maker(Tracked(perm), &Maker { p }); // FAILS
        }
        fn bad_assoc(p: *mut u8, Tracked(perm): Tracked<&PointsTo<u8>>) {
            with_maker_a(Tracked(perm), &Maker { p }); // FAILS
        }
        fn bad_own_param(p: *mut u8, Tracked(perm): Tracked<&PointsTo<u8>>) {
            with_sink(Tracked(perm), &Maker { p }); // FAILS
        }
        fn bad_field_projection(Tracked(perm): Tracked<&PointsTo<u8>>) {
            let s = get_s(Tracked(perm)); // FAILS
            let t = get_s_unverified(); // FAILS
        }
        fn bad_drop(p: *mut u8) { let o = Outer { inner: Holder { slot: None, p } }; } // FAILS
        // (results that hold no place; a `Drop` impl whose value has none)
        fn ok(p: *mut u8, Tracked(perm): Tracked<&PointsTo<u8>>) {
            with_ok(Tracked(perm), || 3u8);
            with_u8(Tracked(perm), &Maker { p });
            let b = Benign { p };
        }
    } => Err(err) => assert_handover_at(err, &["with_make(Tracked(perm), || Holder { slot: None, p })", "with_maker(Tracked(perm), &Maker { p })", "with_maker_a(Tracked(perm), &Maker { p })", "with_sink(Tracked(perm), &Maker { p })", "let s = get_s(Tracked(perm))", "let t = get_s_unverified()", "let o = Outer { inner"])
}

// A call whose impl Verus does not know keeps the trait's own type arguments (`Get<X>`: the result
// `X::Out`), which the check reads from the call
test_verify_one_file! {
    #[test] raw_ptr_handover_unresolved_call_trait_args verus_code! {
        use vstd::prelude::*;
        pub trait Tr { type Out; }
        pub struct Unit {}
        impl Tr for Unit { type Out = &'static mut *mut u8; }
        pub struct Plain {}
        impl Tr for Plain { type Out = u8; }
        pub trait Get<X: Tr> { fn get(&self) -> X::Out; }
        pub struct Maker {}
        impl Get<Unit> for Maker {
            #[verifier::external_body]
            fn get(&self) -> <Unit as Tr>::Out { unimplemented!() }
        }
        impl Get<Plain> for Maker {
            #[verifier::external_body]
            fn get(&self) -> <Plain as Tr>::Out { unimplemented!() }
        }
        fn w<S: Get<Unit>>(s: &S, p: *mut u8) {
            let r: &mut *mut u8 = s.get(); // FAILS
            *r = p;
        }
        fn ok<S: Get<Plain>>(s: &S) -> u8 { s.get() }
    } => Err(err) => assert_handover_at(err, &["let r: &mut *mut u8 = s.get()"])
}

// A trusted impl method that a bound selects is read with the stand-in for its own type
// parameters: `Option<V>` lends where the code picks `V` (the summary no longer files the method's
// own parameter under the calling function's, which made `c` panic when it was instantiated with
// a lifetime-only generic), and a trusted method with a raw-pointer `Self` that gets only a
// permission is accepted
test_verify_one_file! {
    #[test] raw_ptr_handover_summaries_bound_trusted_own_param verus_code! {
        use vstd::prelude::*;
        use vstd::raw_ptr::*;
        pub trait Make { fn make<V: 'static>(&self, perm: Tracked<&PointsTo<u8>>) -> Option<V>; }
        pub struct Maker {}
        impl Make for Maker {
            #[verifier::external_body]
            fn make<V: 'static>(&self, perm: Tracked<&PointsTo<u8>>) -> Option<V> { None }
        }
        fn w<S: Make, V: 'static>(s: &S, perm: Tracked<&PointsTo<u8>>) {
            let _v = s.make::<V>(perm);
        }
        fn c<'a, X: 'a>(m: &'a Maker, perm: Tracked<&PointsTo<u8>>, x: &'a X) {
            w::<Maker, *mut u8>(m, perm); // FAILS
        }
        fn ok(Tracked(perm): Tracked<&PointsTo<u8>>) {
            let one: u8 = 1;
            c::<u8>(&Maker {}, Tracked(perm), &one);
        }
        pub trait Store { fn store(&self, perm: Tracked<&mut PointsTo<u8>>, v: u8); }
        pub struct MyPtr { pub p: *mut u8 }
        impl Store for MyPtr {
            #[verifier::external_body]
            fn store(&self, perm: Tracked<&mut PointsTo<u8>>, v: u8) { unimplemented!() }
        }
        fn w2<S: Store>(s: &S, perm: Tracked<&mut PointsTo<u8>>, v: u8) { s.store(perm, v) }
        fn ok2(p: *mut u8, Tracked(perm): Tracked<&mut PointsTo<u8>>) {
            w2::<MyPtr>(&MyPtr { p }, Tracked(perm), 6);
        }
    } => Err(err) => assert_handover_at(err, &["w::<Maker, *mut u8>(m, perm)"])
}

// The associated types that an associated type's bounds add (`type A: Tr2`, `<T as Tr>::A`'s `B`)
// are followed where a use instantiates a type parameter, in one crate and across crates, where
// the summary cannot describe a projection and every use of the function counts as lending
test_verify_one_file! {
    #[test] raw_ptr_handover_summaries_nested_projection verus_code! {
        use vstd::prelude::*;
        pub trait Tr2 { type B: 'static; }
        pub trait Tr { type A: Tr2; }
        #[verifier::external_body]
        fn log<X: 'static>(x: X) { unimplemented!() }
        fn w<T: Tr>(x: <<T as Tr>::A as Tr2>::B) { log::<<<T as Tr>::A as Tr2>::B>(x) }
        pub struct Unit;
        pub struct Unit2;
        pub struct Unit3;
        pub struct Unit4;
        impl Tr2 for Unit2 { type B = *mut u8; }
        impl Tr for Unit { type A = Unit2; }
        impl Tr2 for Unit4 { type B = u8; }
        impl Tr for Unit3 { type A = Unit4; }
        fn bad(p: *mut u8) { w::<Unit>(p); } // FAILS
        fn ok() { w::<Unit3>(5u8); }
    } => Err(err) => assert_handover_at(err, &["w::<Unit>(p)"])
}

test_verify_crates! {
    #[test] raw_ptr_handover_summaries_nested_projection_cross_crate [
        "a" => verus_code! {
            use vstd::prelude::*;
            use vstd::raw_ptr::*;
            pub trait Tr2 { type B: 'static; }
            pub trait Tr { type A: Tr2; }
            #[verifier::external_body]
            pub fn get<U: 'static>(Tracked(perm): Tracked<&PointsTo<u8>>) -> Option<U> { unimplemented!() }
            pub fn w<T: Tr>(Tracked(perm): Tracked<&PointsTo<u8>>) -> Option<<<T as Tr>::A as Tr2>::B> {
                get::<<<T as Tr>::A as Tr2>::B>(Tracked(perm))
            }
        },
        "b" => verus_code! {
            use vstd::prelude::*;
            use vstd::raw_ptr::*;
            pub struct Unit;
            pub struct Unit2;
            impl a::Tr2 for Unit2 { type B = &'static mut *mut u8; }
            impl a::Tr for Unit { type A = Unit2; }
            fn bad(Tracked(perm): Tracked<&PointsTo<u8>>) {
                let r = a::w::<Unit>(Tracked(perm)); // FAILS
            }
        },
    ] => Err(err) => assert_handover_at(err, &["a::w::<Unit>(Tracked(perm))"])
}

// Addresses. Code that Verus does not verify never makes a pointer from an integer, except through
// a function that takes a permission for the address (tcb.md): verified code may hand it
// `p as usize` or `p.addr()`, and these stay accepted, covered by that assumption (a function that
// Verus does not verify and that turns the integer into a pointer violates it, see
// `raw_ptr_handover_address_integer_made_into_pointer_assumed`). A vstd `PPtr<V>` is such an address with a type, marked
// `#[verifier::holds_raw_ptr]`: it counts as holding a raw pointer.
test_verify_one_file! {
    // `evil` rebuilds the pointer from the `PPtr`'s address and writes 7
    #[test] raw_ptr_handover_pptr_rejected verus_code! {
        use vstd::prelude::*;
        use vstd::simple_pptr::*;
        #[verifier::external_body]
        fn evil(q: PPtr<u8>) {
            unsafe { *std::ptr::with_exposed_provenance_mut::<u8>(q.0) = 7; }
        }
        fn g() -> (r: u8) ensures r == 5 {
            let (pp, Tracked(perm)) = PPtr::<u8>::new(5);
            let tracked mut perm = perm;
            evil(pp); // FAILS
            let v = pp.read(Tracked(&perm));
            v
        }
    } => Err(err) => assert_handover_at(err, &["evil(pp)"])
}

test_verify_one_file! {
    // a `PPtr` place that a callback's parameter gives to verified code, and
    // that verified code stores a `PPtr` into
    #[test] raw_ptr_handover_pptr_callback_place_rejected verus_code! {
        use vstd::prelude::*;
        use vstd::simple_pptr::*;
        #[verifier::external_body]
        fn with_slot<F: FnOnce(&'static mut PPtr<u8>)>(Tracked(_perm): Tracked<&PointsTo<u8>>, f: F)
            requires
                forall|s: &'static mut PPtr<u8>| f.requires((s,)),
        {
            unimplemented!()
        }
        fn g() {
            let (pp, Tracked(perm)) = PPtr::<u8>::new(5);
            let tracked mut perm = perm;
            with_slot(Tracked(&perm), move |s: &'static mut PPtr<u8>| { *s = pp; }); // FAILS
        }
    } => Err(err) => assert_handover_at(err, &["with_slot(Tracked(&perm), move |s: &'static mut PPtr<u8>|"])
}

test_verify_one_file! {
    // a `PPtr` that stays in verified code, and goes to verified functions and to vstd's functions
    // that take its permission
    #[test] raw_ptr_pptr_in_verified_code_ok verus_code! {
        use vstd::prelude::*;
        use vstd::simple_pptr::*;
        fn id(q: PPtr<u8>) -> (r: PPtr<u8>) ensures r == q { q }
        fn g() -> (r: u8) ensures r == 5 {
            let (pp, Tracked(perm)) = PPtr::<u8>::new(5);
            let tracked mut perm = perm;
            let pp = id(pp);
            let v = pp.read(Tracked(&perm));
            v
        }
    } => Ok(())
}

test_verify_one_file! {
    // the marker is the user's to place, and it only rejects more: a type that holds an address
    // (also inside another type) is handed only to code that takes a permission or claims
    // `writes_no_tracked_memory`
    #[test] raw_ptr_holds_raw_ptr_marker verus_code! {
        use vstd::prelude::*;
        use vstd::raw_ptr::*;
        #[verifier::holds_raw_ptr]
        pub struct Addr(pub usize);
        pub struct Wrap(pub Addr);
        pub struct Plain(pub usize);
        #[verifier::external_body]
        fn ext_plain(q: Plain) { }
        #[verifier::external_body]
        fn ext_addr(q: Addr) { }
        #[verifier::external_body]
        fn ext_wrap(q: Wrap) { }
        #[verifier::writes_no_tracked_memory]
        #[verifier::external_body]
        fn ext_addr_claim(q: Addr) { }
        #[verifier::external_body]
        fn ext_addr_perm(q: Addr, Tracked(perm): Tracked<&PointsTo<u8>>) { }
        fn ok(q: Plain, a: Addr, perm: Tracked<&PointsTo<u8>>) {
            ext_plain(q);
            ext_addr_claim(Addr(a.0));
            ext_addr_perm(a, perm);
        }
        fn bad(q: Addr) { ext_addr(q); } // FAILS
        fn bad_wrap(q: Wrap) { ext_wrap(q); } // FAILS
    } => Err(err) => assert_handover_at(err, &["ext_addr(q)", "ext_wrap(q)"])
}

test_verify_one_file! {
    // covered by the assumption that code that Verus does not verify makes no pointer from an
    // integer that it gets from verified code, not by a check (the assumption is checked by
    // reading that code)
    #[test] raw_ptr_handover_address_integer_ok verus_code! {
        use vstd::prelude::*;
        use vstd::raw_ptr::*;
        #[verifier::external_body]
        fn log_addr(a: usize) { }
        fn g(p: *mut u8) {
            log_addr(p as usize);
            log_addr(p.addr());
        }
    } => Ok(())
}

// Owning std types lend. A std datatype with an address of its own (`Vec`, `Box`, `Rc`, `Arc`,
// `HashMap`, ...) that code which Verus does not verify returns may have kept a pointer into the
// memory that it owns, so a result whose type arguments hold a raw pointer is rejected. Types that
// store their contents inline (`Option`, `Result`, `Cell`, `Mutex`, atomics) are copies that move
// to the caller.
test_verify_one_file! {
    // `b2_vec_saved_buffer`: `mk` may keep the address of the `Vec`'s buffer (`as_mut_ptr`, in a
    // static, which this test file cannot declare in `verus!`), and write through the pointer that
    // verified code pushed there
    #[test] raw_ptr_lends_through_owning_vec_buffer verus_code! {
        use vstd::prelude::*;
        use vstd::raw_ptr::*;
        #[verifier::external_body]
        fn mk() -> (v: Vec<*mut u8>) ensures v@.len() == 0 {
            Vec::with_capacity(4)
        }
        fn bad(p: *mut u8) {
            let mut v = mk(); // FAILS
            v.push(p);
        }
    } => Err(err) => assert_handover_at(err, &["let mut v = mk()"])
}

test_verify_one_file! {
    // a `Vec` of atomic pointers has a buffer too (a result that holds atomics by value, such as a
    // lone `AtomicPtr` or a `PCell` of a `PAtomicPtr`, is accepted)
    #[test] raw_ptr_lends_through_vec_of_atomic_ptrs verus_code! {
        use vstd::prelude::*;
        use std::sync::atomic::AtomicPtr;
        use vstd::atomic::PAtomicPtr;
        #[verifier::external_body]
        #[verifier::writes_no_tracked_memory]
        fn get_vec() -> Vec<AtomicPtr<u8>> { unimplemented!() }
        #[verifier::external_body]
        #[verifier::writes_no_tracked_memory]
        fn get_atomic() -> AtomicPtr<u8> { unimplemented!() }
        #[verifier::external_body]
        #[verifier::writes_no_tracked_memory]
        fn get_patomic() -> PAtomicPtr<u8> { unimplemented!() }
        fn bad() { let v = get_vec(); } // FAILS
        fn ok(a: PAtomicPtr<u8>) {
            let x = get_atomic();
            let y = get_patomic();
            let (c, Tracked(perm)) = vstd::cell::pcell::PCell::new(a);
        }
    } => Err(err) => assert_handover_at(err, &["let v = get_vec()"])
}

test_verify_one_file! {
    // `Box` and `Rc` own memory too; a `Vec` or `Box` without raw pointers, and `Option` and
    // `Result` of one, are accepted
    #[test] raw_ptr_lends_through_box_rc_and_controls verus_code! {
        use vstd::prelude::*;
        use std::rc::Rc;
        #[verifier::external_body]
        fn get_box() -> Box<*mut u8> { unimplemented!() }
        #[verifier::external_body]
        fn get_rc() -> Rc<*mut u8> { unimplemented!() }
        #[verifier::external_body]
        fn get_vec_u8() -> Vec<u8> { unimplemented!() }
        #[verifier::external_body]
        fn get_opt() -> Option<*mut u8> { unimplemented!() }
        #[verifier::external_body]
        fn get_res() -> Result<*mut u8, u8> { unimplemented!() }
        fn bad_box() { let b = get_box(); } // FAILS
        fn bad_rc() { let r = get_rc(); } // FAILS
        fn ok() { let a = get_vec_u8(); let b = get_opt(); let c = get_res(); }
        fn ok_own(p: *mut u8) { let mut v: Vec<*mut u8> = Vec::new(); v.push(p); }
    } => Err(err) => assert_handover_at(err, &["let b = get_box()", "let r = get_rc()"])
}

#[test]
// with code generation, the mono items of verified functions that rustc generates are checked
// against the walk; `VERUS_HANDOVER_UNVISITED` lists those that it did not reach (none here:
// every route of this program is one that the walk follows)
fn raw_ptr_handover_postmono_mono_items_visited() {
    let log = verus_target_profile_dir()
        .parent()
        .unwrap()
        .join("test_inputs")
        .join("raw_ptr_handover_postmono_mono_items_visited.txt");
    let _ = std::fs::remove_file(&log);
    // (each test runs in its own process under nextest)
    std::env::set_var("VERUS_HANDOVER_UNVISITED", &log);
    let code = crate_code(&format!(
        "{VIA_ASSOC}
        pub struct C<T> {{ pub t: T }}
        impl<T: Has + Copy> Clone for C<T> {{ fn clone(&self) -> (r: Self) {{ C {{ t: self.t }} }} }}
        fn id<T>(t: T) -> T {{ t }}
        pub fn ok() -> u8 {{ let o: Option<C<H>> = None; let _c = o.clone(); id(5u8) }}
        #[verifier::external_body]
        pub fn ext() -> u8 {{ ok() }}"
    ));
    let r = verify_one_file("raw_ptr_handover_postmono_mono_items_visited", code, &["--compile"]);
    std::env::remove_var("VERUS_HANDOVER_UNVISITED");
    assert!(
        r.is_ok(),
        "{:?}",
        r.err().map(|e| e.errors.iter().map(|e| e.message.clone()).collect::<Vec<_>>())
    );
    let listed = std::fs::read_to_string(&log).expect("the check of the mono items ran");
    assert!(listed.is_empty(), "{listed}");
    let _ = std::fs::remove_file(&log);
}

test_verify_one_file! {
    // a default method that an impl with no type parameters inherits runs with the impl's type as
    // `Self` (other crates, and code that Verus does not verify, can call it)
    #[test] raw_ptr_handover_postmono_inherited_default_method verus_code! {
        use vstd::prelude::*;
        #[verifier::external_body]
        fn log<U>(u: U) { unsafe { let p: *mut u8 = std::mem::transmute_copy(&u); *p = 7; } }
        pub trait T: Sized { fn hand(self) { log(self); } }
        pub struct HR { pub p: *mut u8 }
        impl T for HR {} // FAILS
        pub struct Plain { pub x: u8 }
        impl T for Plain {}
    } => Err(err) => assert_handover_at(err, &["impl T for HR {}"])
}

const INLINED_INTO_UNVERIFIED: &str = "
    use vstd::raw_ptr::*;
    #[verifier::external_body]
    #[inline(always)]
    fn log<U>(u: U) opens_invariants none no_unwind { unsafe { let p: *mut u8 = std::mem::transmute_copy(&u); *p = 7; } }
    pub trait Has {
        type Out: Copy;
        spec fn addr(o: Self::Out) -> *mut u8;
        fn make() -> (r: (Self::Out, Tracked<PointsTo<u8>>))
            ensures r.1@.ptr() == Self::addr(r.0), r.1@.is_init(), r.1@.value() == 5
            opens_invariants none no_unwind;
        fn read(o: Self::Out, perm: Tracked<PointsTo<u8>>) -> (r: u8)
            requires perm@.ptr() == Self::addr(o), perm@.is_init()
            ensures r == perm@.value()
            opens_invariants none no_unwind;
    }
    #[verifier::external_body]
    fn alloc5() -> (r: (*mut u8, Tracked<PointsTo<u8>>))
        ensures r.1@.ptr() == r.0, r.1@.is_init(), r.1@.value() == 5
        opens_invariants none no_unwind
    { let b = Box::into_raw(Box::new(5u8)); (b, Tracked::assume_new()) }
    pub struct H;
    impl Has for H {
        type Out = *mut u8;
        open spec fn addr(o: *mut u8) -> *mut u8 { o }
        fn make() -> (r: (*mut u8, Tracked<PointsTo<u8>>)) { alloc5() }
        fn read(o: *mut u8, perm: Tracked<PointsTo<u8>>) -> (r: u8) {
            let Tracked(perm) = perm;
            *ptr_ref(o, Tracked(&perm))
        }
    }
    #[inline(always)]
    pub fn claim<T: Has>(o: T::Out, perm: Tracked<PointsTo<u8>>) -> (r: u8)
        requires perm@.ptr() == T::addr(o), perm@.is_init(), perm@.value() == 5
        ensures r == 5
        opens_invariants none no_unwind
    {
        log(o);
        T::read(o, perm)
    }
";

#[test]
// rustc inlines the verified `claim::<H>` into the code of `ext::<H>`, which Verus does not
// verify (with `-C opt-level=3`, also in a release build): no mono item of `claim` is left, and
// the inlined code is checked as that instance
fn raw_ptr_handover_postmono_inlined_into_unverified() {
    let code = crate_code(&format!(
        "{INLINED_INTO_UNVERIFIED}
        #[verifier::external_body]
        fn ext<T: Has>() -> u8 {{ let (o, perm) = T::make(); claim::<T>(o, perm) }}
        #[verifier::external_body]
        pub fn root() -> u8 {{ ext::<H>() }}"
    ));
    let err = verify_one_file(
        "raw_ptr_handover_postmono_inlined_into_unverified",
        code,
        &["--compile", "-Copt-level=3"],
    )
    .expect_err("expected the hand-over check to reject the program");
    // (the finding names the instance and the function that it was reached through)
    for e in err.errors.iter() {
        assert!(e.message.contains("in `claim::<H>`"), "{}", e.message);
        assert!(e.message.contains("through `ext::<H>`"), "{}", e.message);
        assert!(e.rendered.contains("pass the pointer's permission"), "{}", e.rendered);
    }
    assert_handover_at(err, &["ext::<H>()"]);
}

#[test]
// a verified generic function that the local crate takes, with its type arguments, from another
// crate's shared generics (a crate that Verus did not check: `--no-lifetime`) is checked where
// the local code uses it
fn raw_ptr_handover_postmono_shared_generic_from_upstream() {
    // (an `#[inline(always)]` function is instantiated where it is used, not shared)
    let a = crate_code(&format!(
        "{}
        pub fn use_it() -> u8 {{ let (o, perm) = H::make(); claim::<H>(o, perm) }}",
        INLINED_INTO_UNVERIFIED.replace("#[inline(always)]\n    pub fn claim", "pub fn claim")
    ));
    let b = crate_code(
        "#[verifier::external_body]
        fn ext<T: a::Has>() -> u8 { let (o, perm) = T::make(); a::claim::<T>(o, perm) }
        #[verifier::external_body]
        pub fn root() -> u8 { ext::<a::H>() }",
    );
    let err = verify_crates_with_crate_options(
        "raw_ptr_handover_postmono_shared_generic_from_upstream",
        vec![("a", None, a), ("b", None, b)],
        &["--compile"],
        &[("a", "--no-lifetime")],
    )
    .expect_err("expected the hand-over check to reject the program");
    assert_handover_at(err, &["ext::<a::H>()"]);
}

#[test]
// code that Verus does not verify uses a generic function that Verus does not verify, of a crate
// that has no MIR for it (built without the check, metadata only): rustc's collector cannot read the instance, and the check
// fails closed with an error that says how to rebuild the crate
fn raw_ptr_handover_postmono_no_mir_collector_fails_closed() {
    let a = crate_code("#[verifier::external_body] pub fn run<U>(u: U) -> U { u }");
    let b = crate_code("#[verifier::external_body] pub fn ext() -> u8 { a::run(0u8) }");
    match verify_crates_with_crate_options(
        "raw_ptr_handover_postmono_no_mir_collector_fails_closed",
        vec![("a", None, a), ("b", None, b)],
        &[],
        &[("a", "--no-lifetime"), ("a", "--emit=metadata")],
    ) {
        Err(err) => {
            assert!(
                err.errors.iter().any(|e| e.message.contains("missing optimized MIR")
                    && e.message.contains("in the crate `a`")),
                "{:?}",
                err.errors.iter().map(|e| e.message.clone()).collect::<Vec<_>>()
            );
            assert!(
                err.errors
                    .iter()
                    .any(|e| e.message.contains("rebuild that crate with `cargo verus`")),
                "{:?}",
                err.errors.iter().map(|e| e.message.clone()).collect::<Vec<_>>()
            );
        }
        Ok(_) => panic!("expected an error: the MIR of `a::run` is not available"),
    }
}

#[test]
// a generic function that Verus does not verify makes the instance of a verified one: found
// among rustc's mono items, also in a run that generates no code
fn raw_ptr_handover_postmono_unverified_generic_makes_instance() {
    assert_via_assoc(
        "raw_ptr_handover_postmono_unverified_generic_makes_instance",
        "fn g<T: Has>() -> (r: u8) ensures r == 5 { claim::<T>() }
        #[verifier::external_body]
        fn ext<T: Has>() -> u8 { g::<T>() }
        #[verifier::external_body]
        fn root() -> u8 { ext::<H>() }",
        &["ext::<H>()"],
    );
}

#[test]
// code that Verus does not verify runs, through a bound, a verified impl method with a type
// parameter of its own: the instance that it runs is among rustc's mono items
fn raw_ptr_handover_postmono_unverified_runs_generic_method() {
    assert_via_assoc(
        "raw_ptr_handover_postmono_unverified_runs_generic_method",
        "pub trait Tr2 { fn m2<X>(&self, x: X) -> (r: u8) ensures r == 5; }
        pub struct W2<T> { pub t: T }
        impl<T: Has> Tr2 for W2<T> { fn m2<X>(&self, x: X) -> (r: u8) { claim::<T>() } }
        #[verifier::external_body]
        fn ext<Y: Tr2>(y: &Y) -> u8 { y.m2(0u8) }
        fn bad() -> u8 { ext(&W2 { t: H }) }",
        &["ext(&W2 { t: H })"],
    );
}

test_verify_one_file! {
    // a verified blanket impl whose method calls std on `&Self`, and a generic method of a type
    // that holds a raw pointer, which nothing calls: accepted
    #[test] raw_ptr_handover_postmono_impls_that_nothing_runs verus_code! {
        use vstd::prelude::*;
        pub trait Dup: Sized { fn dup(&self) -> Self; }
        impl<T: Clone> Dup for T { fn dup(&self) -> T { self.clone() } }
        fn ok() -> u8 { let x = 3u8; x.dup() }
        pub struct S { pub p: *mut u8 }
        impl std::hash::Hash for S { fn hash<HH: std::hash::Hasher>(&self, state: &mut HH) {} }
        fn ok_vec() { let mut v: Vec<S> = Vec::new(); v.push(S { p: core::ptr::null_mut() }); }
    } => Ok(())
}

test_verify_one_file! {
    // a type parameter in the result of a function that takes a permission, and in the parameters
    // of a callback that it gets, is checked at the instances; `ptr_mut_ref` of a type
    // parameter's memory is not
    #[test] raw_ptr_handover_postmono_trusted_generic verus_code! {
        use vstd::prelude::*;
        use vstd::raw_ptr::*;
        #[verifier::external_body]
        fn get<T: 'static>(Tracked(perm): Tracked<&PointsTo<u8>>) -> &'static mut T { unimplemented!() }
        #[verifier::external_body]
        fn with_slot<T: 'static, F: FnOnce(&'static mut T)>(Tracked(perm): Tracked<&PointsTo<u8>>, f: F)
            requires forall|s: &'static mut T| f.requires((s,))
        { unimplemented!() }
        fn store<T: Copy + 'static>(t: T, Tracked(perm): Tracked<&PointsTo<u8>>) {
            let s = get::<T>(Tracked(perm));
            *s = t;
        }
        fn store_cb<T: Copy + 'static>(t: T, Tracked(perm): Tracked<&PointsTo<u8>>) {
            with_slot::<T, _>(Tracked(perm), move |s: &'static mut T| { *s = t; });
        }
        fn through<T>(p: *mut T, Tracked(perm): Tracked<&mut PointsTo<T>>)
            requires old(perm).ptr() == p, old(perm).is_init()
        {
            let r = ptr_mut_ref(p, Tracked(perm));
        }
        fn bad(p: *mut u8, Tracked(perm): Tracked<&PointsTo<u8>>) {
            store(p, Tracked(perm)); // FAILS
        }
        fn bad_cb(p: *mut u8, Tracked(perm): Tracked<&PointsTo<u8>>) {
            store_cb(p, Tracked(perm)); // FAILS
        }
        fn ok(p: *mut u8, Tracked(perm): Tracked<&PointsTo<u8>>, Tracked(perm2): Tracked<&mut PointsTo<*mut u8>>)
            requires old(perm2).ptr() == p as *mut *mut u8, old(perm2).is_init()
        {
            store(1u8, Tracked(perm));
            store_cb(1u8, Tracked(perm));
            through(p as *mut *mut u8, Tracked(perm2));
        }
    } => Err(err) => assert_handover_at(err, &["store(p, Tracked(perm))", "store_cb(p, Tracked(perm))"])
}

test_verify_one_file! {
    // A verified generic function gets types that mention its type parameters from code that Verus
    // does not verify: an out-parameter's referent (`&mut T`), a bound's method parameter (`X`), a
    // result that a wrapper passes on (`Option<&'static mut T>` from `Option<U>`), and a place in
    // a type that code can pick (`Option<T>`). Each instance is checked as the direct call is.
    #[test] raw_ptr_handover_postmono_lent_types verus_code! {
        use vstd::prelude::*;
        use vstd::raw_ptr::*;
        pub trait Sink<X> { fn put(&self, x: X); }
        pub struct Holder { pub p: *mut u8 }
        impl Sink<&'static mut *mut u8> for Holder { fn put(&self, x: &'static mut *mut u8) { *x = self.p; } }
        #[verifier::external_body]
        fn fill<U: 'static>(Tracked(perm): Tracked<&PointsTo<u8>>, x: &mut U) { unimplemented!() }
        #[verifier::external_body]
        fn with_sink<X: 'static, S: Sink<X>>(Tracked(perm): Tracked<&PointsTo<u8>>, s: S) { unimplemented!() }
        #[verifier::external_body]
        fn get<U: 'static>(Tracked(perm): Tracked<&PointsTo<u8>>) -> Option<U> { unimplemented!() }
        #[verifier::external_body]
        fn make<X: 'static>(Tracked(perm): Tracked<&PointsTo<u8>>) { unimplemented!() }
        fn w_targ<T: 'static>(Tracked(perm): Tracked<&PointsTo<u8>>) { make::<Option<&'static mut T>>(Tracked(perm)) }
        fn w_out<T: 'static>(Tracked(perm): Tracked<&PointsTo<u8>>, x: &mut T) { fill(Tracked(perm), x) }
        fn w_bound<X: 'static, S: Sink<X>>(Tracked(perm): Tracked<&PointsTo<u8>>, s: S) {
            with_sink::<X, S>(Tracked(perm), s)
        }
        fn g<U: 'static>(Tracked(perm): Tracked<&PointsTo<u8>>) -> Option<U> { get::<U>(Tracked(perm)) }
        fn f<T: 'static>(Tracked(perm): Tracked<&PointsTo<u8>>) -> Option<&'static mut T> {
            g::<&'static mut T>(Tracked(perm))
        }
        fn bad_out(Tracked(perm): Tracked<&PointsTo<u8>>) {
            let mut o: Option<&'static mut *mut u8> = None;
            w_out(Tracked(perm), &mut o); // FAILS
        }
        fn bad_bound(Tracked(perm): Tracked<&PointsTo<u8>>, p: *mut u8) {
            w_bound::<&'static mut *mut u8, Holder>(Tracked(perm), Holder { p }); // FAILS
        }
        fn bad_chain(Tracked(perm): Tracked<&PointsTo<u8>>) {
            let r = f::<*mut u8>(Tracked(perm)); // FAILS
        }
        fn bad_targ(Tracked(perm): Tracked<&PointsTo<u8>>) {
            w_targ::<*mut u8>(Tracked(perm)); // FAILS
        }
        // (types that lend no place)
        fn ok(Tracked(perm): Tracked<&PointsTo<u8>>, p: *mut u8) {
            let mut n: u8 = 0;
            w_out(Tracked(perm), &mut n);
            let mut q: Option<*mut u8> = None;
            w_out(Tracked(perm), &mut q);
            w_targ::<u8>(Tracked(perm));
            let r = f::<u8>(Tracked(perm));
            let s = g::<Option<*mut u8>>(Tracked(perm));
        }
    } => Err(err) => assert_handover_at(err, &["w_out(Tracked(perm), &mut o)", "w_bound::<&'static mut *mut u8, Holder>(Tracked(perm), Holder { p })", "f::<*mut u8>(Tracked(perm))", "w_targ::<*mut u8>(Tracked(perm))"])
}

test_verify_one_file! {
    // Each instance is checked as the direct call is, so a verified wrapper agrees with the call
    // that it wraps: a shared reference to a raw pointer, which verified code cannot write through,
    // is accepted (`ptr_ref2`'s shape); a shared reference to interior mutability that holds one is
    // rejected
    #[test] raw_ptr_handover_postmono_lent_types_agree_with_direct verus_code! {
        use vstd::prelude::*;
        use vstd::raw_ptr::*;
        use std::sync::Mutex;
        #[verifier::external_type_specification]
        #[verifier::external_body]
        #[verifier::reject_recursive_types(T)]
        pub struct ExMutex<T: ?Sized>(Mutex<T>);
        #[verifier::external_body]
        fn get<U: 'static>(Tracked(perm): Tracked<&PointsTo<u8>>) -> &'static U { unimplemented!() }
        fn w<T: 'static>(Tracked(perm): Tracked<&PointsTo<u8>>) -> &'static T { get::<T>(Tracked(perm)) }
        fn wc<T: 'static>(Tracked(perm): Tracked<&PointsTo<u8>>) -> &'static Mutex<Option<T>> {
            get::<Mutex<Option<T>>>(Tracked(perm))
        }
        fn ok(Tracked(perm): Tracked<&PointsTo<u8>>) {
            let a = get::<*mut u8>(Tracked(perm));
            let b = w::<*mut u8>(Tracked(perm));
        }
        fn bad(Tracked(perm): Tracked<&PointsTo<u8>>) {
            let c = wc::<*mut u8>(Tracked(perm)); // FAILS
        }
    } => Err(err) => assert_handover_at(err, &["wc::<*mut u8>(Tracked(perm))"])
}

test_verify_crates! {
    // across crates: an out-parameter's referent (`&mut T`), and a datatype of the first crate
    // (`Slot<T>` lends through `T` if `T` holds a raw pointer, so a closure type that takes one,
    // which holds none, is accepted)
    #[test] raw_ptr_handover_postmono_lent_types_cross_crate [
        "a" => verus_code! {
            use vstd::prelude::*;
            use vstd::raw_ptr::*;
            pub struct Slot<T: 'static> { pub s: Option<&'static mut T> }
            #[verifier::external_body]
            pub fn get<U: 'static>(Tracked(perm): Tracked<&PointsTo<u8>>) -> Slot<U> { unimplemented!() }
            pub fn w<T: 'static>(t: &T, Tracked(perm): Tracked<&PointsTo<u8>>) -> Slot<T> {
                get::<T>(Tracked(perm))
            }
            #[verifier::external_body]
            pub fn fill<U: 'static>(Tracked(perm): Tracked<&PointsTo<u8>>, x: &mut U) { unimplemented!() }
            pub fn w_out<T: 'static>(Tracked(perm): Tracked<&PointsTo<u8>>, x: &mut T) {
                fill(Tracked(perm), x)
            }
            pub trait Has { type Out: 'static; }
            #[verifier::external_body]
            pub fn get_out<T: Has>(Tracked(perm): Tracked<&PointsTo<u8>>) -> &'static mut T::Out { unimplemented!() }
            pub fn w_assoc<T: Has>(Tracked(perm): Tracked<&PointsTo<u8>>) -> &'static mut T::Out {
                get_out::<T>(Tracked(perm))
            }
        },
        "b" => verus_code! {
            use vstd::prelude::*;
            use vstd::raw_ptr::*;
            pub struct H3 { pub x: u8 }
            impl a::Has for H3 { type Out = *mut u8; }
            pub struct H4 { pub x: u8 }
            impl a::Has for H4 { type Out = u8; }
            fn ok(Tracked(perm): Tracked<&PointsTo<u8>>, p: *mut u8) {
                let r = a::w_assoc::<H4>(Tracked(perm));
                let c = |q: *mut u8| {};
                let s = a::w(&c, Tracked(perm));
                let mut n: u8 = 0;
                a::w_out(Tracked(perm), &mut n);
            }
            fn bad(Tracked(perm): Tracked<&PointsTo<u8>>, p: *mut u8) {
                let s = a::w(&p, Tracked(perm)); // FAILS
                let mut o: Option<&'static mut *mut u8> = None;
                a::w_out(Tracked(perm), &mut o); // FAILS
                let r = a::w_assoc::<H3>(Tracked(perm)); // FAILS
            }
        },
    ] => Err(err) => assert_handover_at(err, &["a::w(&p, Tracked(perm))", "a::w_out(Tracked(perm), &mut o)", "a::w_assoc::<H3>(Tracked(perm))"])
}

// `#[verifier::only_runs_its_closure]` (vstd's `spawn` and `join` carry it): the function moves
// its closure to a new thread, runs it and returns its result, and keeps nothing. The closure is
// then a callable that it runs, not a value that it owns: a closure that captures an `Arc` of a
// struct with an atomic (a vstd atomic counts as a raw pointer) may be spawned. Without the
// claim, the same function owns its closure, which lends that atomic, and is rejected.
test_verify_one_file! {
    #[test] raw_ptr_handover_only_runs_closure_spawn verus_code! {
        use vstd::prelude::*;
        use vstd::atomic::*;
        use std::sync::Arc;
        pub struct Shared { pub a: PAtomicU32 }
        #[verifier::external_body]
        #[verifier::writes_no_tracked_memory]
        fn owns<F: FnOnce() + Send + 'static>(f: F) { unimplemented!() }
        fn spawns() {
            let (a, Tracked(perm)) = PAtomicU32::new(0);
            let s = Arc::new(Shared { a });
            let h = vstd::thread::spawn(move || { let t = s; });
            let r = h.join();
        }
        fn owns_it() {
            let (a, Tracked(perm)) = PAtomicU32::new(0);
            let s = Arc::new(Shared { a });
            owns(move || { let t = s; }); // FAILS
        }
    } => Err(err) => assert_handover_at(err, &["owns(move"])
}

// The claim is only for vstd's two functions: it is rejected on any other function, also in
// trusted code and with a closure argument, and also without one
test_verify_one_file! {
    #[test] raw_ptr_handover_only_runs_closure_vstd_only verus_code! {
        use vstd::prelude::*;
        #[verifier::only_runs_its_closure]
        #[verifier::external_body]
        fn f<F: FnOnce()>(g: F) { unimplemented!() }
    } => Err(err) => assert_vir_error_msg(err, "`#[verifier::only_runs_its_closure]` is only allowed on functions of vstd")
}

test_verify_one_file! {
    #[test] raw_ptr_handover_only_runs_closure_needs_closure verus_code! {
        use vstd::prelude::*;
        #[verifier::only_runs_its_closure]
        #[verifier::external_body]
        fn f(x: u8) { unimplemented!() }
    } => Err(err) => assert_vir_error_msg(err, "`#[verifier::only_runs_its_closure]` is only allowed on functions of vstd")
}

test_verify_one_file! {
    #[test] raw_ptr_handover_only_runs_closure_needs_unverified_body verus_code! {
        use vstd::prelude::*;
        #[verifier::only_runs_its_closure]
        fn f<F: FnOnce()>(g: F) { }
    } => Err(err) => assert_vir_error_msg(err, "`#[verifier::only_runs_its_closure]` is only allowed on an `exec` function")
}

test_verify_one_file_with_options! {
    #[test] raw_ptr_handover_only_runs_closure_no_cheating ["--no-cheating"] => verus_code! {
        use vstd::prelude::*;
        #[verifier::only_runs_its_closure]
        #[verifier::external_body]
        fn f<F: FnOnce()>(g: F) { unimplemented!() }
    } => Err(err) => assert_vir_error_msg(err, "`#[verifier::only_runs_its_closure]` is only allowed on functions of vstd")
}

test_verify_one_file_with_options! {
    #[test] raw_ptr_handover_only_runs_closure_no_cheating_trusted ["--no-cheating"] => verus_code! {
        use vstd::prelude::*;
        #[verus::trusted]
        #[verifier::only_runs_its_closure]
        #[verifier::external_body]
        fn f<F: FnOnce()>(g: F) { unimplemented!() }
    } => Err(err) => assert_vir_error_msg(err, "`#[verifier::only_runs_its_closure]` is only allowed on functions of vstd")
}

// vstd's `spawn` and `join` under `--no-cheating`: vstd is trusted
test_verify_one_file_with_options! {
    #[test] raw_ptr_handover_only_runs_closure_vstd_no_cheating ["--no-cheating"] => verus_code! {
        use vstd::prelude::*;
        fn go() {
            let h = vstd::thread::spawn(move || -> u8 { 3 });
            let r = h.join();
        }
    } => Ok(())
}

// `join`'s result is checked as the closure's result: a handle whose result lends a place is
// rejected at `join`; one whose result is a raw pointer (a value that moves) is accepted
test_verify_one_file! {
    #[test] raw_ptr_handover_only_runs_closure_join_result verus_code! {
        use vstd::prelude::*;
        use vstd::thread::JoinHandle;
        pub struct SendPtr { pub p: *mut u8 }
        #[verifier::external]
        unsafe impl Send for SendPtr {}
        fn bad_join(h: JoinHandle<Vec<SendPtr>>) {
            let v = h.join(); // FAILS
        }
        fn ok_join(h: JoinHandle<*mut u8>, p: *mut u8) {
            let q = h.join();
            let h2 = vstd::thread::spawn(move || -> u8 { 3 });
            let r = h2.join();
        }
    } => Err(err) => assert_handover_at(err, &["let v = h.join()"])
}

// vstd's `spawn` with a closure whose result lends a place is still rejected
test_verify_one_file! {
    #[test] raw_ptr_handover_only_runs_closure_spawn_result_lends verus_code! {
        use vstd::prelude::*;
        pub struct SendPtr { pub p: *mut u8 }
        #[verifier::external]
        unsafe impl Send for SendPtr {}
        fn bad() {
            let h = vstd::thread::spawn(move || -> Vec<SendPtr> { Vec::new() }); // FAILS
        }
    } => Err(err) => assert_handover_at(err, &["vstd::thread::spawn(move"])
}

// A static whose type holds a vstd cell or atomic counts as holding a raw pointer and is rejected
// (a known false rejection: the example `statics`). Accepting one that no code that Verus does
// not verify names is not enough: a verified function can return a reference to it to such code.
test_verify_one_file! {
    #[test] raw_ptr_handover_static_cell_rejected verus_code! {
        use vstd::prelude::*;
        use vstd::cell::pcell::PCell;
        pub struct Holder { pub c: PCell<u8> }
        #[verifier::external]
        unsafe impl Sync for Holder {}
        exec static S: Holder ensures true {
            let (c, Tracked(pc)) = PCell::new(0u8);
            Holder { c }
        }
        fn user() -> &'static Holder { &S }
    } => Err(err) => assert_vir_error_msg(err, "Verus does not support a static of type `Holder` in verified code")
}

test_verify_one_file! {
    #[test] raw_ptr_handover_static_atomic_rejected verus_code! {
        use vstd::prelude::*;
        use vstd::atomic::PAtomicU32;
        pub struct HolderA { pub a: PAtomicU32 }
        #[verifier::external]
        unsafe impl Sync for HolderA {}
        exec static A: HolderA ensures true {
            let (a, Tracked(pa)) = PAtomicU32::new(0);
            HolderA { a }
        }
    } => Err(err) => assert_vir_error_msg(err, "Verus does not support a static of type `HolderA` in verified code")
}

test_verify_one_file! {
    // a raw pointer in a cell's type argument still counts
    #[test] raw_ptr_handover_static_cell_of_ptr verus_code! {
        use vstd::prelude::*;
        use vstd::cell::pcell::PCell;
        pub struct Holder { pub c: PCell<*mut u8> }
        #[verifier::external]
        unsafe impl Sync for Holder {}
        exec static S: Holder ensures true {
            let (c, Tracked(pc)) = PCell::new(core::ptr::null_mut());
            Holder { c }
        }
    } => Err(err) => assert_vir_error_msg(err, "Verus does not support a static of type `Holder` in verified code: verified code could store a raw pointer in it")
}

test_verify_one_file! {
    // an address with a type (`PPtr`) in a static still counts
    #[test] raw_ptr_handover_static_pptr verus_code! {
        use vstd::prelude::*;
        use vstd::simple_pptr::PPtr;
        pub struct Holder { pub p: Option<PPtr<u8>> }
        #[verifier::external]
        unsafe impl Sync for Holder {}
        exec static S: Holder ensures true { Holder { p: None } }
    } => Err(err) => assert_vir_error_msg(err, "Verus does not support a static of type `Holder` in verified code: verified code could store a raw pointer in it")
}

// A `dyn` value of a trait whose methods' signatures mention a raw pointer (`dyn Make`, not a
// `Fn` trait) lends a place wherever it passes to or comes from trusted code: the code can call
// its methods, and the hidden impl's results are values that it owns, or that it gives back.
test_verify_one_file! {
    #[test] raw_ptr_handover_trusted_dyn_trait_methods verus_code! {
        use vstd::prelude::*;
        use vstd::raw_ptr::*;
        pub struct Holder { pub slot: Option<&'static mut *mut u8> }
        pub trait Make { fn make(&self) -> Holder; }
        pub struct M {}
        impl Make for M { fn make(&self) -> Holder { Holder { slot: None } } }
        #[verifier::external_body]
        fn mk(Tracked(perm): Tracked<&PointsTo<u8>>) -> Box<dyn Make> { unimplemented!() }
        #[verifier::external_body]
        fn consume(Tracked(perm): Tracked<&PointsTo<u8>>, m: Box<dyn Make>) { unimplemented!() }
        fn bad_returned(Tracked(perm): Tracked<&PointsTo<u8>>) {
            let b = mk(Tracked(perm)); // FAILS
        }
        fn bad_passed(Tracked(perm): Tracked<&PointsTo<u8>>) {
            consume(Tracked(perm), Box::new(M {})); // FAILS
        }
    } => Err(err) => assert_handover_at(err, &["let b = mk(", "consume(Tracked(perm), Box::new"])
}

// The lending summary of a generic function that passes its closure to `spawn`: the closure's
// result (the callback's type) is recorded and checked where a caller
// instantiates them; its captures are not, since `spawn` does not own them.
test_verify_crates! {
    #[test] raw_ptr_handover_summaries_only_runs_closure_cross_crate [
        "a" => verus_code! {
            use vstd::prelude::*;
            pub struct SendPtr { pub p: *mut u8 }
            #[verifier::external]
            unsafe impl Send for SendPtr {}
            pub fn go<F: FnOnce() -> R + Send + 'static, R: Send + 'static>(f: F)
                requires f.requires(()),
            {
                let h = vstd::thread::spawn(f);
            }
        },
        "b" => verus_code! {
            use vstd::prelude::*;
            use vstd::atomic::*;
            use std::sync::Arc;
            pub struct Shared { pub a: PAtomicU32 }
            fn ok() {
                let (a, Tracked(perm)) = PAtomicU32::new(0);
                let s = Arc::new(Shared { a });
                a::go(move || { let t = s; });
            }
            fn bad_result() {
                a::go(move || -> Vec<a::SendPtr> { Vec::new() }); // FAILS
            }
        },
    ] => Err(err) => assert_handover_at(err, &["a::go(move || -> Vec"])
}

// After monomorphization: the closure of a function that claims `only_runs_its_closure` is a
// callable that it runs. A generic verified wrapper is checked at each instance: its callback's
// result and `join`'s result are measured at the instance's types, its captures are not.
test_verify_one_file! {
    #[test] raw_ptr_handover_postmono_only_runs_closure verus_code! {
        use vstd::prelude::*;
        use vstd::atomic::*;
        use std::sync::Arc;
        pub struct Shared { pub a: PAtomicU32 }
        pub struct SendPtr { pub p: *mut u8 }
        #[verifier::external]
        unsafe impl Send for SendPtr {}
        fn go<F: FnOnce() -> R + Send + 'static, R: Send + 'static>(f: F)
            requires f.requires(()),
        {
            let h = vstd::thread::spawn(f);
        }
        fn join_it<R>(h: vstd::thread::JoinHandle<R>) { let r = h.join(); }
        fn ok() {
            let (a, Tracked(perm)) = PAtomicU32::new(0);
            let s = Arc::new(Shared { a });
            go(move || { let t = s; });
            let h = vstd::thread::spawn(move || -> u8 { 3 });
            join_it(h);
        }
        fn bad_result() {
            go(move || -> Vec<SendPtr> { Vec::new() }); // FAILS
        }
        fn bad_join(h: vstd::thread::JoinHandle<Vec<SendPtr>>) {
            join_it(h); // FAILS
        }
    } => Err(err) => assert_handover_at(err, &["go(move || -> Vec", "join_it(h); // FAILS"])
}

// A static that holds a vstd cell is rejected (also where generic code that Verus does not verify
// names it)
test_verify_one_file! {
    #[test] raw_ptr_handover_postmono_static_cell_named_by_generic_external verus_code! {
        use vstd::prelude::*;
        use vstd::cell::pcell::PCell;
        pub struct Holder { pub c: PCell<u8> }
        #[verifier::external]
        unsafe impl Sync for Holder {}
        exec static S: Holder ensures true {
            let (c, Tracked(pc)) = PCell::new(0u8);
            Holder { c }
        }
        #[verifier::external]
        fn poke<T>(t: T) -> *const Holder { &raw const S }
    } => Err(err) => assert_vir_error_msg(err, "Verus does not support a static of type `Holder` in verified code")
}

// A verified `Drop` impl of a type that lends a place is rejected (S2): its `&mut self` may be a
// value that code that Verus does not verify owned and changed (it built the value itself, or
// took it from a place that it owned), so that `drop` stores a raw pointer into a place that this
// code reads later. The measure is `lends`; an own type parameter of the impl counts as lending.
test_verify_one_file! {
    #[test] raw_ptr_verified_drop_of_lending_type_rejected verus_code! {
        use vstd::prelude::*;
        pub struct Holder { pub slot: Option<&'static mut *mut u8>, pub p: *mut u8 }
        impl Drop for Holder {
            fn drop(&mut self) opens_invariants none no_unwind { } // FAILS
        }
    } => Err(err) => assert_handover_at(err, &["fn drop(&mut self)"])
}

#[test]
// a verified generic `Drop` impl of an upstream crate built with `--no-lifetime` (which skips
// its own check) is tested where a crate that Verus checks drops a value of its type: the test
// is on the impl, as in the crate's own check, so it holds for any instance
fn raw_ptr_verified_drop_of_lending_type_cross_crate() {
    let a = verus_code! {
        use vstd::prelude::*;
        pub struct Wrap<T> { pub t: T }
        impl<T> Drop for Wrap<T> {
            fn drop(&mut self) opens_invariants none no_unwind { }
        }
    };
    let b = verus_code! {
        use vstd::prelude::*;
        fn bad() { let _w = a::Wrap { t: 5u8 }; } // FAILS
    };
    let result = verify_crates_with_crate_options(
        "raw_ptr_verified_drop_of_lending_type_cross_crate",
        vec![("a", None, a), ("b", None, b)],
        &[],
        &[("a", "--no-lifetime")],
    );
    match result {
        Err(err) => assert_handover_at(err, &["let _w = a::Wrap"]),
        Ok(_) => panic!("expected the hand-over check to reject the use"),
    }
}

test_verify_one_file! {
    // a type parameter of the impl may be instantiated with a type that lends a place
    #[test] raw_ptr_verified_drop_of_generic_type_rejected verus_code! {
        use vstd::prelude::*;
        pub struct Wrap<T> { pub t: T }
        impl<T> Drop for Wrap<T> {
            fn drop(&mut self) opens_invariants none no_unwind { } // FAILS
        }
    } => Err(err) => assert_handover_at(err, &["fn drop(&mut self)"])
}

test_verify_one_file! {
    // a `dyn` value hides its type
    #[test] raw_ptr_verified_drop_of_dyn_holder_rejected verus_code! {
        use vstd::prelude::*;
        pub trait Tr {}
        pub struct Holder { pub b: Box<dyn Tr> }
        impl Drop for Holder {
            fn drop(&mut self) opens_invariants none no_unwind { } // FAILS
        }
    } => Err(err) => assert_handover_at(err, &["fn drop(&mut self)"])
}

test_verify_one_file! {
    // a type that lends no place may have a verified `Drop` impl: a raw pointer field, a
    // `PhantomData` of a type parameter, plain data
    #[test] raw_ptr_verified_drop_of_non_lending_type_ok verus_code! {
        use vstd::prelude::*;
        pub struct Node { pub p: *mut u8, pub n: u8 }
        impl Drop for Node {
            fn drop(&mut self) opens_invariants none no_unwind { }
        }
        pub struct Tag<T> { pub n: u8, pub m: core::marker::PhantomData<T> }
        impl<T> Drop for Tag<T> {
            fn drop(&mut self) opens_invariants none no_unwind { }
        }
        fn user(p: *mut u8) { let n = Node { p, n: 0 }; let t: Tag<*mut u8> = Tag { n: 0, m: core::marker::PhantomData }; }
    } => Ok(())
}

// What the first assumption of tcb.md covers and no check sees: a function that takes a permission
// and keeps the pointer that it is handed where other code reads it later. The program is
// accepted: the assumption says that such a function does not exist, and a reader checks it in the
// code of the functions that take a permission or claim `writes_no_tracked_memory`.
test_verify_one_file! {
    #[test] raw_ptr_handover_trusted_keeps_pointer_assumed verus_code! {
        use vstd::prelude::*;
        use vstd::raw_ptr::*;
        #[verifier::external_body]
        fn keep(Tracked(perm): Tracked<&PointsTo<u8>>, p: *mut u8) {
            static SLOT: core::sync::atomic::AtomicPtr<u8> =
                core::sync::atomic::AtomicPtr::new(core::ptr::null_mut());
            SLOT.store(p, core::sync::atomic::Ordering::Relaxed);
        }
        fn user(Tracked(perm): Tracked<&PointsTo<u8>>, p: *mut u8) {
            keep(Tracked(perm), p);
        }
    } => Ok(())
}

// The other shapes that the first assumption of tcb.md (S1) covers, and no check sees. Each program
// is accepted, and each function that Verus does not verify violates S1: the assumption says that
// no such function exists, and a reader checks that in the code of the functions that take a
// permission or claim `writes_no_tracked_memory`.
test_verify_one_file! {
    // it calls a verified function by name, with a place that it made (a static) and the pointer
    // that it was handed: the verified function stores the pointer there
    #[test] raw_ptr_handover_trusted_calls_verified_by_name_assumed verus_code! {
        use vstd::prelude::*;
        use vstd::raw_ptr::*;
        pub struct Holder { pub p: *mut u8 }
        impl Holder {
            pub fn put(&self, s: &'static mut *mut u8) { *s = self.p; }
        }
        #[verifier::external_body]
        fn keep(Tracked(perm): Tracked<&PointsTo<u8>>, h: &Holder) {
            static mut SLOT: *mut u8 = core::ptr::null_mut();
            unsafe { h.put(&mut *(&raw mut SLOT)); }
        }
        fn user(Tracked(perm): Tracked<&PointsTo<u8>>, p: *mut u8) {
            let h = Holder { p };
            keep(Tracked(perm), &h);
        }
    } => Ok(())
}

test_verify_one_file! {
    // it uses method syntax that resolves to verified code: a verified trait that is implemented for
    // a std type (`*mut u8`), and a std impl (`Option<V>::clone_from`) that forwards to a verified
    // impl (`V::clone_from`), with places that it made
    #[test] raw_ptr_handover_trusted_method_syntax_assumed verus_code! {
        use vstd::prelude::*;
        use vstd::raw_ptr::*;
        pub trait Ext {
            fn stash(&self, s: &'static mut *mut u8);
        }
        impl Ext for *mut u8 {
            fn stash(&self, s: &'static mut *mut u8) { *s = *self; }
        }
        pub struct V { pub p: *mut u8 }
        impl Clone for V {
            fn clone(&self) -> (r: V) { V { p: self.p } }
            fn clone_from(&mut self, source: &V) { self.p = source.p; }
        }
        #[verifier::external_body]
        fn keep_by_method(Tracked(perm): Tracked<&PointsTo<u8>>, p: *mut u8) {
            static mut SLOT: *mut u8 = core::ptr::null_mut();
            unsafe { p.stash(&mut *(&raw mut SLOT)); }
        }
        #[verifier::external_body]
        fn keep_by_forwarder(Tracked(perm): Tracked<&PointsTo<u8>>, v1: V, v2: V) {
            let o: &'static mut Option<V> = Box::leak(Box::new(Some(v1)));
            o.clone_from(&Some(v2));
        }
        fn user(Tracked(perm): Tracked<&PointsTo<u8>>, p: *mut u8) {
            keep_by_method(Tracked(perm), p);
            keep_by_forwarder(Tracked(perm), V { p }, V { p });
        }
    } => Ok(())
}

test_verify_one_file! {
    // its permission was made from nothing (`PointsToRaw::empty`: a counted type, no memory), so the
    // permission argument does not show that the caller owns the memory at the pointer
    #[test] raw_ptr_handover_trusted_empty_permission_assumed verus_code! {
        use vstd::prelude::*;
        use vstd::raw_ptr::*;
        #[verifier::external_body]
        fn keep(Tracked(perm): Tracked<PointsToRaw>, p: *mut u8) {
            static SLOT: core::sync::atomic::AtomicPtr<u8> =
                core::sync::atomic::AtomicPtr::new(core::ptr::null_mut());
            SLOT.store(p, core::sync::atomic::Ordering::Relaxed);
        }
        fn user(p: *mut u8) {
            let tracked e = PointsToRaw::empty(p@.provenance);
            keep(Tracked(e), p);
        }
    } => Ok(())
}

// The assumption that code that Verus does not verify makes no pointer from an integer (tcb.md): a
// function that does is accepted, and the address that verified code hands it is not checked.
test_verify_one_file! {
    #[test] raw_ptr_handover_address_integer_made_into_pointer_assumed verus_code! {
        use vstd::prelude::*;
        use vstd::raw_ptr::*;
        #[verifier::external_body]
        fn write_through(a: usize) { unsafe { *(a as *mut u8) = 7; } }
        fn user(p: *mut u8) {
            write_through(p as usize);
            write_through(p.addr());
        }
    } => Ok(())
}

// With `--no-lifetime` the hand-over check is not done (tcb.md), so a raw pointer handed to code
// that Verus does not verify is accepted.
test_verify_one_file_with_options! {
    #[test] raw_ptr_handover_no_lifetime_not_checked_assumed ["--no-lifetime"] => verus_code! {
        use vstd::prelude::*;
        #[verifier::external_body]
        fn keep(p: *mut u8) { }
        fn user(p: *mut u8) { keep(p); }
    } => Ok(())
}

// The own type parameters of a bound's method count as lending (`Hash::hash<H>`), whichever impl is
// selected, except std's own impl for a `Self` and trait arguments that are std's types only:
// std is parametric in them, and the code that takes a permission or claims
// `writes_no_tracked_memory` makes no value whose type has verified code (the first
// assumption of tcb.md), so no verified code runs with a type that it chooses.
test_verify_one_file! {
    #[test] raw_ptr_handover_trusted_bound_std_impl_ok verus_code! {
        use vstd::prelude::*;
        use vstd::raw_ptr::*;
        #[verifier::external_body]
        fn with_h<T: core::hash::Hash>(Tracked(perm): Tracked<&PointsTo<u8>>, t: &T) { }
        #[verifier::external_body]
        fn with_o<T: Ord>(Tracked(perm): Tracked<&PointsTo<u8>>, t: &T) { }
        fn ok(Tracked(perm): Tracked<&PointsTo<u8>>) {
            let x: u8 = 3;
            with_h::<u8>(Tracked(perm), &x);
            let y: (u8, bool) = (1, true);
            with_h::<(u8, bool)>(Tracked(perm), &y);
            with_o::<u8>(Tracked(perm), &x);
            let o: Option<u8> = None;
            with_o::<Option<u8>>(Tracked(perm), &o);
        }
    } => Ok(())
}

test_verify_one_file! {
    // a user's impl of the bound (verified, with its own type parameter `H`), and std's impl for a
    // type that holds a user's type, still count
    #[test] raw_ptr_handover_trusted_bound_user_impl_rejected verus_code! {
        use vstd::prelude::*;
        use vstd::raw_ptr::*;
        pub struct Holder { pub x: u8 }
        impl core::hash::Hash for Holder {
            fn hash<H: core::hash::Hasher>(&self, state: &mut H) { }
        }
        #[verifier::external_body]
        fn with_t<T: core::hash::Hash>(Tracked(perm): Tracked<&PointsTo<u8>>, t: &T) { }
        fn bad_user(Tracked(perm): Tracked<&PointsTo<u8>>) {
            let h = Holder { x: 3 };
            with_t::<Holder>(Tracked(perm), &h); // FAILS
        }
        fn bad_wrapped(Tracked(perm): Tracked<&PointsTo<u8>>) {
            let h: Option<Holder> = None;
            with_t::<Option<Holder>>(Tracked(perm), &h); // FAILS
        }
    } => Err(err) => assert_handover_at(err, &["with_t::<Holder>", "with_t::<Option<Holder>>"])
}

test_verify_one_file! {
    // a shared use of the received `Context` earlier in the body (`cx.waker().wake_by_ref()`, the
    // way a wrapper future re-arms itself) does not count against the `Context` that a later `poll`
    // call gets: a shared reborrow writes nothing
    #[test] raw_ptr_handover_poll_cx_waker_then_poll_ok verus_code! {
        use vstd::prelude::*;
        use std::future::Future;
        use std::pin::Pin;
        use std::task::{Context, Poll, Waker};
        #[verifier::external_type_specification]
        #[verifier::external_body]
        pub struct ExWaker(Waker);
        pub assume_specification<'a>[ Context::<'a>::waker ](cx: &Context<'a>) -> &'a Waker;
        pub assume_specification[ Waker::wake_by_ref ](w: &Waker);
        pub struct F;
        #[verifier::external]
        impl Future for F {
            type Output = u8;
            fn poll(self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<u8> { Poll::Ready(1) }
        }
        pub struct A;
        impl Future for A {
            type Output = u8;
            fn poll(self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<u8> {
                cx.waker().wake_by_ref();
                let mut f = F;
                let r = Pin::new(&mut f).poll(cx);
                proof { admit(); }
                r
            }
        }
    } => Ok(())
}

test_verify_one_file! {
    // a root (a `poll` impl or an `async` body) is also checked for its other parameters that hold
    // a `&mut Context` (a `Self` with such a field, an `async fn`'s parameter, which the body
    // captures): unverified code can call it with the `Context` that the executor supplied
    #[test] raw_ptr_handover_context_root_other_param_confined verus_code! {
        use vstd::prelude::*;
        use std::future::Future;
        use std::pin::Pin;
        use std::task::{Context, Poll, Waker};
        #[verifier::external_type_specification]
        #[verifier::external_body]
        pub struct ExWaker(Waker);
        pub assume_specification<'a>[ Context::<'a>::from_waker ](w: &'a Waker) -> Context<'a>;
        pub struct P<'a, 'b> { pub cx: &'a mut Context<'b>, pub w: &'static Waker }
        impl Future for P<'_, '_> {
            type Output = ();
            fn poll(self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<()> {
                let this = self.get_mut();
                *this.cx = Context::from_waker(this.w); // FAILS
                Poll::Ready(())
            }
        }
        async fn over(cx: &mut Context<'_>, w: &'static Waker) {
            *cx = Context::from_waker(w); // FAILS
        }
        pub struct Q { pub n: u8 }
        impl Future for Q {
            type Output = ();
            fn poll(self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<()> { Poll::Ready(()) }
        }
        async fn plain(n: u8) { Q { n }.await; }
    } => Err(err) => assert_handover_at(err, &["*this.cx = Context::from_waker(this.w)", "*cx = Context::from_waker(w)"])
}

test_verify_one_file! {
    // a function that takes a `Tracked` ghost value that is not one of vstd's permission types
    // (`Map`, `Seq`, a user's opaque tracked type) is not a function that takes a permission:
    // handing it a raw pointer is rejected
    #[test] raw_ptr_handover_tracked_non_permission_rejected verus_code! {
        use vstd::prelude::*;
        #[verifier::external_body]
        pub tracked struct Tok {}
        #[verifier::external_body]
        fn takes_map(Tracked(m): Tracked<Map<int, int>>, p: *mut u8) { }
        #[verifier::external_body]
        fn takes_seq(Tracked(s): Tracked<Seq<int>>, p: *mut u8) { }
        #[verifier::external_body]
        fn takes_tok(Tracked(t): Tracked<Tok>, p: *mut u8) { }
        // (a container of a permission is not a permission: the caller passes an empty one)
        #[verifier::external_body]
        fn takes_seq_perm(Tracked(s): Tracked<Seq<vstd::raw_ptr::PointsTo<u8>>>, p: *mut u8) { }
        #[verifier::external_body]
        fn takes_opt_perm(Tracked(o): Tracked<Option<vstd::raw_ptr::PointsTo<u8>>>, p: *mut u8) { }
        fn bad(
            Tracked(m): Tracked<Map<int, int>>,
            Tracked(s): Tracked<Seq<int>>,
            Tracked(t): Tracked<Tok>,
            Tracked(sp): Tracked<Seq<vstd::raw_ptr::PointsTo<u8>>>,
            Tracked(op): Tracked<Option<vstd::raw_ptr::PointsTo<u8>>>,
            p: *mut u8,
        ) {
            takes_map(Tracked(m), p); // FAILS
            takes_seq(Tracked(s), p); // FAILS
            takes_tok(Tracked(t), p); // FAILS
            takes_seq_perm(Tracked(sp), p); // FAILS
            takes_opt_perm(Tracked(op), p); // FAILS
        }
    } => Err(err) => assert_handover_at(err, &["takes_map(Tracked(m), p)", "takes_seq(Tracked(s), p)", "takes_tok(Tracked(t), p)", "takes_seq_perm(Tracked(sp), p)", "takes_opt_perm(Tracked(op), p)"])
}

test_verify_one_file! {
    // a function takes a permission only if one of its parameters is, at the top of its type,
    // `Tracked<P>`, `Tracked<&P>` or `Tracked<&mut P>` for a permission type `P`: a `Tracked<P>`
    // inside another type (`Option`, `Vec`, `Result`, a tuple) does not count, since the caller
    // passes `None`, `Vec::new()` or `Ok(0)` and needs no permission; the tokens `IsExposed` and
    // `Dealloc` track no memory and do not count either
    #[test] raw_ptr_handover_permission_must_be_the_parameters_own_type_rejected verus_code! {
        use vstd::prelude::*;
        use vstd::raw_ptr::*;
        #[verifier::external_body]
        fn takes_opt(o: Option<Tracked<PointsTo<u8>>>, p: *mut u8) { }
        #[verifier::external_body]
        fn takes_vec(v: Vec<Tracked<PointsTo<u8>>>, p: *mut u8) { }
        #[verifier::external_body]
        fn takes_res(r: Result<u8, Tracked<PointsTo<u8>>>, p: *mut u8) { }
        #[verifier::external_body]
        fn takes_opt_ref(o: Option<Tracked<&PointsTo<u8>>>, p: *mut u8) { }
        #[verifier::external_body]
        fn takes_tuple(t: (u8, Tracked<PointsTo<u8>>), p: *mut u8) { }
        #[verifier::external_body]
        fn takes_exposed(Tracked(e): Tracked<IsExposed>, p: *mut u8) { }
        #[verifier::external_body]
        fn takes_dealloc(Tracked(d): Tracked<Dealloc>, p: *mut u8) { }
        // (a permission itself, behind one reference or not, is the test)
        #[verifier::external_body]
        fn takes_perm(Tracked(a): Tracked<PointsTo<u8>>, p: *mut u8) { }
        #[verifier::external_body]
        fn takes_perm_ref(Tracked(a): Tracked<&PointsTo<u8>>, p: *mut u8) { }
        #[verifier::external_body]
        fn takes_perm_mut(Tracked(a): Tracked<&mut PointsTo<u8>>, p: *mut u8) { }
        #[verifier::external_body]
        fn takes_raw(Tracked(a): Tracked<PointsToRaw>, p: *mut u8) { }
        fn bad(
            o: Option<Tracked<PointsTo<u8>>>,
            v: Vec<Tracked<PointsTo<u8>>>,
            r: Result<u8, Tracked<PointsTo<u8>>>,
            or: Option<Tracked<&PointsTo<u8>>>,
            t: (u8, Tracked<PointsTo<u8>>),
            Tracked(e): Tracked<IsExposed>,
            Tracked(d): Tracked<Dealloc>,
            Tracked(a): Tracked<PointsTo<u8>>,
            Tracked(b): Tracked<&PointsTo<u8>>,
            Tracked(c): Tracked<&mut PointsTo<u8>>,
            Tracked(w): Tracked<PointsToRaw>,
            p: *mut u8,
        ) {
            takes_opt(o, p); // FAILS
            takes_vec(v, p); // FAILS
            takes_res(r, p); // FAILS
            takes_opt_ref(or, p); // FAILS
            takes_tuple(t, p); // FAILS
            takes_exposed(Tracked(e), p); // FAILS
            takes_dealloc(Tracked(d), p); // FAILS
            takes_perm(Tracked(a), p);
            takes_perm_ref(Tracked(b), p);
            takes_perm_mut(Tracked(c), p);
            takes_raw(Tracked(w), p);
        }
    } => Err(err) => assert_handover_at(err, &["takes_opt(o, p)", "takes_vec(v, p)", "takes_res(r, p)", "takes_opt_ref(or, p)", "takes_tuple(t, p)", "takes_exposed(Tracked(e), p)", "takes_dealloc(Tracked(d), p)"])
}

test_verify_one_file! {
    // vstd's permission types are identified by the vstd crate, not by a module named `vstd`:
    // a crate's own `vstd::raw_ptr::PointsTo` is not a permission type
    #[test] raw_ptr_handover_user_vstd_module_is_not_a_permission_rejected verus_code! {
        pub mod vstd {
            pub mod raw_ptr {
                #[verifier::external_body]
                pub tracked struct PointsTo { }
                #[verifier::external_body]
                pub proof fn fake() -> (tracked r: PointsTo) { unimplemented!() }
            }
        }
        #[verifier::external_body]
        fn g(Tracked(s): Tracked<crate::vstd::raw_ptr::PointsTo>, p: *mut u8) { }
        fn bad(p: *mut u8) {
            let tracked f = crate::vstd::raw_ptr::fake();
            g(Tracked(f), p); // FAILS
        }
    } => Err(err) => assert_handover_at(err, &["g(Tracked(f), p)"])
}

test_verify_one_file_with_options! {
    // The type of a future that wraps another one contains the inner type again in its generic
    // arguments and in its captures: the check of the drop glue and the types it folds takes time
    // linear in the length of a chain of distinct `async fn`s, not exponential (this chain would
    // not finish). Without `--no-verify`, the verification of such a chain is slow too,
    // independently of this check
    #[test] raw_ptr_handover_nested_futures_check_in_linear_time ["--no-verify"] => verus_code! {
        use vstd::prelude::*;
        async fn a0() {}
        async fn w1<F>(f: F) { let _g = f; }
        async fn w2<F>(f: F) { let _g = f; }
        async fn w3<F>(f: F) { let _g = f; }
        async fn w4<F>(f: F) { let _g = f; }
        async fn w5<F>(f: F) { let _g = f; }
        async fn w6<F>(f: F) { let _g = f; }
        async fn w7<F>(f: F) { let _g = f; }
        async fn w8<F>(f: F) { let _g = f; }
        async fn w9<F>(f: F) { let _g = f; }
        async fn w10<F>(f: F) { let _g = f; }
        async fn w11<F>(f: F) { let _g = f; }
        async fn w12<F>(f: F) { let _g = f; }
        async fn w13<F>(f: F) { let _g = f; }
        async fn w14<F>(f: F) { let _g = f; }
        async fn w15<F>(f: F) { let _g = f; }
        async fn w16<F>(f: F) { let _g = f; }
        async fn w17<F>(f: F) { let _g = f; }
        async fn w18<F>(f: F) { let _g = f; }
        async fn w19<F>(f: F) { let _g = f; }
        async fn w20<F>(f: F) { let _g = f; }
        async fn w21<F>(f: F) { let _g = f; }
        async fn w22<F>(f: F) { let _g = f; }
        async fn w23<F>(f: F) { let _g = f; }
        async fn w24<F>(f: F) { let _g = f; }
        async fn w25<F>(f: F) { let _g = f; }
        async fn w26<F>(f: F) { let _g = f; }
        async fn w27<F>(f: F) { let _g = f; }
        async fn w28<F>(f: F) { let _g = f; }
        async fn w29<F>(f: F) { let _g = f; }
        async fn w30<F>(f: F) { let _g = f; }
        async fn w31<F>(f: F) { let _g = f; }
        async fn w32<F>(f: F) { let _g = f; }
        async fn w33<F>(f: F) { let _g = f; }
        async fn w34<F>(f: F) { let _g = f; }
        async fn w35<F>(f: F) { let _g = f; }
        async fn w36<F>(f: F) { let _g = f; }
        async fn w37<F>(f: F) { let _g = f; }
        async fn w38<F>(f: F) { let _g = f; }
        async fn w39<F>(f: F) { let _g = f; }
        async fn w40<F>(f: F) { let _g = f; }
        fn go() { let _x = w40(w39(w38(w37(w36(w35(w34(w33(w32(w31(w30(w29(w28(w27(w26(w25(w24(w23(w22(w21(w20(w19(w18(w17(w16(w15(w14(w13(w12(w11(w10(w9(w8(w7(w6(w5(w4(w3(w2(w1(a0())))))))))))))))))))))))))))))))))))))))); }
    } => Ok(())
}
