#![feature(rustc_private)]
#[macro_use]
mod common;
use common::*;

test_verify_one_file_with_options! {
    #[test] test_no_cheating_external_body ["--no-cheating"] => verus_code! {
        #[verifier::external_body] fn no_good() // FAILS
        {}
    } => Err(e) => assert_one_fails(e)
}

test_verify_one_file_with_options! {
    #[test] test_no_cheating_external_body_trait ["--no-cheating"] => verus_code! {
        trait A {
            #[verifier::external_body] fn no_good(&self) // FAILS
            {}
        }
    } => Err(e) => assert_one_fails(e)
}

test_verify_one_file_with_options! {
    #[test] test_no_cheating_external_body_trait_impl ["--no-cheating"] => verus_code! {
        trait A {
            fn no_good(&self) {}
        }

        struct S;

        impl A for S {
            #[verifier::external_body] fn no_good(&self) // FAILS
            {}
        }
    } => Err(e) => assert_one_fails(e)
}

test_verify_one_file_with_options! {
    #[test] test_no_cheating_assume ["--no-cheating"] => verus_code! {
        proof fn test() {
            assume(1 + 1 == 3); // FAILS
        }
    } => Err(e) => assert_one_fails(e)
}

test_verify_one_file_with_options! {
    #[test] test_no_cheating_admit ["--no-cheating"] => verus_code! {
        proof fn test() {
            admit(); // FAILS
        }
    } => Err(e) => assert_one_fails(e)
}

test_verify_one_file_with_options! {
    #[test] test_no_cheating_assume_proof_block ["--no-cheating"] => verus_code! {
        fn test() {
            proof {
                assume(1 + 1 == 3); // FAILS
            }
        }
    } => Err(e) => assert_one_fails(e)
}

test_verify_one_file_with_options! {
    #[test] test_no_cheating_admit_proof_block ["--no-cheating"] => verus_code! {
        fn test() {
            proof {
                admit(); // FAILS
            }
        }
    } => Err(e) => assert_one_fails(e)
}

test_verify_one_file_with_options! {
    #[test] test_no_cheating_assume_spec ["--no-cheating"] => verus_code! {
        use vstd::prelude::*;
        pub assume_specification<T, U> [Option::<(T, U)>::unzip](a: Option<(T, U)>) // FAILS
            -> (r: (Option<T>, Option<U>))
            ensures false
        ;
    } => Err(e) => assert_one_fails(e)
}

test_verify_one_file_with_options! {
    #[test] test_no_cheating_via_fn ["--no-cheating", "--no-verify"] => verus_code! {
        spec fn up(i: int) -> int
            decreases i via no_good
        {
            up(i + 1)
        }

        #[verifier::external_body]
        #[via_fn]
        proof fn no_good(i: int) // FAILS
        {}
    } => Err(e) => assert_one_fails(e)
}

test_verify_one_file_with_options! {
    #[test] test_no_cheating_admit_exec_allows_no_decreases_clause ["--no-cheating"] => verus_code! {
        #[verifier::assume_termination]
        fn a(mut i: u64)
            requires i <= 10,
        {
            a(i)
        }
    } => Err(err) => assert_vir_error_msg(err, "`#[verifier::assume_termination]` not allowed with `--no-cheating`")
}

test_verify_one_file_with_options! {
    #[test] test_no_cheating_external_type_specification_ok ["--no-cheating"] => verus_code! {
        #[verifier::external]
        struct SomeStruct { t: u64 }

        #[verifier::external_type_specification]
        struct ExSomeStruct(SomeStruct);

        fn test() {
            let ss = SomeStruct { t: 5 };
            assert(ss.t == 5);
        }
    } => Ok(())
}

test_verify_one_file_with_options! {
    #[test] test_no_cheating_external_type_specification_external_body ["--no-cheating"] => verus_code! {
        #[verifier::external]
        struct SomeStruct { t: u64 }

        #[verifier::external_type_specification]
        #[verifier::external_body]
        struct ExSomeStruct(SomeStruct);
    } => Err(err) => assert_vir_error_msg(err, "`external_type_specification` cannot be used with `external_body` in untrusted code")
}

test_verify_one_file_with_options! {
    #[test] test_no_cheating_external_type_specification_drop ["--no-cheating"] => verus_code! {
        #[verus::trusted]
        #[verifier::external]
        struct SomeStruct { t: u64 }

        #[verus::trusted]
        #[verifier::external]
        impl Drop for SomeStruct {
            fn drop(&mut self) { }
        }

        #[verifier::external_type_specification]
        struct ExSomeStruct(SomeStruct);
    } => Err(err) => assert_vir_error_msg(err, "`external_type_specification` cannot be used for a type with a `Drop` impl in untrusted code")
}

test_verify_one_file_with_options! {
    #[test] test_no_cheating_external_type_specification_drop_enum ["--no-cheating"] => verus_code! {
        #[verus::trusted]
        #[verifier::external]
        enum SomeEnum { A, B }

        #[verus::trusted]
        #[verifier::external]
        impl Drop for SomeEnum {
            fn drop(&mut self) { }
        }

        #[verifier::external_type_specification]
        struct ExSomeEnum(SomeEnum);
    } => Err(err) => assert_vir_error_msg(err, "`external_type_specification` cannot be used for a type with a `Drop` impl in untrusted code")
}

test_verify_one_file! {
    #[test] test_external_type_specification_drop_and_external_body_without_no_cheating verus_code! {
        #[verifier::external]
        struct SomeStruct { t: u64 }

        #[verifier::external]
        impl Drop for SomeStruct {
            fn drop(&mut self) { }
        }

        #[verifier::external_type_specification]
        #[verifier::external_body]
        struct ExSomeStruct(SomeStruct);
    } => Ok(())
}

const EXTERNAL_DERIVE_ERR: &str = "`#[verifier::external_derive]` not allowed with `--no-cheating` unless both the type and the derived impl are trusted";

test_verify_one_file_with_options! {
    #[test] test_no_cheating_external_derive ["--no-cheating"] => verus_code! {
        pub trait Tr { fn f() -> (r: u64) ensures r == 1; }

        #[verifier::external_derive]
        pub struct A { i: u64 }

        #[automatically_derived]
        impl Tr for A { fn f() -> u64 { 0 } }

        fn g<T: Tr>() -> (r: u64) ensures r == 1 { T::f() }
        fn test() -> (r: u64) ensures r == 1 { g::<A>() }
    } => Err(err) => assert_vir_error_msg(err, EXTERNAL_DERIVE_ERR)
}

test_verify_one_file_with_options! {
    #[test] test_no_cheating_external_derive_list ["--no-cheating"] => verus_code! {
        #[derive(Clone)]
        #[verifier::external_derive(Clone)]
        struct X { u: u64 }
    } => Err(err) => assert_vir_error_msg(err, EXTERNAL_DERIVE_ERR)
}

test_verify_one_file_with_options! {
    #[test] test_no_cheating_external_derive_untrusted_impl ["--no-cheating"] => verus_code! {
        pub trait Tr { fn f() -> (r: u64) ensures r == 1; }

        #[verus::trusted]
        mod m {
            #[verifier::external_derive]
            pub struct A { i: u64 }
        }

        #[automatically_derived]
        impl Tr for m::A { fn f() -> u64 { 0 } }

        fn g<T: Tr>() -> (r: u64) ensures r == 1 { T::f() }
        fn test() -> (r: u64) ensures r == 1 { g::<m::A>() }
    } => Err(err) => assert_vir_error_msg(err, EXTERNAL_DERIVE_ERR)
}

test_verify_one_file_with_options! {
    #[test] test_no_cheating_external_derive_trusted_type_only ["--no-cheating"] => verus_code! {
        // The derived impl's parent is the enclosing module, which is untrusted
        #[derive(Clone)]
        #[verus::trusted]
        #[verifier::external_derive]
        struct X { u: u64 }
    } => Err(err) => assert_vir_error_msg(err, EXTERNAL_DERIVE_ERR)
}

test_verify_one_file_with_options! {
    #[test] test_no_cheating_external_derive_trusted ["--no-cheating"] => verus_code! {
        #[verus::trusted]
        mod m {
            #[derive(Clone, Copy)]
            #[verifier::external_derive]
            pub struct X { u: u64 }
        }
    } => Ok(())
}

test_verify_one_file_with_options! {
    #[test] test_no_cheating_external_derive_untrusted_type ["--no-cheating"] => verus_code! {
        pub trait Tr { fn f() -> (r: u64) ensures r == 1; }

        #[verifier::external_derive]
        pub struct A { i: u64 }

        #[verus::trusted]
        mod m {
            #[automatically_derived]
            impl super::Tr for super::A { fn f() -> u64 { 0 } }
        }
    } => Err(err) => assert_vir_error_msg(err, EXTERNAL_DERIVE_ERR)
}

// Verus takes an impl that it does not verify (outside `verus!`, or `#[verifier::external]`) to
// meet its trait's specification; with `--no-cheating`, relying on that is rejected.
test_verify_one_file_with_options! {
    // without the check, Verus would prove `a == b`, and the program would print `a = 0, b = 1`
    #[test] test_no_cheating_unverified_impl_generic_call ["--no-cheating"] => code! {
        use vstd::prelude::*;
        use std::sync::atomic::{AtomicU32, Ordering};
        verus! {
        pub trait Tr {
            spec fn sv() -> u32;
            fn v() -> (r: u32) ensures r == Self::sv();
        }
        fn get<T: Tr>() -> (r: u32) ensures r == T::sv() { T::v() }
        fn test() {
            let a = get::<u16>();
            let b = get::<u16>();
            assert(a == b);
        }
        }
        static C: AtomicU32 = AtomicU32::new(0);
        #[verifier::external]
        impl Tr for u16 {
            fn sv() -> u32 { 0 }
            fn v() -> u32 { C.fetch_add(1, Ordering::SeqCst) }
        }
    } => Err(err) => assert_vir_error_msg(err, "Tr` that Verus does not verify")
}

test_verify_one_file_with_options! {
    #[test] test_no_cheating_unverified_impl_dyn ["--no-cheating"] => code! {
        use vstd::prelude::*;
        verus! {
        pub trait Tr {
            spec fn sv(&self) -> u32;
            fn v(&self) -> (r: u32) ensures r == self.sv();
        }
        fn get(d: &dyn Tr) -> (r: u32) ensures r == d.sv() { d.v() }
        fn test() {
            let x: u16 = 0;
            let a = get(&x);
        }
        }
        impl Tr for u16 {
            fn sv(&self) -> u32 { 0 }
            fn v(&self) -> u32 { 1 }
        }
    } => Err(err) => assert_vir_error_msg(err, "Tr` that Verus does not verify")
}

test_verify_one_file_with_options! {
    // a proof method's specification is assumed even without a call that uses the impl:
    // the broadcast lemma below is instantiated for `u8` by the solver
    #[test] test_no_cheating_unverified_impl_proof_method ["--no-cheating"] => code! {
        use vstd::prelude::*;
        verus! {
        pub trait Tr { proof fn lemma() ensures false; }
        pub open spec fn foo<T>() -> int { 7 }
        pub broadcast proof fn bl<T: Tr>() ensures #[trigger] foo::<T>() == 0 { T::lemma(); }
        proof fn test() ensures false {
            broadcast use bl;
            assert(foo::<u8>() == 0);
        }
        }
        impl Tr for u8 { fn lemma() {} }
    } => Err(err) => assert_vir_error_msg(err, "is not verified, but Verus assumes that its proof function")
}

test_verify_one_file_with_options! {
    // vstd's `RangeBounds` specification says `start_bound` returns `spec_start_bound()`,
    // which an unverified impl need not do: without the check, Verus would prove `s == t`
    #[test] test_no_cheating_unverified_impl_std_trait ["--no-cheating"] => code! {
        use vstd::prelude::*;
        use core::ops::{Bound, RangeBounds};
        verus! {
        pub struct R;
        fn start_deterministic(r: &R) {
            let s = r.start_bound();
            let t = r.start_bound();
            assert(s == t);
        }
        }
        impl RangeBounds<usize> for R {
            fn start_bound(&self) -> Bound<&usize> { Bound::Unbounded }
            fn end_bound(&self) -> Bound<&usize> { Bound::Unbounded }
        }
    } => Err(err) => assert_vir_error_msg(err, "RangeBounds` that Verus does not verify")
}

test_verify_one_file_with_options! {
    // accepted: a trusted unverified impl, a verified impl, an unverified impl that inherits
    // the trait's only method, a specified (verified) default, and std's derives
    #[test] test_no_cheating_unverified_impl_allowed ["--no-cheating"] => code! {
        use vstd::prelude::*;
        verus! {
        // a trusted impl may only refer to trusted items (here, the trait)
        #[verus::trusted]
        pub trait Tr {
            spec fn sv() -> u32;
            fn v() -> (r: u32) ensures r == Self::sv();
        }
        fn get<T: Tr>() -> (r: u32) ensures r == T::sv() { T::v() }
        impl Tr for u32 {
            open spec fn sv() -> u32 { 7 }
            fn v() -> (r: u32) { 7 }
        }
        pub trait WithDefault {
            fn d(&self) -> (r: u8) ensures r == 1 { 1 }
        }
        fn call_d<T: WithDefault>(t: &T) -> (r: u8) ensures r == 1 { t.d() }
        #[derive(PartialEq, Eq, Clone, Copy, Debug, Hash)]
        pub struct K { pub a: u8 }
        fn test() {
            let a = get::<u32>();
            assert(a == 7);
            let b = get::<u16>();
            let d = call_d(&5u8);
            assert(d == 1);
            let mut m: std::collections::HashMap<K, u8> = std::collections::HashMap::new();
            m.insert(K { a: 1 }, 2);
        }
        }
        #[verus::trusted]
        impl Tr for u16 {
            fn sv() -> u32 { 0 }
            fn v() -> u32 { 0 }
        }
        impl WithDefault for u8 {}
    } => Ok(())
}

test_verify_one_file! {
    // without `--no-cheating`, an unverified impl is still taken to meet the specification
    #[test] test_unverified_impl_allowed_without_no_cheating code! {
        use vstd::prelude::*;
        verus! {
        pub trait Tr {
            spec fn sv() -> u32;
            fn v() -> (r: u32) ensures r == Self::sv();
        }
        fn get<T: Tr>() -> (r: u32) ensures r == T::sv() { T::v() }
        fn test() {
            let a = get::<u16>();
        }
        }
        impl Tr for u16 {
            fn sv() -> u32 { 0 }
            fn v() -> u32 { 0 }
        }
    } => Ok(())
}

const NO_CHEATING_TRAITS_A: &str = verus_code_str! {
    pub open spec fn g(n: int) -> bool { false }
    pub trait Laws { proof fn law(n: int) ensures g(n); }
    pub proof fn generic<T: Laws>() ensures false { T::law(0); }
    pub trait Oracle { fn ask() -> (r: u8) ensures false; }
    pub fn generic_exec<T: Oracle>() ensures false { let _ = T::ask(); }
};

#[test]
fn test_no_cheating_unverified_impl_of_imported_proof_trait() {
    // the methods of a trait from a verified dependency are not in this crate's pruned VIR
    let result = verify_crates(
        "test_no_cheating_unverified_impl_of_imported_proof_trait",
        vec![
            ("a", NO_CHEATING_TRAITS_A.to_string()),
            (
                "c",
                code! {
                    use vstd::prelude::*;
                    verus! {
                    pub struct Proofs;
                    proof fn derive_false() ensures false { a::generic::<Proofs>(); }
                    }
                    impl a::Laws for Proofs { fn law(_n: vstd::prelude::int) {} }
                },
            ),
        ],
        &["--no-cheating"],
    );
    assert_vir_error_msg(
        result.unwrap_err(),
        "is not verified, but Verus assumes that its proof function",
    );
}

#[test]
fn test_no_cheating_unverified_impl_of_imported_exec_trait() {
    let result = verify_crates(
        "test_no_cheating_unverified_impl_of_imported_exec_trait",
        vec![
            ("a", NO_CHEATING_TRAITS_A.to_string()),
            (
                "c",
                code! {
                    use vstd::prelude::*;
                    verus! {
                    pub struct Proofs;
                    fn derive_false_exec() { a::generic_exec::<Proofs>(); assert(false); }
                    }
                    impl a::Oracle for Proofs { fn ask() -> u8 { 0 } }
                },
            ),
        ],
        &["--no-cheating"],
    );
    assert_vir_error_msg(result.unwrap_err(), "Oracle` that Verus does not verify");
}

test_verify_one_file_with_options! {
    // the impl's bound names a trait that Verus does not know, so the impl is not in the VIR
    #[test] test_no_cheating_unverified_impl_dropped_by_bound ["--no-cheating"] => code! {
        use vstd::prelude::*;
        pub trait Hidden {}
        impl Hidden for u8 {}
        verus! {
        pub trait Oracle { fn ask() -> (r: u8) ensures false; }
        pub struct W<T>(pub T);
        fn generic<T: Oracle>() { let _ = T::ask(); assert(false); }
        fn use_it() { generic::<W<u8>>(); }
        }
        impl<T: Hidden> Oracle for W<T> { fn ask() -> u8 { 0 } }
    } => Err(err) => assert_vir_error_msg(err, "Oracle` that Verus does not verify")
}

test_verify_one_file_with_options! {
    // the impl's associated type is a type that Verus does not know, so the impl is not in
    // the VIR
    #[test] test_no_cheating_unverified_impl_dropped_by_assoc_type ["--no-cheating"] => code! {
        use vstd::prelude::*;
        pub struct Hidden;
        verus! {
        pub open spec fn g(n: int) -> bool { false }
        pub trait Laws { type A; proof fn law(n: int) ensures g(n); }
        pub struct Proofs;
        proof fn generic<T: Laws>() ensures false { T::law(0); }
        proof fn derive_false() ensures false { generic::<Proofs>(); }
        }
        impl Laws for Proofs { type A = Hidden; fn law(n: vstd::prelude::int) {} }
    } => Err(err) => assert_vir_error_msg(err, "Laws` that Verus does not verify")
}

test_verify_one_file_with_options! {
    // the unverified impl satisfies the bound of a verified impl's associated type
    #[test] test_no_cheating_unverified_impl_assoc_type_bound ["--no-cheating"] => code! {
        use vstd::prelude::*;
        verus! {
        pub trait Oracle { fn ask() -> (r: u8) ensures false; }
        pub trait Tr { type O: Oracle; }
        pub struct O;
        pub struct X;
        impl Tr for X { type O = O; }
        fn generic<T: Tr>() { let _ = T::O::ask(); assert(false); }
        fn use_it() { generic::<X>(); }
        }
        impl Oracle for O { fn ask() -> u8 { 0 } }
    } => Err(err) => assert_vir_error_msg(err, "Oracle` that Verus does not verify")
}

test_verify_one_file_with_options! {
    // the unverified impl satisfies the bound of an opaque return type
    #[test] test_no_cheating_unverified_impl_opaque_type ["--no-cheating"] => code! {
        use vstd::prelude::*;
        verus! {
        pub trait Oracle { fn ask(&self) -> (r: u8) ensures false; }
        pub struct O;
        fn mk() -> impl Oracle { O }
        fn use_it() { let o = mk(); o.ask(); assert(false); }
        }
        impl Oracle for O { fn ask(&self) -> u8 { 0 } }
    } => Err(err) => assert_vir_error_msg(err, "Oracle` that Verus does not verify")
}

// A crate is trusted by the items it defines, not by its name.
const NO_CHEATING_ORACLE_IMPL: &str = code_str! {
    use vstd::prelude::*;
    verus! {
    pub trait Oracle { fn ask() -> (r: u8) ensures false; }
    pub struct O;
    fn generic<T: Oracle>() { let _ = T::ask(); assert(false); }
    fn use_it() { generic::<O>(); }
    }
    impl Oracle for O { fn ask() -> u8 { 0 } }
};

#[test]
fn test_no_cheating_unverified_impl_in_crate_named_std() {
    let result = verify_crates(
        "test_no_cheating_unverified_impl_in_crate_named_std",
        vec![("std", NO_CHEATING_ORACLE_IMPL.to_string())],
        &["--no-cheating"],
    );
    assert_vir_error_msg(result.unwrap_err(), "Oracle` that Verus does not verify");
}

#[test]
fn test_no_cheating_unverified_impl_in_crate_named_verus_builtin() {
    let result = verify_crates(
        "test_no_cheating_unverified_impl_in_crate_named_verus_builtin",
        vec![("verus_builtin", NO_CHEATING_ORACLE_IMPL.to_string())],
        &["--no-cheating"],
    );
    assert_vir_error_msg(result.unwrap_err(), "Oracle` that Verus does not verify");
}

// An unverified impl in a dependency is rejected where it is used, also if the current crate
// has an `external_type_specification` for its type.
fn no_cheating_unverified_impl_in_dependency(name: &str, dep_impl: &str, use_it: &str) -> TestErr {
    let dep =
        format!("{}{}\npub struct P;\n{}", NO_CHEATING_TRAITS_A, "use vstd::prelude::*;", dep_impl);
    let user = format!(
        "{}{}",
        "use vstd::prelude::*;\n",
        verus_code_str! {
            #[verifier::external_type_specification]
            pub struct ExP(a::P);
        },
    );
    let result = verify_crates(
        name,
        vec![("a", dep), ("c", format!("{user}\nverus! {{ {use_it} }}"))],
        &["--no-cheating"],
    );
    result.unwrap_err()
}

#[test]
fn test_no_cheating_unverified_impl_in_dependency_proof() {
    let err = no_cheating_unverified_impl_in_dependency(
        "test_no_cheating_unverified_impl_in_dependency_proof",
        "impl Laws for P { fn law(_n: vstd::prelude::int) {} }",
        "proof fn derive_false() ensures false { a::generic::<a::P>(); }",
    );
    assert_vir_error_msg(err, "(in a dependency, ");
}

#[test]
fn test_no_cheating_unverified_impl_in_dependency_exec() {
    let err = no_cheating_unverified_impl_in_dependency(
        "test_no_cheating_unverified_impl_in_dependency_exec",
        "impl Oracle for P { fn ask() -> u8 { 0 } }",
        "fn derive_false_exec() { a::generic_exec::<a::P>(); assert(false); }",
    );
    assert_vir_error_msg(err, "Oracle` that Verus does not verify");
}

// Verified code may assume the type invariant of a value that a trait method returns or leaves
// in a `&mut` parameter, so an unverified impl of such a method is an assumption.
test_verify_one_file_with_options! {
    #[test] test_no_cheating_unverified_impl_type_invariant_proof ["--no-cheating"] => code! {
        use vstd::prelude::*;
        verus! {
        pub struct S { x: u8 }
        impl S {
            #[verifier::type_invariant]
            spec fn inv(&self) -> bool { false }
        }
        pub trait Mk { proof fn mk() -> (tracked s: S); }
        pub open spec fn foo<T>() -> int { 7 }
        pub broadcast proof fn bl<T: Mk>() ensures #[trigger] foo::<T>() == 0 {
            let tracked s = T::mk();
            use_type_invariant(&s);
        }
        proof fn test() ensures false {
            broadcast use bl;
            assert(foo::<u8>() == 0);
        }
        }
        impl Mk for u8 { fn mk() -> S { S { x: 1 } } }
    } => Err(err) => assert_vir_error_msg(err, "is not verified, but Verus assumes that its proof function")
}

test_verify_one_file_with_options! {
    #[test] test_no_cheating_unverified_impl_type_invariant_exec ["--no-cheating"] => code! {
        use vstd::prelude::*;
        verus! {
        pub struct S { x: u8 }
        impl S {
            #[verifier::type_invariant]
            spec fn inv(&self) -> bool { self.x == 0 }
            fn get(&self) -> (r: u8) ensures r == 0 { proof { use_type_invariant(self); } self.x }
        }
        pub trait Mk { fn mk() -> S; }
        pub struct O;
        fn generic<T: Mk>() -> (r: u8) ensures r == 0 { let s = T::mk(); s.get() }
        fn use_it() -> (r: u8) ensures r == 0 { generic::<O>() }
        }
        impl Mk for O { fn mk() -> S { S { x: 1 } } }
    } => Err(err) => assert_vir_error_msg(err, "Mk` that Verus does not verify")
}

test_verify_one_file_with_options! {
    #[test] test_no_cheating_unverified_impl_type_invariant_mut_param ["--no-cheating"] => code! {
        use vstd::prelude::*;
        verus! {
        pub struct S { x: u8 }
        impl S {
            #[verifier::type_invariant]
            spec fn inv(&self) -> bool { self.x == 0 }
            fn get(&self) -> (r: u8) ensures r == 0 { proof { use_type_invariant(self); } self.x }
        }
        pub trait Fill { fn fill(s: &mut S); }
        pub struct O;
        fn generic<T: Fill>(s: &mut S) -> (r: u8) ensures r == 0 { T::fill(s); s.get() }
        fn use_it(s: &mut S) -> (r: u8) ensures r == 0 { generic::<O>(s) }
        }
        impl Fill for O { fn fill(s: &mut S) { s.x = 1; } }
    } => Err(err) => assert_vir_error_msg(err, "Fill` that Verus does not verify")
}

// the result type is the trait's `Self`, which is a type with an invariant
test_verify_one_file_with_options! {
    #[test] test_no_cheating_unverified_impl_type_invariant_self ["--no-cheating"] => code! {
        use vstd::prelude::*;
        verus! {
        pub struct S { x: u8 }
        impl S {
            #[verifier::type_invariant]
            spec fn inv(&self) -> bool { self.x == 0 }
            fn get(&self) -> (r: u8) ensures r == 0 { proof { use_type_invariant(self); } self.x }
            fn new() -> Self { S { x: 0 } }
        }
        fn dup<T: Clone>(t: &T) -> T { t.clone() }
        fn use_it() {
            let s = S::new();
            let t = dup(&s);
            let r = t.get();
            assert(r == 0);
        }
        }
        impl Clone for S { fn clone(&self) -> S { S { x: 1 } } }
    } => Err(err) => assert_vir_error_msg(err, "Clone` that Verus does not verify")
}

// every exec method of a used unverified impl counts, also if its signature holds no type
// invariant (the impl is rejected, not only the use)
test_verify_one_file_with_options! {
    #[test] test_no_cheating_unverified_impl_no_type_invariant ["--no-cheating"] => code! {
        use vstd::prelude::*;
        verus! {
        pub struct P { x: u8 }
        fn dup<T: Clone>(t: &T) -> T { t.clone() }
        fn use_it() {
            let p = P { x: 0 };
            let q = dup(&p);
        }
        }
        impl Clone for P { fn clone(&self) -> P { P { x: 1 } } }
    } => Err(err) => assert_vir_error_msg(err, "Clone` that Verus does not verify")
}

// the impl meets the `requires` of what it calls, without any type invariant or `&mut`
test_verify_one_file_with_options! {
    #[test] test_no_cheating_unverified_impl_breaks_requires_of_callee ["--no-cheating"] => code! {
        use vstd::prelude::*;
        use vstd::cell::invcell::InvCell;
        verus! {
        pub trait Poke { fn poke(c: &InvCell<u8, spec_fn(u8) -> bool>); }
        pub struct O;
        fn generic<T: Poke>() -> (r: u8) ensures r == 0 {
            let c = InvCell::<u8, spec_fn(u8) -> bool>::new(0, Ghost(|v: u8| v == 0));
            T::poke(&c);
            c.get()
        }
        fn use_it() -> (r: u8) ensures r == 0 { generic::<O>() }
        }
        impl Poke for O {
            fn poke(c: &InvCell<u8, FnSpec<(u8,), bool>>) { c.set(1); }
        }
    } => Err(err) => assert_vir_error_msg(err, "Poke` that Verus does not verify")
}

// a `&mut` inside a tuple parameter
test_verify_one_file_with_options! {
    #[test] test_no_cheating_unverified_impl_nested_mut_param ["--no-cheating"] => code! {
        use vstd::prelude::*;
        verus! {
        pub struct S { x: u8 }
        impl S {
            #[verifier::type_invariant]
            spec fn inv(&self) -> bool { self.x == 0 }
            fn new() -> Self { S { x: 0 } }
            fn get(&self) -> (r: u8) ensures r == 0 { proof { use_type_invariant(self); } self.x }
        }
        pub trait Fill { fn fill(p: (&mut S, u8)); }
        pub struct O;
        fn generic<T: Fill>() -> (r: u8) ensures r == 0 {
            let mut s = S::new();
            T::fill((&mut s, 0));
            s.get()
        }
        fn use_it() -> (r: u8) ensures r == 0 { generic::<O>() }
        }
        impl Fill for O { fn fill(p: (&mut S, u8)) { p.0.x = 1; } }
    } => Err(err) => assert_vir_error_msg(err, "Fill` that Verus does not verify")
}

// a shared reference to a cell with interior mutability
test_verify_one_file_with_options! {
    #[test] test_no_cheating_unverified_impl_shared_ref_interior_mutability ["--no-cheating"] => code! {
        use vstd::prelude::*;
        use vstd::cell::invcell::InvCell;
        verus! {
        pub struct S { x: u8 }
        impl S {
            #[verifier::type_invariant]
            spec fn inv(&self) -> bool { self.x == 0 }
            fn new() -> Self { S { x: 0 } }
            fn get(&self) -> (r: u8) ensures r == 0 { proof { use_type_invariant(self); } self.x }
        }
        pub trait Poke { fn poke(c: &InvCell<S, spec_fn(S) -> bool>); }
        pub struct O;
        fn generic<T: Poke>() -> (r: u8) ensures r == 0 {
            let c = InvCell::<S, spec_fn(S) -> bool>::new(S::new(), Ghost(|s: S| true));
            T::poke(&c);
            let s = c.replace(S::new());
            s.get()
        }
        fn use_it() -> (r: u8) ensures r == 0 { generic::<O>() }
        }
        impl Poke for O {
            fn poke(c: &InvCell<S, FnSpec<(S,), bool>>) { c.replace(S { x: 1 }); }
        }
    } => Err(err) => assert_vir_error_msg(err, "Poke` that Verus does not verify")
}

// two impls of one trait that differ in the trait arguments: the unverified one is found
test_verify_one_file_with_options! {
    #[test] test_no_cheating_unverified_impl_trait_args_differ ["--no-cheating"] => code! {
        use vstd::prelude::*;
        verus! {
        pub struct S { x: u8 }
        impl S {
            #[verifier::type_invariant]
            spec fn inv(&self) -> bool { self.x == 0 }
            fn get(&self) -> (r: u8) ensures r == 0 { proof { use_type_invariant(self); } self.x }
        }
        pub trait Tr<X> {
            type A;
            fn mk() -> <Self as Tr<u8>>::A where Self: Tr<u8>;
        }
        pub struct O;
        impl Tr<u8> for O {
            type A = S;
            fn mk() -> S { S { x: 0 } }
        }
        fn generic<T: Tr<u16> + Tr<u8, A = S>>() -> (r: u8) ensures r == 0 {
            let s = <T as Tr<u16>>::mk();
            s.get()
        }
        fn use_it() -> (r: u8) ensures r == 0 { generic::<O>() }
        }
        impl Tr<u16> for O {
            type A = u8;
            fn mk() -> S { S { x: 1 } }
        }
    } => Err(err) => assert_vir_error_msg(err, "Tr` that Verus does not verify")
}

// derive output builds a value without maintaining the type invariant; with the derive handled by
// Verus itself (not `external_derive`, which --no-cheating now rejects unless trusted), this is reported
// where the value is constructed
test_verify_one_file_with_options! {
    #[test] test_no_cheating_derive_default_type_invariant ["--no-cheating"] => code! {
        use vstd::prelude::*;
        verus! {
        #[derive(Default)]
        pub struct S { x: u8 }
        impl S {
            #[verifier::type_invariant]
            spec fn inv(&self) -> bool { self.x == 1 }
            fn get(&self) -> (r: u8) ensures r == 1 { proof { use_type_invariant(self); } self.x }
        }
        fn mk<T: Default>() -> T { T::default() }
        fn test() -> (r: u8) ensures r == 1 { let s: S = mk::<S>(); s.get() }
        }
    } => Err(err) => assert_vir_error_msg(err, "constructed value may fail to meet its declared type invariant")
}

// derived code calls the impls of the field types, which are uses of the derived impl
test_verify_one_file_with_options! {
    #[test] test_no_cheating_derive_clone_unverified_field_impl ["--no-cheating"] => code! {
        use vstd::prelude::*;
        verus! {
        pub struct F { x: u8 }
        #[derive(Clone)]
        pub struct W { f: F }
        fn dup<T: Clone>(t: &T) -> T { t.clone() }
        fn use_it(w: &W) { let _ = dup(w); }
        }
        impl Clone for F { fn clone(&self) -> F { F { x: 1 } } }
    } => Err(err) => assert_vir_error_msg(err, "Clone` that Verus does not verify")
}

// accepted: derived code for a type without a type invariant, whose field impls are in core
test_verify_one_file_with_options! {
    #[test] test_no_cheating_derive_clone_plain_type_ok ["--no-cheating"] => code! {
        use vstd::prelude::*;
        verus! {
        #[verus::trusted]
        mod m {
            #[verifier::external_derive(Clone)]
            #[derive(Clone)]
            pub struct W { pub f: u8 }
        }
        pub use m::W;
        fn dup<T: Clone>(t: &T) -> T { t.clone() }
        fn use_it(w: &W) { let _ = dup(w); }
        }
    } => Ok(())
}

// the impls that derived code calls for the fields are not part of the termination graph
test_verify_one_file! {
    #[test] test_derive_mutually_recursive_types code! {
        use vstd::prelude::*;
        verus! {
        #[derive(Hash)]
        pub enum A { X(Box<B>), N }
        #[derive(Hash)]
        pub enum B { Y(Box<A>), Z }
        fn f(a: A) -> A { a }
        }
    } => Ok(())
}

test_verify_one_file_with_options! {
    #[test] test_no_cheating_derive_mutually_recursive_types ["--no-cheating"] => code! {
        use vstd::prelude::*;
        verus! {
        #[derive(Hash)]
        pub enum A { X(Box<B>), N }
        #[derive(Hash)]
        pub enum B { Y(Box<A>), Z }
        #[verus::trusted]
        mod m {
            #[verifier::external_derive(Clone)]
            #[derive(Clone)]
            pub enum C { X(Box<D>), N }
            #[verifier::external_derive(Clone)]
            #[derive(Clone)]
            pub enum D { Y(Box<C>), Z }
        }
        pub use m::{C, D};
        fn f(a: A, c: C) -> (A, C) { (a, c) }
        }
    } => Ok(())
}

// an associated const of an unverified impl is an exec value that verified code relies on
test_verify_one_file_with_options! {
    #[test] test_no_cheating_unverified_impl_assoc_const ["--no-cheating"] => code! {
        use vstd::prelude::*;
        verus! {
        pub struct S { x: u8 }
        impl S {
            #[verifier::type_invariant]
            spec fn inv(&self) -> bool { self.x == 1 }
            fn get(&self) -> (r: u8) ensures r == 1 { proof { use_type_invariant(self); } self.x }
        }
        pub trait Tr { const S0: S; }
        fn g<T: Tr>() -> (r: u8) ensures r == 1 { let s = T::S0; s.get() }
        fn test() -> (r: u8) ensures r == 1 { g::<O>() }
        pub struct O;
        }
        impl Tr for O { const S0: S = S { x: 0 }; }
    } => Err(err) => assert_vir_error_msg(err, "Tr` that Verus does not verify")
}

// An unverified `Drop` impl of this crate is rejected, whether or not verified code reaches it:
// verified code drops values without a call that Verus sees.
test_verify_one_file_with_options! {
    #[test] test_no_cheating_unverified_drop_impl ["--no-cheating"] => code! {
        use vstd::prelude::*;
        use vstd::cell::invcell::InvCell;
        verus! {
        pub struct S<'a> { c: &'a InvCell<u8, spec_fn(u8) -> bool> }
        fn test() -> (r: u8) ensures r == 0 {
            let c = InvCell::<u8, spec_fn(u8) -> bool>::new(0, Ghost(|v: u8| v == 0));
            {
                let s = S { c: &c };
            }
            c.get()
        }
        }
        impl<'a> Drop for S<'a> {
            fn drop(&mut self) { self.c.set(1); }
        }
    } => Err(err) => assert_vir_error_msg(err, "a `Drop` impl that Verus does not verify")
}

test_verify_one_file_with_options! {
    #[test] test_no_cheating_unverified_drop_impl_unused ["--no-cheating"] => code! {
        pub struct S;
        impl Drop for S {
            fn drop(&mut self) {}
        }
    } => Err(err) => assert_vir_error_msg(err, "a `Drop` impl that Verus does not verify")
}

test_verify_one_file_with_options! {
    // accepted: a trusted impl, an impl inside a trusted module, and a verified impl
    #[test] test_no_cheating_drop_impl_allowed ["--no-cheating"] => code! {
        use vstd::prelude::*;
        #[verus::trusted]
        pub struct T1;
        #[verus::trusted]
        impl Drop for T1 {
            fn drop(&mut self) {}
        }
        #[verus::trusted]
        mod m {
            pub struct T2;
            impl Drop for T2 {
                fn drop(&mut self) {}
            }
        }
        verus! {
        pub struct V { pub x: u8 }
        impl Drop for V {
            fn drop(&mut self) opens_invariants none no_unwind {}
        }
        fn test(v: V) {}
        }
    } => Ok(())
}
