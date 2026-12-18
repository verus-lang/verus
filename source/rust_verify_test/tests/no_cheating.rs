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
        #[verifier::external]
        struct SomeStruct { t: u64 }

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
        #[verifier::external]
        enum SomeEnum { A, B }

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

// The cfg `verus_keep_ghost_body`: the verification pass sets it, the erasure pass
// (which builds the binary with `--compile`) does not. Without the check, the first test verifies
// with `--no-cheating --compile`, and the binary runs the other `f` and fails the index.
const GHOST_BODY_CFG: &str = "`verus_keep_ghost_body` not allowed with `--no-cheating`";
const GHOST_BODY_CONCAT: &str =
    "feature `macro_metavar_expr_concat` not allowed with `--no-cheating`";
const GHOST_BODY_CFG_WARNING: &str = "`verus_keep_ghost_body` in the crate's source";

test_verify_one_file_with_options! {
    #[test] test_no_cheating_ghost_body_cfg ["--no-cheating"] => verus_code! {
        use vstd::prelude::*;
        #[cfg(verus_keep_ghost_body)]
        fn f() -> (r: u8) ensures r == 1 { 1 }
        #[cfg(not(verus_keep_ghost_body))]
        fn f() -> (r: u8) ensures r == 1 { 0 }

        fn main() {
            let x = f();
            assert(x == 1);
            let v: Vec<u8> = vec![7];
            if x == 1 { } else { let _ = v[5]; }
        }
    } => Err(err) => {
        assert_eq!(err.errors.len(), 2, "{:?}", err.errors);
        for e in err.errors.iter() {
            assert!(e.message.contains(GHOST_BODY_CFG), "{}", e.message);
        }
    }
}

test_verify_one_file_with_options! {
    #[test] test_no_cheating_ghost_body_cfg_forms ["--no-cheating"] => verus_code! {
        use vstd::prelude::*;
        fn f() -> bool { cfg!(r#verus_keep_ghost_body) }
        #[cfg_attr(verus_keep_ghost_body, allow(unused))]
        fn g() {}
    } => Err(err) => {
        assert_eq!(err.errors.len(), 2, "{:?}", err.errors);
        for e in err.errors.iter() {
            assert!(e.message.contains(GHOST_BODY_CFG), "{}", e.message);
        }
    }
}

// Without `--no-cheating`: a warning
test_verify_one_file! {
    #[test] test_ghost_body_cfg_warning verus_code! {
        use vstd::prelude::*;
        #[cfg(verus_keep_ghost_body)]
        fn f() {}
    } => Ok(err) => assert_vir_warning_msg(err, GHOST_BODY_CFG_WARNING)
}

// Comments and string literals do not count, nor do the cfgs that Verus's own macros emit
// (`verus!`, here for the ghost parameter, and vstd's `open_atomic_invariant!`)
test_verify_one_file_with_options! {
    #[test] test_no_cheating_ghost_body_cfg_not_in_source ["--no-cheating"] => verus_code! {
        use vstd::prelude::*;
        use vstd::invariant::*;
        // verus_keep_ghost_body
        /* #[cfg(verus_keep_ghost_body)] */
        /// `verus_keep_ghost_body`
        fn f(Ghost(g): Ghost<int>) -> &'static str { "verus_keep_ghost_body" }
        pub fn g<A, B: InvariantPredicate<A, u8>>(i: Tracked<AtomicInvariant<A, u8, B>>) {
            open_atomic_invariant!(i.borrow() => inner => { });
        }
    } => Ok(())
}

// The one allowed form, a ghost field of the attribute syntax (`ghost_body_cfg`): a named struct
// field of type `Ghost<_>` or `Tracked<_>` that implements every auto trait, outside macros
test_verify_one_file_with_options! {
    #[test] test_no_cheating_ghost_body_cfg_ghost_field ["--no-cheating"] => code! {
        use vstd::prelude::*;
        use vstd::raw_ptr::PointsToRaw;

        #[verus_verify]
        pub struct S {
            pub x: u32,
            /// a ghost field
            #[cfg(verus_keep_ghost_body)]
            #[allow(dead_code)]
            pub(crate) g: Ghost<int>,
            #[cfg(verus_keep_ghost_body)]
            p: Tracked<PointsToRaw>,
        }

        #[verus_verify]
        fn f(s: &S) -> u32 {
            s.x
        }
    } => Ok(())
}

// A field type that does not implement every auto trait changes the struct's auto traits in the
// erasure pass: here `S` is `Send` only there, and `(&w).which()` resolves to `ViaSend`'s
// method there. Without the auto-trait condition, this verifies and the binary fails the index
// behind `assert(r == 2)`.
test_verify_one_file_with_options! {
    #[test] test_no_cheating_ghost_body_cfg_auto_trait ["--no-cheating"] => verus_code! {
        use vstd::prelude::*;
        pub struct NS {
            p: core::marker::PhantomData<*mut u8>,
        }
        pub struct S {
            pub x: u8,
            #[cfg(verus_keep_ghost_body)]
            pub g: Tracked<NS>,
        }
        pub struct W<T>(pub T);
        pub trait ViaSend {
            fn which(&self) -> u8;
        }
        impl<T: Send> ViaSend for W<T> {
            fn which(&self) -> (r: u8) ensures r == 1 { 1 }
        }
        pub trait ViaAny {
            fn which(&self) -> u8;
        }
        impl<T> ViaAny for &W<T> {
            fn which(&self) -> (r: u8) ensures r == 2 { 2 }
        }
        fn main() {
            let w = W(core::marker::PhantomData::<S>);
            let r = (&w).which();
            assert(r == 2);
            let v: Vec<u8> = Vec::new();
            if r != 2 { let _ = v[0]; }
        }
    } => Err(err) => assert_vir_error_msg(err, GHOST_BODY_CFG)
}

// Other forms near the allowed one: a field of another type, a field of a tuple struct, of an
// enum variant, of a struct inside a macro invocation, a field in a struct literal, another cfg
// predicate
test_verify_one_file_with_options! {
    #[test] test_no_cheating_ghost_body_cfg_not_ghost_field ["--no-cheating"] => code! {
        use vstd::prelude::*;
        pub struct A {
            #[cfg(verus_keep_ghost_body)]
            pub x: u8,
        }
        pub struct B(#[cfg(verus_keep_ghost_body)] pub Ghost<int>, pub u8);
        pub enum C {
            V {
                #[cfg(verus_keep_ghost_body)]
                g: Ghost<int>,
            },
        }
        macro_rules! same {
            ($($t:tt)*) => { $($t)* };
        }
        same! {
            pub struct D {
                #[cfg(verus_keep_ghost_body)]
                pub g: Ghost<int>,
            }
        }
        pub struct E {
            pub x: u8,
            #[cfg(verus_keep_ghost_body)]
            pub g: Ghost<int>,
        }
        pub fn e() -> E {
            E {
                x: 0,
                #[cfg(verus_keep_ghost_body)]
                g: Ghost::assume_new(),
            }
        }
        pub struct F {
            #[cfg(any(verus_keep_ghost_body))]
            pub g: Ghost<int>,
        }
    } => Err(err) => {
        assert_eq!(err.errors.len(), 6, "{:?}", err.errors);
        for e in err.errors.iter() {
            assert!(e.message.contains(GHOST_BODY_CFG), "{}", e.message);
        }
    }
}

// A crate's own `macro_rules!` can build the cfg's name with `${concat(..)}`, which the scan of
// the source text does not see. Without the feature check, this verifies and the binary runs
// the other `f`.
test_verify_one_file_with_options! {
    #[test] test_no_cheating_ghost_body_cfg_concat ["--no-cheating", "no-auto-import-verus_builtin"] => code! {
        #![feature(macro_metavar_expr_concat)]
        use verus_builtin::*;
        use verus_builtin_macros::*;
        use vstd::prelude::*;
        macro_rules! gated {
            () => {
                verus! {
                    #[cfg(${concat(verus_keep_ghost, _body)})]
                    fn f() -> (r: u8) ensures r == 0 { 0 }
                    #[cfg(not(${concat(verus_keep_ghost, _body)}))]
                    fn f() -> (r: u8) { 1 }
                }
            };
        }
        gated!();
        verus! {
            pub fn g() -> (r: u8) ensures r == 0 { f() }
        }
    } => Err(err) => assert_vir_error_msg(err, GHOST_BODY_CONCAT)
}

// Without `--no-cheating`, the feature alone gets no warning
test_verify_one_file_with_options! {
    #[test] test_ghost_body_cfg_concat_no_warning ["no-auto-import-verus_builtin"] => code! {
        #![feature(macro_metavar_expr_concat)]
        use verus_builtin::*;
        use verus_builtin_macros::*;
        use vstd::prelude::*;
        macro_rules! named {
            ($n:ident) => {
                verus! {
                    fn ${concat($n, _one)}() -> (r: u8) ensures r == 1 { 1 }
                }
            };
        }
        named!(f);
        verus! {
            pub fn g() -> (r: u8) ensures r == 1 { f_one() }
        }
    } => Ok(())
}

// With `--no-vstd`, the cfg `verus_no_vstd` is set in both passes, so `g` is verified with the
// `f` that the binary runs. Without it in the verification pass, this verifies and the binary
// runs the other `f`.
test_verify_one_file_with_options! {
    #[test] test_no_cheating_no_vstd_cfg_same_in_both_passes ["--no-cheating", "--no-vstd"] => code! {
        verus! {
            #[cfg(not(verus_no_vstd))]
            fn f() -> (r: u8) ensures r == 0 { 0 }
            #[cfg(verus_no_vstd)]
            fn f() -> (r: u8) { 1 }
            pub fn g() -> (r: u8) ensures r == 0 { f() } // FAILS
        }
    } => Err(err) => assert_one_fails(err)
}
