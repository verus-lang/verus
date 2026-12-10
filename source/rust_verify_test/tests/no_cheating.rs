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
    #[test] test_no_cheating_is_core_external_body ["--is-core", "--no-cheating", "no-auto-import-verus_builtin"] => code! {
        #![cfg_attr(verus_keep_ghost, feature(fn_traits))]

        #[verus::trusted]
        #[verifier::external]
        #[path="../../../../builtin/src/lib.rs"]
        mod verus_builtin;

        #[verifier::external_body] fn no_good() // FAILS
        {}
    } => Err(e) => assert_one_fails(e)
}

test_verify_one_file_with_options! {
    #[test] test_no_cheating_is_core_builtin_marked_trusted ["--is-core", "--no-cheating", "no-auto-import-verus_builtin"] => code! {
        #![cfg_attr(verus_keep_ghost, feature(fn_traits))]

        // verus_builtin marks itself trusted under `verus_verify_core`
        #[verifier::external]
        #[path="../../../../builtin/src/lib.rs"]
        mod verus_builtin;

        fn ok() {}
    } => Ok(())
}

test_verify_one_file_with_options! {
    #[test] test_no_cheating_is_core_vstd_not_trusted_by_name ["--is-core", "--no-cheating", "no-auto-import-verus_builtin"] => code! {
        #![cfg_attr(verus_keep_ghost, feature(fn_traits))]

        #[verifier::external]
        #[path="../../../../builtin/src/lib.rs"]
        mod verus_builtin;

        mod vstd {
            #[verifier::external_body] fn no_good() // FAILS
            {}
        }
    } => Err(e) => assert_one_fails(e)
}

test_verify_one_file_with_options! {
    #[test] test_no_cheating_is_core_vstd_marked_trusted ["--is-core", "--no-cheating", "no-auto-import-verus_builtin"] => code! {
        #![cfg_attr(verus_keep_ghost, feature(fn_traits))]

        #[verifier::external]
        #[path="../../../../builtin/src/lib.rs"]
        mod verus_builtin;

        mod vstd {
            #[cfg_attr(verus_verify_core, verus::trusted)]
            #[verifier::external_body] fn ok()
            {}
        }
    } => Ok(())
}

test_verify_one_file_with_options! {
    #[test] test_no_cheating_verus_diagnostic_item_untrusted ["--is-core", "--no-cheating", "no-auto-import-verus_builtin"] => code! {
        #![cfg_attr(verus_keep_ghost, feature(fn_traits))]

        #[verifier::external]
        #[path="../../../../builtin/src/lib.rs"]
        mod verus_builtin;

        mod vstd {
            pub mod pervasive {
                #[rustc_diagnostic_item = "verus::vstd::pervasive::strictly_cloned"]
                pub fn strictly_cloned<T>(x: T) -> T { x } // FAILS
            }
        }
    } => Err(e) => assert_vir_error_msg(e, "must be marked `#[verus::trusted]` with `--no-cheating`")
}

test_verify_one_file_with_options! {
    #[test] test_no_cheating_verus_diagnostic_item_trusted ["--is-core", "--no-cheating", "no-auto-import-verus_builtin"] => code! {
        #![cfg_attr(verus_keep_ghost, feature(fn_traits))]

        #[verifier::external]
        #[path="../../../../builtin/src/lib.rs"]
        mod verus_builtin;

        mod vstd {
            pub mod pervasive {
                #[verus::trusted]
                #[rustc_diagnostic_item = "verus::vstd::pervasive::strictly_cloned"]
                pub fn strictly_cloned<T>(x: T) -> T { x }
            }
        }
    } => Ok(())
}

test_verify_one_file_with_options! {
    #[test] test_no_cheating_verus_diagnostic_item_bodiless_trait_method ["--is-core", "--no-cheating", "no-auto-import-verus_builtin"] => code! {
        #![cfg_attr(verus_keep_ghost, feature(fn_traits))]

        #[verifier::external]
        #[path="../../../../builtin/src/lib.rs"]
        mod verus_builtin;

        mod vstd {
            pub mod view {
                // inherits `trusted(spec)` from the trait, which is enough without a default body
                #[verus::trusted]
                pub trait Tr {
                    #[rustc_diagnostic_item = "verus::vstd::view::Tr::m"]
                    fn m(&self);
                }
            }
        }
    } => Ok(())
}

test_verify_one_file_with_options! {
    #[test] test_no_cheating_verus_diagnostic_item_trait_method_default_body ["--is-core", "--no-cheating", "no-auto-import-verus_builtin"] => code! {
        #![cfg_attr(verus_keep_ghost, feature(fn_traits))]

        #[verifier::external]
        #[path="../../../../builtin/src/lib.rs"]
        mod verus_builtin;

        mod vstd {
            pub mod view {
                #[verus::trusted]
                pub trait Tr {
                    #[rustc_diagnostic_item = "verus::vstd::view::Tr::m"]
                    fn m(&self) {} // FAILS
                }
            }
        }
    } => Err(e) => assert_vir_error_msg(e, "must be marked `#[verus::trusted]` with `--no-cheating`")
}

// Under `--is-core`, a method of a trusted trait inherits only `trusted(spec)`.

test_verify_one_file_with_options! {
    #[test] test_no_cheating_is_core_trusted_trait_default_body_assume ["--is-core", "--no-cheating", "no-auto-import-verus_builtin"] => code! {
        #![cfg_attr(verus_keep_ghost, feature(fn_traits))]

        #[verifier::external]
        #[path="../../../../builtin/src/lib.rs"]
        mod verus_builtin;

        use verus_builtin::*;
        use verus_builtin_macros::*;

        verus! {
        #[verus::trusted]
        pub trait Tr {
            proof fn p(&self) ensures false { assume(false); }
        }
        }
    } => Err(e) => assert_vir_error_msg(e, "`assume`/`admit` not allowed with `--no-cheating`")
}

test_verify_one_file_with_options! {
    #[test] test_no_cheating_is_core_trusted_trait_method_marked_trusted ["--is-core", "--no-cheating", "no-auto-import-verus_builtin"] => code! {
        #![cfg_attr(verus_keep_ghost, feature(fn_traits))]

        #[verifier::external]
        #[path="../../../../builtin/src/lib.rs"]
        mod verus_builtin;

        use verus_builtin::*;
        use verus_builtin_macros::*;

        verus! {
        #[verus::trusted]
        pub trait Tr {
            #[verus::trusted]
            proof fn p(&self) ensures false { assume(false); }
        }
        }
    } => Ok(())
}

test_verify_one_file_with_options! {
    #[test] test_no_cheating_trusted_trait_default_body_assume_without_is_core ["--no-cheating"] => verus_code! {
        #[verus::trusted]
        pub trait Tr {
            proof fn p(&self) ensures false { assume(false); }
        }
    } => Ok(())
}

test_verify_one_file_with_options! {
    #[test] test_no_cheating_is_core_trusted_trait_signature_closure ["--is-core", "--no-cheating", "no-auto-import-verus_builtin"] => code! {
        #![cfg_attr(verus_keep_ghost, feature(fn_traits))]

        #[verifier::external]
        #[path="../../../../builtin/src/lib.rs"]
        mod verus_builtin;

        use verus_builtin::*;
        use verus_builtin_macros::*;

        verus! {
        pub struct S { pub x: u8 }

        #[verus::trusted]
        pub trait Tr {
            fn m(&self, s: S) {}
        }
        }
    } => Err(e) => assert_vir_error_msg(e, "trusted code may not reference an untrusted item in the same crate (`S`)")
}

test_verify_one_file_with_options! {
    #[test] test_no_cheating_is_core_trusted_trait_default_body_not_in_closure ["--is-core", "--no-cheating", "no-auto-import-verus_builtin"] => code! {
        #![cfg_attr(verus_keep_ghost, feature(fn_traits))]

        #[verifier::external]
        #[path="../../../../builtin/src/lib.rs"]
        mod verus_builtin;

        use verus_builtin::*;
        use verus_builtin_macros::*;

        verus! {
        pub fn helper() {}

        #[verus::trusted]
        pub trait Tr {
            fn m(&self) { helper(); }
        }
        }
    } => Ok(())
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
