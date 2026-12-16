#![feature(rustc_private)]
#[macro_use]
mod common;
use common::*;

// Code emitted by the Verus macros must not refer to items that the user's crate can shadow
// (https://github.com/verus-lang/verus/issues/3156)

test_verify_one_file_with_options! {
    #[test] global_layout_user_panic ["vstd", "--compile"] => code! {
        use vstd::prelude::*;

        macro_rules! panic {
            ($($t:tt)*) => { () };
        }

        verus! {

        #[repr(C)]
        struct S { v: u64, z: u64 }

        global layout S is size == 8, align == 8;

        } // verus!
    } => Err(err) => {
        assert_rust_error_msg(err.clone(), "evaluation panicked");
        assert!(err.errors[0].rendered.contains("does not have the expected size"));
    }
}

test_verify_one_file! {
    #[test] extern_crate_self_as_core code! {
        extern crate self as core;

        use vstd::prelude::*;

        #[macro_export]
        macro_rules! cfg {
            ($($t:tt)*) => { false };
        }

        verus! {

        proof fn bad()
            ensures false,
        {
        }

        } // verus!
    } => Err(err) => assert_vir_error_msg(err, "Verus does not currently support renaming a crate to `core`")
}

test_verify_one_file_with_options! {
    #[test] extern_crate_self_as_core_is_core_phony ["--is-core", "no-auto-import-verus_builtin"] => code! {
        #![cfg_attr(verus_keep_ghost, feature(fn_traits))]

        #[verifier::external]
        #[path="../../../../builtin/src/lib.rs"]
        mod verus_builtin;

        // `--is-core` alone doesn't make this crate core (it doesn't define core's lang items).
        // At the crate root, this would make the builtin module's `core::` paths refer to this crate.
        mod m {
            extern crate self as core;
        }
    } => Err(err) => assert_vir_error_msg(err, "Verus does not currently support renaming a crate to `core`")
}

test_verify_one_file! {
    #[test] extern_crate_self_as_vstd code! {
        extern crate self as vstd;

        verus! {
        }
    } => Err(err) => assert_vir_error_msg(err, "Verus does not currently support renaming a crate to `vstd`")
}

test_verify_one_file! {
    // `extern crate std as core;` (thiserror, phf): the `::core::` paths of the Verus macros
    // name the same items in std
    #[test] extern_crate_std_as_core code! {
        extern crate std as core;

        use vstd::prelude::*;

        verus! {

        fn f(x: Option<u8>, v: &Vec<u8>) -> (r: bool)
            ensures r == (x is Some),
        {
            for y in v.iter() {
            }
            matches!(x, Some(_))
        }

        proof fn bad()
            ensures false, // FAILS
        {
        }

        } // verus!
    } => Err(err) => assert_one_fails(err)
}

test_verify_crates! {
    // a crate compiled with `--crate-name std` is not std: renaming it to `core` is rejected
    #[test] extern_crate_fake_std_as_core [
        "std" => code! {
            pub mod prelude {
                pub mod rust_2015 {
                    pub use ::std::prelude::rust_2015::*;
                }
                pub mod rust_2018 {
                    pub use ::std::prelude::rust_2018::*;
                }
                pub mod rust_2021 {
                    pub use ::std::prelude::rust_2021::*;
                }
                pub mod rust_2024 {
                    pub use ::std::prelude::rust_2024::*;
                }
            }
            pub use ::std::*;
        },
        "b" ["std"] => code! {
            extern crate std as core;

            verus! {
            fn f() {}
            } // verus!
        },
    ] => Err(err) => assert_vir_error_msg(err, "Verus does not currently support renaming a crate to `core`")
}
