#![feature(rustc_private)]
#[macro_use]
mod common;
use common::*;

const COMMON: &str = verus_code_str! {
    use vstd::prelude::*;
    use std::rc::Rc;

    axiom fn get_rc() -> (tracked r: Rc<u64>);
    proof fn use_rc(tracked r: &Rc<u64>) {}
    proof fn consume(tracked r: Rc<u64>) {}
    axiom fn get_t<T>() -> (tracked t: T);
    proof fn use_t<T>(tracked t: &T) {}
    async fn g() {}
};

fn assert_auto_trait_error(err: TestErr, message: &str, rendered: &[&str]) {
    assert_vir_error_msg(err.clone(), message);
    // The trait list ends the message, so compare all of it
    assert_eq!(err.errors[0].message, message);
    for text in rendered {
        assert!(err.errors[0].rendered.contains(text), "missing in the error: {}", text);
    }
}

fn assert_auto_trait_errors(err: TestErr, errors: &[(&str, &str)]) {
    assert_eq!(err.errors.len(), errors.len());
    for (error, (message, text)) in err.errors.iter().zip(errors) {
        assert!(error.code.is_none());
        assert_eq!(error.message, *message);
        assert!(error.rendered.contains(text), "missing in the error: {}", text);
    }
}

fn assert_auto_trait_warning(err: TestErr, message: &str, note: &str) {
    assert_vir_warning_msg(err.clone(), message);
    let rendered = &err.warnings[0].rendered;
    assert!(rendered.contains(note), "missing in the warning: {}", note);
    assert!(rendered.contains(
        "if the auto traits differ, using the compiled crate could be unsound, including when it is \
         built with Cargo; please report this at https://github.com/verus-lang/verus/issues/"
    ));
    assert!(rendered.contains("so the missing check can be investigated"));
}

test_verify_one_file! {
    #[test] async_exec_tracked_used_only_in_proof_after_await COMMON.to_string() + verus_code_str! {
        pub async fn f() -> u64 {
            let r: Tracked<Rc<u64>> = Tracked(get_rc());
            g().await;
            proof { use_rc(r.borrow()); }
            0
        }
    } => Err(err) => assert_auto_trait_error(
        err,
        "the auto-trait conditions of the future returned by `f` differ before and after ghost code is erased: `Send`, `Sync`",
        &[
            "`r` (type `Tracked<Rc<u64>>`) is held across an `.await` only by ghost code",
            "for example `let _ = r;`",
        ],
    )
}

test_verify_one_file! {
    #[test] async_tracked_local_across_await COMMON.to_string() + verus_code_str! {
        pub async fn f() -> u64 {
            let tracked r = get_rc();
            g().await;
            proof { use_rc(&r); }
            0
        }
    } => Err(err) => assert_auto_trait_error(
        err,
        "the auto-trait conditions of the future returned by `f` differ before and after ghost code is erased: `Send`, `Sync`",
        &[
            "`r` (type `Rc<u64>`) is held across an `.await` only by ghost code",
            "`let r: Tracked<Rc<u64>> = Tracked(r);`",
        ],
    )
}

test_verify_one_file! {
    #[test] async_tracked_local_wrapped_before_await COMMON.to_string() + verus_code_str! {
        pub async fn f() -> u64 {
            let tracked r = get_rc();
            let r: Tracked<Rc<u64>> = Tracked(r);
            g().await;
            proof { use_rc(r.borrow()); }
            let _ = r;
            0
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] async_exec_tracked_used_only_in_spec_after_await COMMON.to_string() + verus_code_str! {
        // GHOST MIR currently holds a spec copy of `r` across the await, although spec code needs
        // no permission
        pub async fn f() -> u64 {
            let r: Tracked<Rc<u64>> = Tracked(get_rc());
            g().await;
            assert(r@ == r@);
            0
        }
    } => Err(err) => assert_auto_trait_error(
        err,
        "the auto-trait conditions of the future returned by `f` differ before and after ghost code is erased: `Send`, `Sync`",
        &[
            "`r` (type `Tracked<Rc<u64>>`) is held across an `.await` only by ghost code",
            "use `r` in exec code after the await, for example `let _ = r;`",
        ],
    )
}

test_verify_one_file! {
    #[test] async_exec_tracked_used_only_in_ghost_argument_after_await COMMON.to_string() + verus_code_str! {
        pub async fn f() -> u64 {
            let r: Tracked<Rc<u64>> = Tracked(get_rc());
            g().await;
            let _g: Ghost<bool> = Ghost(r@ == r@);
            0
        }
    } => Err(err) => assert_auto_trait_error(
        err,
        "the auto-trait conditions of the future returned by `f` differ before and after ghost code is erased: `Send`, `Sync`",
        &[
            "`r` (type `Tracked<Rc<u64>>`) is held across an `.await` only by ghost code",
            "use `r` in exec code after the await, for example `let _ = r;`",
        ],
    )
}

test_verify_one_file! {
    #[test] move_closure_captures_tracked_only_in_proof COMMON.to_string() + verus_code_str! {
        pub fn f() -> impl Fn() {
            let t: Tracked<Rc<u64>> = Tracked(get_rc());
            move || { proof { use_rc(t.borrow()); } }
        }
    } => Err(err) => assert_auto_trait_error(
        err,
        "the auto-trait conditions of the return type of `f` differ before and after ghost code is erased: `Send`, `Sync`",
        &[
            "`t` (type `Tracked<Rc<u64>>`) is captured only by ghost code",
            "for example `let _ = &t;`",
        ],
    )
}

test_verify_one_file! {
    #[test] ref_closure_captures_tracked_only_in_proof COMMON.to_string() + verus_code_str! {
        pub fn f<'a>(t: &'a Tracked<Rc<u64>>) -> impl Fn() + 'a {
            || { proof { use_rc(t.borrow()); } }
        }
    } => Err(err) => assert_auto_trait_error(
        err,
        "the auto-trait conditions of the return type of `f` differ before and after ghost code is erased: `Send`, `Sync`",
        &["`*t` (type `&Tracked<Rc<u64>>`) is captured only by ghost code"],
    )
}

test_verify_one_file! {
    #[test] ref_closure_captures_tracked_in_exec COMMON.to_string() + verus_code_str! {
        pub fn f<'a>(t: &'a Tracked<Rc<u64>>) -> impl Fn() + 'a {
            || { let _ = &*t; proof { use_rc(t.borrow()); } }
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] async_awaits_private_async_holding_tracked COMMON.to_string() + verus_code_str! {
        async fn h() -> u64 {
            let tracked r = get_rc();
            g().await;
            proof { use_rc(&r); }
            0
        }

        pub async fn f() -> u64 {
            h().await
        }
    } => Err(err) => assert_auto_trait_error(
        err,
        "the auto-trait conditions of the future returned by `f` differ before and after ghost code is erased: `Send`, `Sync`",
        &[
            "`r` (type `Rc<u64>`) is held across an `.await` only by ghost code, so it is dropped from the compiled future (in `h`)",
            "`let r: Tracked<Rc<u64>> = Tracked(r);`",
        ],
    )
}

test_verify_one_file! {
    #[test] returns_private_closure_capturing_tracked COMMON.to_string() + verus_code_str! {
        fn h() -> impl Fn() {
            let t: Tracked<Rc<u64>> = Tracked(get_rc());
            move || { proof { use_rc(t.borrow()); } }
        }

        pub fn f() -> impl Fn() {
            h()
        }
    } => Err(err) => assert_auto_trait_error(
        err,
        "the auto-trait conditions of the return type of `f` differ before and after ghost code is erased: `Send`, `Sync`",
        &[
            "`t` (type `Tracked<Rc<u64>>`) is captured only by ghost code, so the compiled closure does not capture it (in `h`)",
            "for example `let _ = &t;`",
        ],
    )
}

test_verify_one_file! {
    #[test] closure_captures_tracked_param_only_in_proof COMMON.to_string() + verus_code_str! {
        pub fn f(Tracked(x): Tracked<Rc<u64>>) -> impl Fn() {
            move || { proof { use_rc(&x); } }
        }
    } => Err(err) => assert_auto_trait_error(
        err,
        "the auto-trait conditions of the return type of `f` differ before and after ghost code is erased: `Send`, `Sync`",
        &[
            "`x` (type `Rc<u64>`) is captured only by ghost code",
            "`let x: Tracked<Rc<u64>> = Tracked(x);`",
        ],
    )
}

test_verify_one_file! {
    #[test] closure_captures_wrapped_tracked_param COMMON.to_string() + verus_code_str! {
        pub fn f(Tracked(x): Tracked<Rc<u64>>) -> impl Fn() {
            let x: Tracked<Rc<u64>> = Tracked(x);
            move || { let _ = &x; proof { use_rc(x.borrow()); } }
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] closure_uses_values_only_in_assert COMMON.to_string() + verus_code_str! {
        uninterp spec fn rc_spec() -> Rc<u64>;

        pub fn f() -> impl Fn() {
            let ghost r = rc_spec();
            move || { assert(r == r); }
        }

        pub fn h() -> impl Fn() {
            let t: Tracked<Rc<u64>> = Tracked(get_rc());
            move || { assert(t@ == t@); }
        }

        pub fn k() -> impl Fn() {
            let t: Tracked<Rc<u64>> = Tracked(get_rc());
            move || { proof { assert(t@ == t@); } }
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] closure_captures_tracked_only_in_let_ghost COMMON.to_string() + verus_code_str! {
        pub fn f() -> impl Fn() {
            let t: Tracked<Rc<u64>> = Tracked(get_rc());
            move || { let ghost u = t@; }
        }
    } => Err(err) => assert_auto_trait_error(
        err,
        "the auto-trait conditions of the return type of `f` differ before and after ghost code is erased: `Send`, `Sync`",
        &[
            "`t` (type `Tracked<Rc<u64>>`) is captured only by ghost code",
            "for example `let _ = &t;`",
        ],
    )
}

test_verify_one_file! {
    #[test] closure_captures_tracked_only_in_ghost_argument COMMON.to_string() + verus_code_str! {
        pub fn f() -> impl Fn() {
            let t: Tracked<Rc<u64>> = Tracked(get_rc());
            move || { let _g: Ghost<bool> = Ghost(t@ == t@); }
        }
    } => Err(err) => assert_auto_trait_error(
        err,
        "the auto-trait conditions of the return type of `f` differ before and after ghost code is erased: `Send`, `Sync`",
        &[
            "`t` (type `Tracked<Rc<u64>>`) is captured only by ghost code",
            "for example `let _ = &t;`",
        ],
    )
}

test_verify_one_file! {
    #[test] closure_captures_wrapped_ghost COMMON.to_string() + verus_code_str! {
        uninterp spec fn rc_spec() -> Rc<u64>;

        pub fn f() -> impl Fn() {
            let ghost r = rc_spec();
            let r: Ghost<Rc<u64>> = Ghost(r);
            move || { let _ = &r; assert(r@ == r@); }
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] async_method_tracked_local_across_await COMMON.to_string() + verus_code_str! {
        pub struct S {}

        impl S {
            pub async fn m(&self) -> u64 {
                let tracked r = get_rc();
                g().await;
                proof { use_rc(&r); }
                0
            }
        }
    } => Err(err) => assert_auto_trait_error(
        err,
        "the auto-trait conditions of the future returned by `S::m` differ before and after ghost code is erased: `Send`, `Sync`",
        &[],
    )
}

test_verify_one_file! {
    #[test] async_method_after_ghost_only_impl COMMON.to_string() + verus_code_str! {
        pub struct S {}

        // This impl shifts the numbering of the later impls in the GHOST pass only
        #[cfg(verus_keep_ghost_body)]
        impl S {
            fn ghost_only() {}
        }

        pub struct T {}

        impl T {
            pub async fn m(&self) -> u64 {
                let r: Tracked<Rc<u64>> = Tracked(get_rc());
                g().await;
                proof { use_rc(r.borrow()); }
                0
            }
        }
    } => Err(err) => assert_auto_trait_error(
        err,
        "the auto-trait conditions of the future returned by `T::m` differ before and after ghost code is erased: `Send`, `Sync`",
        &[],
    )
}

test_verify_one_file! {
    #[test] async_fn_from_one_macro_in_two_modules COMMON.to_string() + code_str! {
        macro_rules! mk {
            ($t:ty) => {
                verus! {
                    pub async fn f() -> u64 {
                        let tracked t = get_t::<$t>();
                        g().await;
                        proof { use_t(&t); }
                        0
                    }
                }
            };
        }

        pub mod a { use super::*; mk!(Rc<u64>); }
        pub mod b { use super::*; mk!(u64); }
    } => Err(err) => {
        assert_eq!(err.warnings.len(), 0);
        assert_auto_trait_error(
            err,
            "the auto-trait conditions of the future returned by `a::f` differ before and after ghost code is erased: `Send`, `Sync`",
            &[],
        )
    }
}

test_verify_one_file! {
    #[test] async_method_from_one_macro_on_two_types COMMON.to_string() + code_str! {
        macro_rules! mk {
            ($s:ident, $t:ty) => {
                verus! {
                    pub struct $s {}

                    impl $s {
                        pub async fn m() -> u64 {
                            let tracked t = get_t::<$t>();
                            g().await;
                            proof { use_t(&t); }
                            0
                        }
                    }
                }
            };
        }

        mk!(A, Rc<u64>);
        mk!(B, u64);
    } => Err(err) => {
        assert_eq!(err.warnings.len(), 0);
        assert_auto_trait_error(
            err,
            "the auto-trait conditions of the future returned by `A::m` differ before and after ghost code is erased: `Send`, `Sync`",
            &[],
        )
    }
}

test_verify_one_file! {
    #[test] async_method_from_one_macro_on_two_const_arguments COMMON.to_string() + verus_code_str! {
        pub struct C<const N: u8> {}
    } + code_str! {
        macro_rules! mk {
            ($n:literal, $t:ty) => {
                verus! {
                    impl C<$n> {
                        pub async fn m() -> u64 {
                            let tracked t = get_t::<$t>();
                            g().await;
                            proof { use_t(&t); }
                            0
                        }
                    }
                }
            };
        }

        mk!(1, Rc<u64>);
        mk!(2, u64);
    } => Err(err) => {
        assert_eq!(err.warnings.len(), 0);
        assert_auto_trait_error(
            err,
            "the auto-trait conditions of the future returned by `C::<1>::m` differ before and after ghost code is erased: `Send`, `Sync`",
            &[],
        )
    }
}

test_verify_one_file! {
    #[test] async_method_from_one_macro_only_when_compiled_warns COMMON.to_string() + code_str! {
        macro_rules! mk {
            ($s:ident, $t:ty) => {
                verus! {
                    pub struct $s {}

                    impl $s {
                        pub async fn m(t: $t) -> u64 {
                            g().await;
                            let _ = t;
                            0
                        }
                    }
                }
            };
        }

        mk!(A, u64);
        #[cfg(not(verus_keep_ghost_body))]
        mk!(B, Rc<u64>);
    } => Ok(err) => assert_auto_trait_warning(
        err,
        "Verus cannot check that the auto traits of the future returned by `B::m` match before and after ghost code is erased",
        "Verus cannot find the verified future returned by `B::m`",
    )
}

test_verify_one_file! {
    #[test] associated_type_from_one_macro_in_two_modules COMMON.to_string() + code_str! {
        macro_rules! mk {
            () => {
                verus! {
                    pub trait Tr {
                        type Assoc;
                    }
                }
            };
        }

        pub mod a { use super::*; mk!(); }
        pub mod b { use super::*; mk!(); }
    } + verus_code_str! {
        pub async fn f<T: a::Tr>() -> u64 {
            let tracked x = get_t::<T::Assoc>();
            g().await;
            proof { use_t(&x); }
            0
        }
    } => Err(err) => {
        assert_eq!(err.warnings.len(), 0);
        assert_auto_trait_error(
            err,
            "the auto-trait conditions of the future returned by `f` differ before and after ghost code is erased: `Send`, `Sync`, `UnwindSafe`, `RefUnwindSafe`",
            &[],
        )
    }
}

test_verify_one_file! {
    #[test] associated_type_from_one_macro_in_two_traits COMMON.to_string() + code_str! {
        macro_rules! mk {
            ($tr:ident) => {
                verus! {
                    pub trait $tr {
                        type Assoc;
                    }
                }
            };
        }

        mk!(Tr1);
        mk!(Tr2);
    } + verus_code_str! {
        pub async fn f<T: Tr1>() -> u64 {
            let tracked x = get_t::<T::Assoc>();
            g().await;
            proof { use_t(&x); }
            0
        }

        pub async fn h<T: Tr2>(x: T::Assoc) -> u64 {
            g().await;
            let _ = x;
            0
        }
    } => Err(err) => {
        assert_eq!(err.warnings.len(), 0);
        assert_auto_trait_error(
            err,
            "the auto-trait conditions of the future returned by `f` differ before and after ghost code is erased: `Send`, `Sync`, `UnwindSafe`, `RefUnwindSafe`",
            &[],
        )
    }
}

// Verus rejects `impl Trait` in trait declarations inside `verus!`, but accepts impls of traits
// declared outside it
const OPAQUE_TRAITS: &str = code_str! {
    pub trait Tr {
        fn f(&self) -> impl Fn();
    }

    #[allow(async_fn_in_trait)]
    pub trait Tr2 {
        async fn h(&self) -> u64;
    }
};

test_verify_one_file! {
    #[test] trait_impl_closure_captures_tracked_only_in_proof COMMON.to_string() + OPAQUE_TRAITS + verus_code_str! {
        pub struct S;

        impl Tr for S {
            fn f(&self) -> impl Fn() {
                let t: Tracked<Rc<u64>> = Tracked(get_rc());
                move || { proof { use_rc(t.borrow()); } }
            }
        }
    } => Err(err) => {
        assert_eq!(err.warnings.len(), 0);
        assert_auto_trait_error(
            err,
            "the auto-trait conditions of the return type of `<S as Tr>::f` differ before and after ghost code is erased: `Send`, `Sync`",
            &["`t` (type `Tracked<Rc<u64>>`) is captured only by ghost code"],
        )
    }
}

test_verify_one_file! {
    #[test] trait_impl_async_tracked_local_across_await COMMON.to_string() + OPAQUE_TRAITS + verus_code_str! {
        pub struct S;

        impl Tr2 for S {
            async fn h(&self) -> u64 {
                let tracked r = get_rc();
                g().await;
                proof { use_rc(&r); }
                0
            }
        }
    } => Err(err) => {
        assert_eq!(err.warnings.len(), 0);
        assert_auto_trait_error(
            err,
            "the auto-trait conditions of the future returned by `<S as Tr2>::h` differ before and after ghost code is erased: `Send`, `Sync`",
            &[
                "`r` (type `Rc<u64>`) is held across an `.await` only by ghost code",
                "`let r: Tracked<Rc<u64>> = Tracked(r);`",
            ],
        )
    }
}

test_verify_one_file! {
    #[test] trait_impl_without_ghost_code COMMON.to_string() + OPAQUE_TRAITS + verus_code_str! {
        pub struct S;

        impl Tr for S {
            fn f(&self) -> impl Fn() {
                move || {}
            }
        }

        impl Tr2 for S {
            async fn h(&self) -> u64 {
                g().await;
                0
            }
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] trait_impl_tracked_used_in_exec COMMON.to_string() + OPAQUE_TRAITS + verus_code_str! {
        pub struct S;

        impl Tr for S {
            fn f(&self) -> impl Fn() {
                let t: Tracked<Rc<u64>> = Tracked(get_rc());
                move || { let _ = &t; proof { use_rc(t.borrow()); } }
            }
        }

        impl Tr2 for S {
            async fn h(&self) -> u64 {
                let r: Tracked<Rc<u64>> = Tracked(get_rc());
                g().await;
                proof { use_rc(r.borrow()); }
                let _ = r;
                0
            }
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] generic_trait_impl_closure_captures_tracked_generic COMMON.to_string() + OPAQUE_TRAITS + verus_code_str! {
        pub struct W<T>(pub T);

        impl<T: Send> Tr for W<T> {
            fn f(&self) -> impl Fn() {
                let t: Tracked<T> = Tracked(get_t::<T>());
                move || { proof { use_t(t.borrow()); } }
            }
        }
    } => Err(err) => {
        assert_eq!(err.warnings.len(), 0);
        assert_auto_trait_error(
            err,
            "the auto-trait conditions of the return type of `<W<T> as Tr>::f` differ before and after ghost code is erased: `Sync`, `Unpin`, `UnwindSafe`, `RefUnwindSafe`",
            &["`t` (type `Tracked<T>`) is captured only by ghost code"],
        )
    }
}

test_verify_one_file! {
    #[test] trait_impl_from_one_macro_on_two_types COMMON.to_string() + OPAQUE_TRAITS + code_str! {
        macro_rules! mk {
            ($s:ident, $t:ty) => {
                verus! {
                    pub struct $s {}

                    impl Tr for $s {
                        fn f(&self) -> impl Fn() {
                            let t: Tracked<$t> = Tracked(get_t::<$t>());
                            move || { proof { use_t(t.borrow()); } }
                        }
                    }
                }
            };
        }

        mk!(A, Rc<u64>);
        mk!(B, u64);
    } => Err(err) => {
        assert_eq!(err.warnings.len(), 0);
        assert_auto_trait_error(
            err,
            "the auto-trait conditions of the return type of `<A as Tr>::f` differ before and after ghost code is erased: `Send`, `Sync`",
            &[],
        )
    }
}

test_verify_one_file! {
    #[test] trait_impl_from_one_macro_on_two_trait_arguments COMMON.to_string() + code_str! {
        pub trait Tr<X> {
            fn f(&self) -> impl Fn();
        }
    } + verus_code_str! {
        pub struct S {}
    } + code_str! {
        macro_rules! mk {
            ($x:ty, $t:ty) => {
                verus! {
                    impl Tr<$x> for S {
                        fn f(&self) -> impl Fn() {
                            let t: Tracked<$t> = Tracked(get_t::<$t>());
                            move || { proof { use_t(t.borrow()); } }
                        }
                    }
                }
            };
        }

        mk!(u8, Rc<u64>);
        mk!(u16, u64);
    } => Err(err) => {
        assert_eq!(err.warnings.len(), 0);
        assert_auto_trait_error(
            err,
            "the auto-trait conditions of the return type of `<S as Tr<u8>>::f` differ before and after ghost code is erased: `Send`, `Sync`",
            &[],
        )
    }
}

test_verify_one_file! {
    #[test] trait_impl_async_after_ghost_only_impl COMMON.to_string() + OPAQUE_TRAITS + verus_code_str! {
        pub struct S {}

        // This impl shifts the numbering of the later impls in the GHOST pass only
        #[cfg(verus_keep_ghost_body)]
        impl S {
            fn ghost_only() {}
        }

        pub struct T {}

        impl Tr2 for T {
            async fn h(&self) -> u64 {
                let r: Tracked<Rc<u64>> = Tracked(get_rc());
                g().await;
                proof { use_rc(r.borrow()); }
                0
            }
        }
    } => Err(err) => {
        assert_eq!(err.warnings.len(), 0);
        assert_auto_trait_error(
            err,
            "the auto-trait conditions of the future returned by `<T as Tr2>::h` differ before and after ghost code is erased: `Send`, `Sync`",
            &[],
        )
    }
}

test_verify_one_file! {
    #[test] returns_private_trait_impl_closure_capturing_tracked COMMON.to_string() + OPAQUE_TRAITS + verus_code_str! {
        struct P {}

        impl Tr for P {
            fn f(&self) -> impl Fn() {
                let t: Tracked<Rc<u64>> = Tracked(get_rc());
                move || { proof { use_rc(t.borrow()); } }
            }
        }

        pub fn f() -> impl Fn() {
            P {}.f()
        }
    } => Err(err) => {
        assert_eq!(err.warnings.len(), 0);
        assert_auto_trait_error(
            err,
            "the auto-trait conditions of the return type of `f` differ before and after ghost code is erased: `Send`, `Sync`",
            &[
                "`t` (type `Tracked<Rc<u64>>`) is captured only by ghost code, so the compiled closure does not capture it (in `<P as Tr>::f`)",
            ],
        )
    }
}

// `proof!` adds ghost code outside `verus!`, also to the default bodies of trait methods
test_verify_one_file! {
    #[test] trait_default_closure_captures_tracked_only_in_proof COMMON.to_string() + code_str! {
        pub trait Tr {
            fn f(&self) -> impl Fn() {
                let t: Tracked<Rc<u64>> = Tracked::assume_new();
                move || { proof! { use_rc(t.borrow()); } }
            }
        }
    } => Err(err) => {
        assert_eq!(err.warnings.len(), 0);
        assert_auto_trait_error(
            err,
            "the auto-trait conditions of the return type of `Tr::f` differ before and after ghost code is erased: `Send`, `Sync`",
            &["`t` (type `Tracked<Rc<u64>>`) is captured only by ghost code"],
        )
    }
}

test_verify_one_file! {
    #[test] trait_default_without_ghost_code COMMON.to_string() + code_str! {
        pub trait Tr {
            fn f(&self) -> impl Fn() {
                move || {}
            }
        }
    } + verus_code_str! {
        pub struct S;

        impl Tr for S {}
    } => Ok(())
}

// Verus rejects `impl Trait` in type aliases inside `verus!`, so these tests add ghost code with
// `proof!` outside it. Crate attributes must come before the prelude, so the tests add the prelude
// themselves.
fn type_alias_prelude() -> String {
    FEATURE_PRELUDE.to_string()
        + code_str! {
            #![feature(type_alias_impl_trait)]
            #![feature(impl_trait_in_assoc_type)]
        }
        + USE_PRELUDE
        + COMMON
}

const MK: &str = code_str! {
    pub trait Mk {
        type Out: Fn();
        fn mk(&self) -> Self::Out;
    }

    pub trait MkFuture {
        type Fut: std::future::Future<Output = u64>;
        fn mk(&self) -> Self::Fut;
    }
};

test_verify_one_file_with_options! {
    #[test] type_alias_closure_captures_tracked_only_in_proof ["no-auto-import-verus_builtin"] => type_alias_prelude() + code_str! {
        pub type F = impl Fn();

        #[define_opaque(F)]
        pub fn f() -> F {
            let t: Tracked<Rc<u64>> = Tracked::assume_new();
            move || { proof! { use_rc(t.borrow()); } }
        }
    } => Err(err) => {
        assert_eq!(err.warnings.len(), 0);
        assert_auto_trait_error(
            err,
            "the auto-trait conditions of the type alias `F` differ before and after ghost code is erased: `Send`, `Sync`",
            &[
                "`t` (type `Tracked<Rc<u64>>`) is captured only by ghost code, so the compiled closure does not capture it (in `f`)",
                "for example `let _ = &t;`",
            ],
        )
    }
}

test_verify_one_file_with_options! {
    #[test] trait_impl_associated_type_closure_captures_tracked_only_in_proof ["no-auto-import-verus_builtin"] => type_alias_prelude() + MK + verus_code_str! {
        pub struct S;
    } + code_str! {
        impl Mk for S {
            type Out = impl Fn();

            fn mk(&self) -> Self::Out {
                let t: Tracked<Rc<u64>> = Tracked::assume_new();
                move || { proof! { use_rc(t.borrow()); } }
            }
        }
    } => Err(err) => {
        assert_eq!(err.warnings.len(), 0);
        assert_auto_trait_error(
            err,
            "the auto-trait conditions of the associated type `<S as Mk>::Out` differ before and after ghost code is erased: `Send`, `Sync`",
            &[
                "`t` (type `Tracked<Rc<u64>>`) is captured only by ghost code, so the compiled closure does not capture it (in `<S as Mk>::mk`)",
            ],
        )
    }
}

test_verify_one_file_with_options! {
    #[test] type_alias_async_tracked_local_across_await ["no-auto-import-verus_builtin"] => type_alias_prelude() + code_str! {
        pub type Fut = impl std::future::Future<Output = u64>;

        #[define_opaque(Fut)]
        pub fn f() -> Fut {
            async move {
                let t: Tracked<Rc<u64>> = Tracked::assume_new();
                g().await;
                proof! { use_rc(t.borrow()); }
                0
            }
        }
    } => Err(err) => {
        assert_eq!(err.warnings.len(), 0);
        assert_auto_trait_error(
            err,
            "the auto-trait conditions of the type alias `Fut` differ before and after ghost code is erased: `Send`, `Sync`",
            &[],
        )
    }
}

test_verify_one_file_with_options! {
    #[test] trait_impl_associated_type_async_tracked_local_across_await ["no-auto-import-verus_builtin"] => type_alias_prelude() + MK + verus_code_str! {
        pub struct S;
    } + code_str! {
        impl MkFuture for S {
            type Fut = impl std::future::Future<Output = u64>;

            fn mk(&self) -> Self::Fut {
                async move {
                    let t: Tracked<Rc<u64>> = Tracked::assume_new();
                    g().await;
                    proof! { use_rc(t.borrow()); }
                    0
                }
            }
        }
    } => Err(err) => {
        assert_eq!(err.warnings.len(), 0);
        assert_auto_trait_error(
            err,
            "the auto-trait conditions of the associated type `<S as MkFuture>::Fut` differ before and after ghost code is erased: `Send`, `Sync`",
            &[],
        )
    }
}

test_verify_one_file_with_options! {
    #[test] type_alias_without_ghost_code ["no-auto-import-verus_builtin"] => type_alias_prelude() + MK + verus_code_str! {
        pub struct S;
    } + code_str! {
        pub type F = impl Fn();

        #[define_opaque(F)]
        pub fn f() -> F {
            move || {}
        }

        impl Mk for S {
            type Out = impl Fn();

            fn mk(&self) -> Self::Out {
                move || {}
            }
        }

        impl MkFuture for S {
            type Fut = impl std::future::Future<Output = u64>;

            fn mk(&self) -> Self::Fut {
                async move {
                    g().await;
                    0
                }
            }
        }
    } => Ok(())
}

test_verify_one_file_with_options! {
    #[test] type_alias_tracked_used_in_exec ["no-auto-import-verus_builtin"] => type_alias_prelude() + MK + verus_code_str! {
        pub struct S;
    } + code_str! {
        pub type F = impl Fn();

        #[define_opaque(F)]
        pub fn f() -> F {
            let t: Tracked<Rc<u64>> = Tracked::assume_new();
            move || { let _ = &t; proof! { use_rc(t.borrow()); } }
        }

        impl Mk for S {
            type Out = impl Fn();

            fn mk(&self) -> Self::Out {
                let t: Tracked<Rc<u64>> = Tracked::assume_new();
                move || { let _ = &t; proof! { use_rc(t.borrow()); } }
            }
        }

        impl MkFuture for S {
            type Fut = impl std::future::Future<Output = u64>;

            fn mk(&self) -> Self::Fut {
                async move {
                    let t: Tracked<Rc<u64>> = Tracked::assume_new();
                    g().await;
                    proof! { use_rc(t.borrow()); }
                    let _ = t;
                    0
                }
            }
        }
    } => Ok(())
}

test_verify_one_file_with_options! {
    #[test] type_alias_returned_by_two_functions ["no-auto-import-verus_builtin"] => type_alias_prelude() + code_str! {
        pub type F = impl Fn();

        #[define_opaque(F)]
        pub fn f() -> F {
            let t: Tracked<Rc<u64>> = Tracked::assume_new();
            move || { proof! { use_rc(t.borrow()); } }
        }

        pub fn h() -> Option<F> {
            Some(f())
        }
    } => Err(err) => {
        assert_eq!(err.warnings.len(), 0);
        assert_auto_trait_error(
            err,
            "the auto-trait conditions of the type alias `F` differ before and after ghost code is erased: `Send`, `Sync`",
            &[],
        )
    }
}

test_verify_one_file_with_options! {
    #[test] generic_type_alias_closure_captures_tracked_rc_beside_generic_exec_capture ["no-auto-import-verus_builtin"] => type_alias_prelude() + code_str! {
        // Neither closure is `Send` for every `T`, but only the compiled one is `Send` for
        // `T = u64`
        pub type F<T> = impl Fn();

        #[define_opaque(F)]
        pub fn f<T>(x: T) -> F<T> {
            let r: Tracked<Rc<u64>> = Tracked::assume_new();
            move || { let _ = &x; proof! { use_rc(r.borrow()); } }
        }
    } => Err(err) => {
        assert_eq!(err.warnings.len(), 0);
        assert_auto_trait_error(
            err,
            "the auto-trait conditions of the type alias `F` differ before and after ghost code is erased: `Send`, `Sync`",
            &["`r` (type `Tracked<Rc<u64>>`) is captured only by ghost code"],
        )
    }
}

test_verify_one_file_with_options! {
    #[test] type_alias_from_one_macro_in_two_modules ["no-auto-import-verus_builtin"] => type_alias_prelude() + code_str! {
        macro_rules! mk {
            ($t:ty) => {
                pub type F = impl Fn();

                #[define_opaque(F)]
                pub fn f() -> F {
                    let t: Tracked<$t> = Tracked::assume_new();
                    move || { proof! { use_t(t.borrow()); } }
                }
            };
        }

        pub mod a { use super::*; mk!(Rc<u64>); }
        pub mod b { use super::*; mk!(u64); }
    } => Err(err) => {
        assert_eq!(err.warnings.len(), 0);
        assert_auto_trait_error(
            err,
            "the auto-trait conditions of the type alias `a::F` differ before and after ghost code is erased: `Send`, `Sync`",
            &[],
        )
    }
}

test_verify_one_file_with_options! {
    #[test] trait_impl_associated_type_from_one_macro_on_two_types ["no-auto-import-verus_builtin"] => type_alias_prelude() + MK + code_str! {
        macro_rules! mk {
            ($s:ident, $t:ty) => {
                pub struct $s;

                impl Mk for $s {
                    type Out = impl Fn();

                    fn mk(&self) -> Self::Out {
                        let t: Tracked<$t> = Tracked::assume_new();
                        move || { proof! { use_t(t.borrow()); } }
                    }
                }
            };
        }

        mk!(A, Rc<u64>);
        mk!(B, u64);
    } => Err(err) => {
        assert_eq!(err.warnings.len(), 0);
        assert_auto_trait_error(
            err,
            "the auto-trait conditions of the associated type `<A as Mk>::Out` differ before and after ghost code is erased: `Send`, `Sync`",
            &[],
        )
    }
}

test_verify_one_file_with_options! {
    #[test] reexported_type_alias_closure_captures_tracked_only_in_proof ["no-auto-import-verus_builtin"] => type_alias_prelude() + code_str! {
        mod m {
            use super::*;

            pub type F = impl Fn();

            #[define_opaque(F)]
            pub fn f() -> F {
                let t: Tracked<Rc<u64>> = Tracked::assume_new();
                move || { proof! { use_rc(t.borrow()); } }
            }
        }

        pub use m::{F, f};
    } => Err(err) => {
        assert_eq!(err.warnings.len(), 0);
        assert_auto_trait_error(
            err,
            "the auto-trait conditions of the type alias `m::F` differ before and after ghost code is erased: `Send`, `Sync`",
            &[],
        )
    }
}

test_verify_one_file_with_options! {
    #[test] type_alias_in_private_module_returned_by_public_function ["no-auto-import-verus_builtin"] => type_alias_prelude() + code_str! {
        mod m {
            use super::*;

            pub type F = impl Fn();

            #[define_opaque(F)]
            pub fn f() -> F {
                let t: Tracked<Rc<u64>> = Tracked::assume_new();
                move || { proof! { use_rc(t.borrow()); } }
            }
        }

        pub fn h() -> m::F {
            m::f()
        }
    } => Err(err) => {
        assert_eq!(err.warnings.len(), 0);
        assert_auto_trait_error(
            err,
            "the auto-trait conditions of the type alias `m::F` differ before and after ghost code is erased: `Send`, `Sync`",
            &[],
        )
    }
}

test_verify_one_file_with_options! {
    #[test] type_alias_in_private_field_of_public_struct ["no-auto-import-verus_builtin"] => type_alias_prelude() + code_str! {
        type Q = impl Fn();

        pub struct W {
            q: Q,
        }

        #[define_opaque(Q)]
        fn mk_q() -> Q {
            let t: Tracked<Rc<u64>> = Tracked::assume_new();
            move || { proof! { use_rc(t.borrow()); } }
        }

        pub fn w() -> W {
            W { q: mk_q() }
        }
    } => Err(err) => {
        assert_eq!(err.warnings.len(), 0);
        assert_auto_trait_error(
            err,
            "the auto-trait conditions of the type alias `Q` differ before and after ghost code is erased: `Send`, `Sync`",
            &[
                "`t` (type `Tracked<Rc<u64>>`) is captured only by ghost code, so the compiled closure does not capture it (in `mk_q`)",
            ],
        )
    }
}

test_verify_one_file_with_options! {
    #[test] type_alias_in_private_bound_of_public_function ["no-auto-import-verus_builtin"] => type_alias_prelude() + code_str! {
        type R = impl Fn();

        #[define_opaque(R)]
        fn mk_r() -> R {
            let t: Tracked<Rc<u64>> = Tracked::assume_new();
            move || { proof! { use_rc(t.borrow()); } }
        }

        #[allow(private_bounds)]
        pub fn with<C: FnOnce(R)>(c: C) {
            c(mk_r())
        }
    } => Err(err) => {
        assert_eq!(err.warnings.len(), 0);
        assert_auto_trait_error(
            err,
            "the auto-trait conditions of the type alias `R` differ before and after ghost code is erased: `Send`, `Sync`",
            &[
                "`t` (type `Tracked<Rc<u64>>`) is captured only by ghost code, so the compiled closure does not capture it (in `mk_r`)",
            ],
        )
    }
}

test_verify_one_file_with_options! {
    #[test] trait_impl_associated_type_in_private_field_of_public_struct ["no-auto-import-verus_builtin"] => type_alias_prelude() + MK + code_str! {
        struct P;

        impl Mk for P {
            type Out = impl Fn();

            fn mk(&self) -> Self::Out {
                let t: Tracked<Rc<u64>> = Tracked::assume_new();
                move || { proof! { use_rc(t.borrow()); } }
            }
        }

        pub struct W {
            o: <P as Mk>::Out,
        }

        pub fn w() -> W {
            W { o: P.mk() }
        }
    } => Err(err) => {
        assert_eq!(err.warnings.len(), 0);
        assert_auto_trait_error(
            err,
            "the auto-trait conditions of the associated type `<P as Mk>::Out` differ before and after ghost code is erased: `Send`, `Sync`",
            &[
                "`t` (type `Tracked<Rc<u64>>`) is captured only by ghost code, so the compiled closure does not capture it (in `<P as Mk>::mk`)",
            ],
        )
    }
}

test_verify_one_file_with_options! {
    #[test] unreachable_type_alias_closure_captures_tracked_only_in_proof ["no-auto-import-verus_builtin"] => type_alias_prelude() + MK + code_str! {
        type F = impl Fn();

        #[define_opaque(F)]
        fn f() -> F {
            let t: Tracked<Rc<u64>> = Tracked::assume_new();
            move || { proof! { use_rc(t.borrow()); } }
        }

        mod m {
            use super::*;

            pub type G = impl Fn();

            #[define_opaque(G)]
            pub fn g() -> G {
                let t: Tracked<Rc<u64>> = Tracked::assume_new();
                move || { proof! { use_rc(t.borrow()); } }
            }
        }

        struct P;

        impl Mk for P {
            type Out = impl Fn();

            fn mk(&self) -> Self::Out {
                let t: Tracked<Rc<u64>> = Tracked::assume_new();
                move || { proof! { use_rc(t.borrow()); } }
            }
        }
    } => Err(err) => {
        assert_eq!(err.warnings.len(), 0);
        assert_auto_trait_errors(
            err,
            &[
                (
                    "the auto-trait conditions of the type alias `F` differ before and after ghost code is erased: `Send`, `Sync`",
                    "(in `f`)",
                ),
                (
                    "the auto-trait conditions of the type alias `m::G` differ before and after ghost code is erased: `Send`, `Sync`",
                    "(in `m::g`)",
                ),
                (
                    "the auto-trait conditions of the associated type `<P as Mk>::Out` differ before and after ghost code is erased: `Send`, `Sync`",
                    "(in `<P as Mk>::mk`)",
                ),
            ],
        )
    }
}

test_verify_one_file_with_options! {
    #[test] unreachable_type_alias_tracked_used_in_exec ["no-auto-import-verus_builtin"] => type_alias_prelude() + MK + code_str! {
        type F = impl Fn();

        #[define_opaque(F)]
        fn f() -> F {
            let t: Tracked<Rc<u64>> = Tracked::assume_new();
            move || { let _ = &t; proof! { use_rc(t.borrow()); } }
        }

        mod m {
            use super::*;

            pub type G = impl Fn();

            #[define_opaque(G)]
            pub fn g() -> G {
                let t: Tracked<Rc<u64>> = Tracked::assume_new();
                move || { let _ = &t; proof! { use_rc(t.borrow()); } }
            }
        }

        struct P;

        impl Mk for P {
            type Out = impl Fn();

            fn mk(&self) -> Self::Out {
                let t: Tracked<Rc<u64>> = Tracked::assume_new();
                move || { let _ = &t; proof! { use_rc(t.borrow()); } }
            }
        }
    } => Ok(())
}

test_verify_one_file_with_options! {
    #[test] returns_private_type_alias_closure_capturing_tracked ["no-auto-import-verus_builtin"] => type_alias_prelude() + code_str! {
        type P = impl Fn();

        #[define_opaque(P)]
        fn mk_p() -> P {
            let t: Tracked<Rc<u64>> = Tracked::assume_new();
            move || { proof! { use_rc(t.borrow()); } }
        }

        pub fn f() -> impl Fn() {
            let p = mk_p();
            move || { let _ = &p; }
        }
    } => Err(err) => {
        assert_eq!(err.warnings.len(), 0);
        assert_auto_trait_errors(
            err,
            &[
                (
                    "the auto-trait conditions of the type alias `P` differ before and after ghost code is erased: `Send`, `Sync`",
                    "`t` (type `Tracked<Rc<u64>>`) is captured only by ghost code, so the compiled closure does not capture it (in `mk_p`)",
                ),
                (
                    "the auto-trait conditions of the return type of `f` differ before and after ghost code is erased: `Send`, `Sync`",
                    "`t` (type `Tracked<Rc<u64>>`) is captured only by ghost code, so the compiled closure does not capture it (in `mk_p`)",
                ),
            ],
        )
    }
}

test_verify_one_file_with_options! {
    #[test] returns_private_trait_impl_associated_type_closure_capturing_tracked ["no-auto-import-verus_builtin"] => type_alias_prelude() + MK + code_str! {
        struct P;

        impl Mk for P {
            type Out = impl Fn();

            fn mk(&self) -> Self::Out {
                let t: Tracked<Rc<u64>> = Tracked::assume_new();
                move || { proof! { use_rc(t.borrow()); } }
            }
        }

        pub fn f() -> impl Fn() {
            let o = P.mk();
            move || { let _ = &o; }
        }
    } => Err(err) => {
        assert_eq!(err.warnings.len(), 0);
        assert_auto_trait_errors(
            err,
            &[
                (
                    "the auto-trait conditions of the associated type `<P as Mk>::Out` differ before and after ghost code is erased: `Send`, `Sync`",
                    "`t` (type `Tracked<Rc<u64>>`) is captured only by ghost code, so the compiled closure does not capture it (in `<P as Mk>::mk`)",
                ),
                (
                    "the auto-trait conditions of the return type of `f` differ before and after ghost code is erased: `Send`, `Sync`",
                    "`t` (type `Tracked<Rc<u64>>`) is captured only by ghost code, so the compiled closure does not capture it (in `<P as Mk>::mk`)",
                ),
            ],
        )
    }
}

test_verify_one_file! {
    #[test] closure_captures_rc_only_when_compiled COMMON.to_string() + verus_code_str! {
        // The verified closure is `Send` and `Sync`, but the compiled one is not
        pub fn f() -> impl Fn() {
            #[cfg(verus_keep_ghost_body)]
            let x = ();
            #[cfg(not(verus_keep_ghost_body))]
            let x = Rc::new(0u64);
            move || { let _ = &x; }
        }
    } => Err(err) => assert_auto_trait_error(
        err,
        "the auto-trait conditions of the return type of `f` differ before and after ghost code is erased: `Send`, `Sync`",
        &[],
    )
}

test_verify_one_file! {
    #[test] closure_inside_return_type COMMON.to_string() + verus_code_str! {
        pub fn f() -> Option<impl Fn()> {
            let t: Tracked<Rc<u64>> = Tracked(get_rc());
            Some(move || { proof { use_rc(t.borrow()); } })
        }
    } => Err(err) => assert_auto_trait_error(
        err,
        "the auto-trait conditions of the return type of `f` differ before and after ghost code is erased: `Send`, `Sync`",
        &[],
    )
}

test_verify_one_file! {
    #[test] async_exec_tracked_used_after_await_in_exec COMMON.to_string() + verus_code_str! {
        pub async fn f() -> u64 {
            let r: Tracked<Rc<u64>> = Tracked(get_rc());
            g().await;
            proof { use_rc(r.borrow()); }
            let _ = r;
            0
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] move_closure_captures_tracked_in_exec COMMON.to_string() + verus_code_str! {
        pub fn f() -> impl Fn() {
            let t: Tracked<Rc<u64>> = Tracked(get_rc());
            move || { let _ = &t; proof { use_rc(t.borrow()); } }
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] async_tracked_param_used_after_await COMMON.to_string() + verus_code_str! {
        pub async fn f(tracked r: Rc<u64>) -> u64 {
            g().await;
            proof { use_rc(&r); }
            0
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] async_tracked_and_ghost_pattern_params_agree COMMON.to_string() + verus_code_str! {
        pub async fn f(Tracked(x): Tracked<Rc<u64>>, Ghost(y): Ghost<Rc<u64>>) -> u64 {
            g().await;
            proof { use_rc(&x); }
            assert(y == y);
            0
        }

        pub async fn h<T>(Ghost(x): Ghost<T>, Tracked(y): Tracked<T>) -> u64 {
            g().await;
            proof { use_t(&y); }
            0
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] async_tracked_pattern_param_beside_tracked_local_across_await COMMON.to_string() + verus_code_str! {
        pub async fn f(Tracked(x): Tracked<u64>) -> u64 {
            let tracked r = get_rc();
            g().await;
            proof { use_rc(&r); }
            0
        }
    } => Err(err) => assert_auto_trait_error(
        err,
        "the auto-trait conditions of the future returned by `f` differ before and after ghost code is erased: `Send`, `Sync`",
        &[
            "`r` (type `Rc<u64>`) is held across an `.await` only by ghost code",
            "`let r: Tracked<Rc<u64>> = Tracked(r);`",
        ],
    )
}

test_verify_one_file! {
    #[test] async_tracked_not_held_across_await COMMON.to_string() + verus_code_str! {
        uninterp spec fn rc_spec() -> Rc<u64>;

        pub async fn moved_before() -> u64 {
            let tracked r = get_rc();
            proof { consume(r); }
            g().await;
            0
        }

        pub async fn declared_after() -> u64 {
            g().await;
            let tracked r = get_rc();
            proof { use_rc(&r); }
            0
        }

        pub async fn ghost_across() -> u64 {
            let ghost r = rc_spec();
            g().await;
            assert(r == r);
            0
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] awaits_external_body_async COMMON.to_string() + verus_code_str! {
        // `h` is not verified, but its future is part of `f`'s future, so the tracked value is
        // still visible
        #[verifier::external_body]
        async fn h() -> u64 {
            let tracked r = get_rc();
            g().await;
            proof { use_rc(&r); }
            0
        }

        pub async fn f() -> u64 {
            h().await
        }
    } => Err(err) => assert_auto_trait_error(
        err,
        "the auto-trait conditions of the future returned by `f` differ before and after ghost code is erased: `Send`, `Sync`",
        &[],
    )
}

test_verify_one_file! {
    #[test] private_async_tracked_across_await COMMON.to_string() + verus_code_str! {
        async fn f() -> u64 {
            let tracked r = get_rc();
            g().await;
            proof { use_rc(&r); }
            0
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] tracked_with_all_auto_traits_agrees COMMON.to_string() + verus_code_str! {
        pub struct P {}
        axiom fn get_p() -> (tracked p: P);
        proof fn use_p(tracked p: &P) {}

        pub async fn f() -> u64 {
            let r: Tracked<P> = Tracked(get_p());
            g().await;
            proof { use_p(r.borrow()); }
            0
        }

        pub fn mk() -> impl Fn() {
            let t: Tracked<P> = Tracked(get_p());
            move || { proof { use_p(t.borrow()); } }
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] generic_tracked_with_send_only COMMON.to_string() + verus_code_str! {
        pub async fn f<T: Send>() -> u64 {
            let t: Tracked<T> = Tracked(get_t::<T>());
            g().await;
            proof { use_t(t.borrow()); }
            0
        }
    } => Err(err) => assert_auto_trait_error(
        err,
        // No future of an async fn is `Unpin`, so the passes agree on `Unpin`
        "the auto-trait conditions of the future returned by `f` differ before and after ghost code is erased: `Sync`, `UnwindSafe`, `RefUnwindSafe`",
        &["`t` (type `Tracked<T>`) is held across an `.await` only by ghost code"],
    )
}

// vstd declares `Send`, `Sync`, and `Unpin`, but not the unwind-safety traits
const UNWIND_SAFE: &str = verus_code_str! {
    use core::panic::{RefUnwindSafe, UnwindSafe};

    #[verifier::external_trait_specification]
    pub trait ExUnwindSafe: core::marker::PointeeSized {
        type ExternalTraitSpecificationFor: core::panic::UnwindSafe;
    }

    #[verifier::external_trait_specification]
    pub trait ExRefUnwindSafe: core::marker::PointeeSized {
        type ExternalTraitSpecificationFor: core::panic::RefUnwindSafe;
    }
};

test_verify_one_file! {
    #[test] generic_tracked_with_all_auto_traits_agrees COMMON.to_string() + UNWIND_SAFE + verus_code_str! {
        pub async fn f<T: Send + Sync + Unpin + UnwindSafe + RefUnwindSafe>() -> u64 {
            let t: Tracked<T> = Tracked(get_t::<T>());
            g().await;
            proof { use_t(t.borrow()); }
            0
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] generic_tracked_parameter_agrees COMMON.to_string() + verus_code_str! {
        // The future captures the parameter in both passes, whether or not it is used after the
        // await
        pub async fn f<T: Send>(t: Tracked<T>) -> u64 {
            g().await;
            proof { use_t(t.borrow()); }
            0
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] async_tracked_rc_beside_generic_exec_param COMMON.to_string() + verus_code_str! {
        // Neither future is `Send` for every `T`, but only the compiled one is `Send` for
        // `T = u64`
        pub async fn f<T>(t: T) -> u64 {
            let r: Tracked<Rc<u64>> = Tracked(get_rc());
            g().await;
            proof { use_rc(r.borrow()); }
            let _ = t;
            0
        }
    } => Err(err) => assert_auto_trait_error(
        err,
        "the auto-trait conditions of the future returned by `f` differ before and after ghost code is erased: `Send`, `Sync`",
        &["`r` (type `Tracked<Rc<u64>>`) is held across an `.await` only by ghost code"],
    )
}

test_verify_one_file! {
    #[test] closure_captures_tracked_rc_beside_generic_exec_capture COMMON.to_string() + verus_code_str! {
        pub fn f<T>(t: T) -> impl Fn() {
            let r: Tracked<Rc<u64>> = Tracked(get_rc());
            move || { let _ = &t; proof { use_rc(r.borrow()); } }
        }
    } => Err(err) => assert_auto_trait_error(
        err,
        "the auto-trait conditions of the return type of `f` differ before and after ghost code is erased: `Send`, `Sync`",
        &["`r` (type `Tracked<Rc<u64>>`) is captured only by ghost code"],
    )
}

test_verify_one_file! {
    #[test] async_tracked_generic_beside_other_generic_exec_param COMMON.to_string() + verus_code_str! {
        // The compiled future of `f::<u64, Rc<u64>>` is `Send`
        pub async fn f<T, U>(t: T) -> u64 {
            let u: Tracked<U> = Tracked(get_t::<U>());
            g().await;
            proof { use_t(u.borrow()); }
            let _ = t;
            0
        }
    } => Err(err) => assert_auto_trait_error(
        err,
        "the auto-trait conditions of the future returned by `f` differ before and after ghost code is erased: `Send`, `Sync`, `UnwindSafe`, `RefUnwindSafe`",
        &["`u` (type `Tracked<U>`) is held across an `.await` only by ghost code"],
    )
}

test_verify_one_file! {
    #[test] closure_captures_tracked_generic_beside_exec_mutex COMMON.to_string() + verus_code_str! {
        #[verifier::external_body]
        #[verifier::reject_recursive_types(T)]
        pub struct M<T>(std::cell::UnsafeCell<T>);

        // `M<T>` is `Sync` when `T: Send`, but the tracked `T` also requires `T: Sync`
        pub fn f<T>(m: M<T>) -> impl Fn() {
            let t: Tracked<T> = Tracked(get_t::<T>());
            move || { let _ = &m; proof { use_t(t.borrow()); } }
        }
    } + code_str! {
        unsafe impl<T: Send> Send for M<T> {}
        unsafe impl<T: Send> Sync for M<T> {}
    } => Err(err) => assert_auto_trait_error(
        err,
        "the auto-trait conditions of the return type of `f` differ before and after ghost code is erased: `Sync`",
        &["`t` (type `Tracked<T>`) is captured only by ghost code"],
    )
}

test_verify_one_file! {
    #[test] closure_captures_tracked_generic_beside_exec_arc COMMON.to_string() + verus_code_str! {
        // `Arc<T>` is `UnwindSafe` when `T: RefUnwindSafe`, but the tracked `T` also requires
        // `T: UnwindSafe`
        pub fn f<T: Unpin>(a: std::sync::Arc<T>) -> impl Fn() {
            let t: Tracked<T> = Tracked(get_t::<T>());
            move || { let _ = &a; proof { use_t(t.borrow()); } }
        }
    } => Err(err) => assert_auto_trait_error(
        err,
        "the auto-trait conditions of the return type of `f` differ before and after ghost code is erased: `UnwindSafe`",
        &["`t` (type `Tracked<T>`) is captured only by ghost code"],
    )
}

test_verify_one_file! {
    #[test] closure_captures_tracked_generic_beside_exec_arc_agrees COMMON.to_string() + UNWIND_SAFE + verus_code_str! {
        // `Arc<T>` is `Send` and `Sync` only when `T: Send + Sync`, which covers what the tracked
        // `T` requires
        pub fn f<T: Unpin + UnwindSafe>(a: std::sync::Arc<T>) -> impl Fn() {
            let t: Tracked<T> = Tracked(get_t::<T>());
            move || { let _ = &a; proof { use_t(t.borrow()); } }
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] async_tracked_generic_beside_exec_vec_agrees COMMON.to_string() + verus_code_str! {
        pub async fn f<T>(v: Vec<T>) -> u64 {
            let t: Tracked<T> = Tracked(get_t::<T>());
            g().await;
            proof { use_t(t.borrow()); }
            let _ = v;
            0
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] closure_captures_tracked_ref_beside_exec_value COMMON.to_string() + verus_code_str! {
        // `&T` is `Sync` and `RefUnwindSafe` exactly when `T` is
        pub fn f<'a, T>(t: T, r: &'a Tracked<T>) -> impl Fn() + 'a where T: 'a {
            move || { let _ = &t; proof { use_t(r.borrow()); } }
        }
    } => Err(err) => assert_auto_trait_error(
        err,
        "the auto-trait conditions of the return type of `f` differ before and after ghost code is erased: `Send`, `UnwindSafe`",
        &["`r` (type `&Tracked<T>`) is captured only by ghost code"],
    )
}

test_verify_one_file! {
    #[test] returns_private_closure_at_two_types COMMON.to_string() + verus_code_str! {
        fn h<T>() -> impl Fn() {
            let t: Tracked<T> = Tracked(get_t::<T>());
            move || { proof { use_t(t.borrow()); } }
        }

        pub fn f<T>() -> impl Fn() {
            let a = h::<T>();
            let b = h::<Rc<u64>>();
            move || { let _ = &a; let _ = &b; }
        }
    } => Err(err) => assert_auto_trait_error(
        err,
        "the auto-trait conditions of the return type of `f` differ before and after ghost code is erased: `Send`, `Sync`, `Unpin`, `UnwindSafe`, `RefUnwindSafe`",
        &[
            "`t` (type `Tracked<T>`) is captured only by ghost code, so the compiled closure does not capture it (in `h`)",
            "`t` (type `Tracked<Rc<u64>>`) is captured only by ghost code, so the compiled closure does not capture it (in `h`)",
        ],
    )
}

test_verify_one_file! {
    #[test] async_awaits_generic_async_holding_reference COMMON.to_string() + verus_code_str! {
        async fn h<T>(t: T) -> u64 {
            g().await;
            let _ = t;
            0
        }

        pub async fn f<'a, T>(x: &'a T) -> u64 {
            h(x).await
        }
    } => Ok(())
}

// Verus rejects `Send`, `Sync`, and `Unpin` bounds on opaque types, so the tests of explicit
// bounds use the unwind-safety traits
test_verify_one_file! {
    #[test] explicit_unwind_safe_closure_captures_generic_in_exec COMMON.to_string() + UNWIND_SAFE + verus_code_str! {
        pub fn f<T: UnwindSafe>(t: T) -> impl Fn() + UnwindSafe {
            move || { let _ = &t; }
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] explicit_unwind_safe_and_ref_unwind_safe_closure_captures_generic_in_exec COMMON.to_string() + UNWIND_SAFE + verus_code_str! {
        pub fn f<T: UnwindSafe + RefUnwindSafe>(t: T) -> impl Fn() + UnwindSafe + RefUnwindSafe {
            move || { let _ = &t; }
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] explicit_unwind_safe_closure_captures_tracked_generic_with_all_auto_traits_agrees COMMON.to_string() + UNWIND_SAFE + verus_code_str! {
        pub fn f<T: Send + Sync + Unpin + UnwindSafe + RefUnwindSafe>() -> impl Fn() + UnwindSafe {
            let t: Tracked<T> = Tracked(get_t::<T>());
            move || { proof { use_t(t.borrow()); } }
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] explicit_unwind_safe_closure_captures_tracked_generic_without_unwind_safe COMMON.to_string() + UNWIND_SAFE + verus_code_str! {
        pub fn f<T>() -> impl Fn() + UnwindSafe {
            let t: Tracked<T> = Tracked(get_t::<T>());
            move || { proof { use_t(t.borrow()); } }
        }
    } => Err(err) => assert_rust_error_msg(
        err,
        "the type `T` may not be safely transferred across an unwind boundary",
    )
}

test_verify_one_file! {
    #[test] explicit_unwind_safe_closure_captures_tracked_generic_with_unwind_safe_only COMMON.to_string() + UNWIND_SAFE + verus_code_str! {
        pub fn f<T: UnwindSafe>() -> impl Fn() + UnwindSafe {
            let t: Tracked<T> = Tracked(get_t::<T>());
            move || { proof { use_t(t.borrow()); } }
        }
    } => Err(err) => assert_auto_trait_error(
        err,
        "the auto-trait conditions of the return type of `f` differ before and after ghost code is erased: `Send`, `Sync`, `Unpin`, `RefUnwindSafe`",
        &["`t` (type `Tracked<T>`) is captured only by ghost code"],
    )
}

test_verify_one_file! {
    #[test] explicit_unwind_safe_future_returns_generic_async COMMON.to_string() + UNWIND_SAFE + verus_code_str! {
        async fn h<T>(t: T) {
            let _ = t;
        }

        pub fn f<T: UnwindSafe>(t: T) -> impl std::future::Future<Output = ()> + UnwindSafe {
            h(t)
        }
    } => Ok(())
}

const STATIC_SEND: &str = verus_code_str! {
    #[verifier::external_body]
    pub struct Foo<'a>(std::marker::PhantomData<&'a ()>);

    #[verifier::external_body]
    #[verifier::reject_recursive_types(T)]
    pub struct W<T>(std::marker::PhantomData<fn() -> T>);

    #[verifier::external_body]
    fn mk_foo<'a>(x: &'a u8) -> Foo<'a> {
        Foo(std::marker::PhantomData)
    }
};

// `Foo<'a>` is `Send` only when `'a` is `'static`, and `W<T>` only when `T: 'static`
const STATIC_SEND_IMPLS: &str = code_str! {
    unsafe impl Send for Foo<'static> {}
    unsafe impl<T: 'static> Send for W<T> {}
};

test_verify_one_file! {
    #[test] closure_captures_tracked_value_with_static_send_impl COMMON.to_string() + STATIC_SEND + verus_code_str! {
        pub fn f<'a>(x: &'a u8) -> impl Fn() + 'a {
            let t: Tracked<Foo<'a>> = Tracked(get_t::<Foo<'a>>());
            move || { proof { use_t(t.borrow()); } }
        }
    } + STATIC_SEND_IMPLS => Ok(err) => assert_auto_trait_warning(
        err,
        "Verus cannot check that the auto traits of the return type of `f` match before and after ghost code is erased",
        "Verus cannot compare the conditions of the `Send` impl for `Foo<'_>`",
    )
}

test_verify_one_file! {
    #[test] closure_captures_exec_value_with_static_send_impl COMMON.to_string() + STATIC_SEND + verus_code_str! {
        pub fn f<'a>(x: &'a u8) -> impl Fn() + 'a {
            let t = mk_foo(x);
            move || { let _ = &t; }
        }
    } + STATIC_SEND_IMPLS => Ok(err) => assert_auto_trait_warning(
        err,
        "Verus cannot check that the auto traits of the return type of `f` match before and after ghost code is erased",
        "Verus cannot compare the conditions of the `Send` impl for `Foo<'_>`",
    )
}

test_verify_one_file! {
    #[test] closure_captures_tracked_generic_with_static_send_impl COMMON.to_string() + STATIC_SEND + verus_code_str! {
        pub fn f<T>() -> impl Fn() {
            let t: Tracked<W<T>> = Tracked(get_t::<W<T>>());
            move || { proof { use_t(t.borrow()); } }
        }
    } + STATIC_SEND_IMPLS => Ok(err) => assert_auto_trait_warning(
        err,
        "Verus cannot check that the auto traits of the return type of `f` match before and after ghost code is erased",
        "Verus cannot compare the conditions of the `Send` impl for `W<T>`",
    )
}

test_verify_one_file! {
    #[test] async_tracked_static_value_across_await COMMON.to_string() + STATIC_SEND + verus_code_str! {
        // rustc treats the lifetimes of the values held across an `.await` as generic, so the
        // verified future is not `Send` even for `Foo<'static>`
        pub async fn f() -> u64 {
            let t: Tracked<Foo<'static>> = Tracked(get_t::<Foo<'static>>());
            g().await;
            proof { use_t(t.borrow()); }
            0
        }
    } + STATIC_SEND_IMPLS => Err(err) => assert_auto_trait_error(
        err,
        "the auto-trait conditions of the future returned by `f` differ before and after ghost code is erased: `Send`",
        &["`t` (type `Tracked<Foo<'_>>`) is held across an `.await` only by ghost code"],
    )
}

test_verify_one_file! {
    #[test] async_exec_static_value_beside_tracked_ref_across_await COMMON.to_string() + STATIC_SEND + verus_code_str! {
        // The tracked reference shifts the numbering of the lifetimes held across the await in
        // the verified future only
        pub async fn f<'a>(x: &'a u8) -> u64 {
            let r: Tracked<&'a u8> = Tracked(get_t::<&'a u8>());
            let foo = mk_foo(&0);
            g().await;
            proof { use_t(r.borrow()); }
            let _ = foo;
            0
        }
    } + STATIC_SEND_IMPLS => Ok(())
}

const SEND_CYCLE: &str = verus_code_str! {
    pub struct CycFoo<T>(pub T);
    pub trait CycTr {}
};

// `CycFoo<u8>: Send` requires itself through `u8: CycTr`, which rustc's default trait solver
// cannot decide
const SEND_CYCLE_IMPLS: &str = code_str! {
    unsafe impl<T: CycTr> Send for CycFoo<T> {}
    impl<T> CycTr for T where CycFoo<T>: Send {}
};

test_verify_one_file! {
    #[test] closure_captures_send_cycle_value_in_exec COMMON.to_string() + SEND_CYCLE + verus_code_str! {
        pub fn f() -> impl Fn() {
            let x: CycFoo<u8> = CycFoo(0u8);
            move || { let _ = &x; }
        }
    } + SEND_CYCLE_IMPLS => Ok(err) => assert_auto_trait_warning(
        err,
        "Verus cannot check that the auto traits of the return type of `f` match before and after ghost code is erased",
        "Verus cannot compare the conditions of the `Send` impl for `CycFoo<u8>`",
    )
}

test_verify_one_file! {
    #[test] async_tracked_send_cycle_value_across_await COMMON.to_string() + SEND_CYCLE + verus_code_str! {
        pub async fn f() -> u64 {
            let t: Tracked<CycFoo<u8>> = Tracked(get_t::<CycFoo<u8>>());
            g().await;
            proof { use_t(t.borrow()); }
            0
        }
    } + SEND_CYCLE_IMPLS => Ok(err) => assert_auto_trait_warning(
        err,
        "Verus cannot check that the auto traits of the future returned by `f` match before and after ghost code is erased",
        "Verus cannot compare the conditions of the `Send` impl for `CycFoo<u8>`",
    )
}

// The same cycle for `Unpin`, whose impls Verus accepts inside `verus!`
const UNPIN_CYCLE: &str = verus_code_str! {
    pub struct CycFoo<T>(pub T);
    pub trait CycTr {}

    impl<T: CycTr> Unpin for CycFoo<T> {}
    impl<T> CycTr for T where CycFoo<T>: Unpin {}
};

test_verify_one_file! {
    #[test] closure_captures_unpin_cycle_value_in_exec COMMON.to_string() + UNPIN_CYCLE + verus_code_str! {
        pub fn f() -> impl Fn() {
            let x: CycFoo<u8> = CycFoo(0u8);
            move || { let _ = &x; }
        }
    } => Ok(err) => assert_auto_trait_warning(
        err,
        "Verus cannot check that the auto traits of the return type of `f` match before and after ghost code is erased",
        "Verus cannot compare the conditions of the `Unpin` impl for `CycFoo<u8>`",
    )
}

test_verify_one_file! {
    #[test] closure_captures_tracked_unpin_cycle_value_only_in_proof COMMON.to_string() + UNPIN_CYCLE + verus_code_str! {
        pub fn f() -> impl Fn() {
            let t: Tracked<CycFoo<u8>> = Tracked(get_t::<CycFoo<u8>>());
            move || { proof { use_t(t.borrow()); } }
        }
    } => Ok(err) => assert_auto_trait_warning(
        err,
        "Verus cannot check that the auto traits of the return type of `f` match before and after ghost code is erased",
        "Verus cannot compare the conditions of the `Unpin` impl for `CycFoo<u8>`",
    )
}

// Each `Rec<T>` contains a `Rec<(T, T)>`, so following the fields never ends
const RECURSIVE: &str = verus_code_str! {
    pub struct Rec<T: 'static>(pub Option<&'static Rec<(T, T)>>, pub T);
};

test_verify_one_file! {
    #[test] closure_captures_polymorphically_recursive_value COMMON.to_string() + RECURSIVE + verus_code_str! {
        pub fn f(r: Rec<u8>) -> impl Fn() {
            move || { let _ = &r; }
        }
    } => Ok(err) => assert_auto_trait_warning(
        err,
        "Verus cannot check that the auto traits of the return type of `f` match before and after ghost code is erased",
        "the type is too large for Verus to compare its auto traits",
    )
}

test_verify_one_file! {
    #[test] closure_captures_polymorphically_recursive_generic_value COMMON.to_string() + RECURSIVE + verus_code_str! {
        pub fn f<T>(r: Rec<T>) -> impl Fn() {
            move || { let _ = &r; }
        }
    } => Ok(err) => assert_auto_trait_warning(
        err,
        "Verus cannot check that the auto traits of the return type of `f` match before and after ghost code is erased",
        "the type is too large for Verus to compare its auto traits",
    )
}

test_verify_one_file! {
    #[test] async_fn_only_when_compiled_warns COMMON.to_string() + verus_code_str! {
        #[cfg(not(verus_keep_ghost_body))]
        pub async fn f() {}
    } => Ok(err) => assert_auto_trait_warning(
        err,
        "Verus cannot check that the auto traits of the future returned by `f` match before and after ghost code is erased",
        "Verus cannot find the verified future returned by `f`",
    )
}

const LOCAL_TYPE_ARGUMENT: &str = verus_code_str! {
    pub struct W<T, U>(pub T, pub U);
    pub trait Tr<U> {}

    #[verifier::external_body]
    fn mk_w<T, U>(t: T, u: U) -> W<T, U> {
        W(t, u)
    }
};

// `W<T, U>` is `Send` only when `T: Tr<U>`, which is not an auto-trait requirement
const LOCAL_TYPE_ARGUMENT_IMPLS: &str = code_str! {
    unsafe impl<T: Tr<U>, U> Send for W<T, U> {}
};

test_verify_one_file! {
    #[test] send_impl_depending_on_local_closure_type_warns COMMON.to_string() + LOCAL_TYPE_ARGUMENT + verus_code_str! {
        pub fn f<T>(t: T) -> impl Fn() {
            let c = || {};
            let w = mk_w(t, c);
            move || { let _ = &w; }
        }
    } + LOCAL_TYPE_ARGUMENT_IMPLS => Ok(err) => assert_auto_trait_warning(
        err,
        "Verus cannot check that the auto traits of the return type of `f` match before and after ghost code is erased",
        "Verus cannot compare the conditions of the `Send` impl for `W<T, {closure@",
    )
}

test_verify_one_file! {
    #[test] send_impl_depending_on_opaque_type_warns COMMON.to_string() + LOCAL_TYPE_ARGUMENT + verus_code_str! {
        fn h() -> impl Sized {
            0u8
        }

        pub fn f<T>(t: T) -> impl Fn() {
            let w = mk_w(t, h());
            move || { let _ = &w; }
        }
    } + LOCAL_TYPE_ARGUMENT_IMPLS => Ok(err) => assert_auto_trait_warning(
        err,
        "Verus cannot check that the auto traits of the return type of `f` match before and after ghost code is erased",
        "Verus cannot compare the conditions of the `Send` impl for `W<T, impl Sized>`",
    )
}

test_verify_one_file! {
    #[test] dyn_type_with_local_closure_argument_warns COMMON.to_string() + verus_code_str! {
        pub trait Tr<U> {}

        #[verifier::external_body]
        fn mk_dyn<T, U>(t: T, u: U) -> Box<dyn Tr<(T, U)>> {
            unimplemented!()
        }

        pub fn f<T>(t: T) -> impl Fn() {
            let b = mk_dyn(t, || {});
            move || { let _ = &b; }
        }
    } => Ok(err) => assert_auto_trait_warning(
        err,
        "Verus cannot check that the auto traits of the return type of `f` match before and after ghost code is erased",
        "Verus cannot match `dyn Tr<(T, {closure@",
    )
}

test_verify_one_file_with_options! {
    #[test] no_lifetime_warns_for_async ["--no-lifetime", "--compile"] => COMMON.to_string() + verus_code_str! {
        pub async fn f() -> u64 {
            g().await;
            0
        }
    } => Ok(err) => assert_vir_warning_msg(
        err,
        "Verus cannot check the auto traits of the compiled future returned by `f` without lifetime checking (`--no-lifetime`)",
    )
}

test_verify_one_file_with_options! {
    #[test] no_lifetime_warns_for_nested_async ["--no-lifetime", "--compile"] => COMMON.to_string() + verus_code_str! {
        async fn h() -> u64 {
            0
        }

        pub fn f() -> impl std::future::Future<Output = u64> {
            h()
        }
    } => Ok(err) => assert_vir_warning_msg(
        err,
        "Verus cannot check the auto traits of the compiled return type of `f` without lifetime checking (`--no-lifetime`)",
    )
}

test_verify_one_file_with_options! {
    #[test] no_lifetime_checks_closures ["--no-lifetime", "--compile"] => COMMON.to_string() + verus_code_str! {
        pub fn f() -> impl Fn() {
            let t: Tracked<Rc<u64>> = Tracked(get_rc());
            move || { proof { use_rc(t.borrow()); } }
        }
    } => Err(err) => assert_auto_trait_error(
        err,
        "the auto-trait conditions of the return type of `f` differ before and after ghost code is erased: `Send`, `Sync`",
        &[],
    )
}
