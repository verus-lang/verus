#![feature(rustc_private)]
#[macro_use]
mod common;
use common::*;

test_verify_one_file! {
    #[test] test_basic_async_function_ensures_pass verus_code! {
        use vstd::prelude::*;
        async fn foo() -> (ret: usize)
            ensures
                ret == 1,
        {
            1
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] test_basic_async_function_ensures_fail verus_code! {
        use vstd::prelude::*;
        async fn foo() -> (ret: usize)
            ensures
                ret == 2,  // FAILS
        {
            1
        }
    } => Err(e) => assert_one_fails(e)
}

test_verify_one_file! {
    #[test] test_basic_async_function_and_await verus_code! {
        use vstd::prelude::*;
        async fn foo() -> (ret: usize)
            ensures
                ret == 1,
        {
            1
        }
        async fn bar() {
            let future = foo();
            let ret = future.await;
            assert(ret == 1);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] test_basic_async_function_util verus_code! {
        use vstd::prelude::*;
        use vstd::future::*;
        async fn foo() -> (ret: usize)
            ensures
                ret == 1,
        {
            1
        }
        async fn bar() {
            let future = foo();
            assert(future.obeys_future_laws());
            assert(future.awaited() ==> future@ == 1);
            let ret = future.await;
            assert(ret == 1);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] test_async_function_ensures_called_from_other_module verus_code! {
        mod m1 {
            use vstd::prelude::*;
            pub async fn foo() -> (ret: usize)
                ensures
                    ret == 1,
            {
                1
            }
        }
        mod m2 {
            use vstd::prelude::*;
            fn bar() {
                let future = crate::m1::foo();
            }
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] test_basic_async_function_lifetime_fail verus_code! {
        use vstd::prelude::*;
        async fn foo(x :&usize) -> (ret: usize)
            ensures
                ret == 1,
        {
            1
        }
        async fn bar() {
            let mut x = 233;
            let future = foo(&x);
            x = 2333;
            let ret = future.await;
            x = 2333;
        }
    } => Err(err) => assert_rust_error_msg(err, "cannot assign to `x` because it is borrowed")
}

test_verify_one_file! {
    #[test] test_basic_async_function_nested_pass verus_code! {
        use vstd::prelude::*;
        use core::future::*;
        use vstd::future::*;
        async fn foo() -> (ret: usize)
            ensures
                ret == 233,
        {
            233
        }

        async fn foo_of_foo() -> (ret: impl Future<Output = usize>)
            ensures
                ret.obeys_future_laws(),
                ret.awaited() ==> ret@ == 233,
        {
            foo()
        }
        async fn bar() {
            let future_of_future = foo_of_foo();
            let ret = future_of_future.await.await;
            assert(ret == 233);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] test_await_outside_of_async_function_fail verus_code! {
        use vstd::prelude::*;
        async fn foo() -> (ret: usize)
            ensures
                ret == 233,
        {
            233
        }

        fn bar() {
            let future = foo();
            future.await;
        }
    } => Err(err) => assert_rust_error_msg(err, "`await` is only allowed inside `async` functions and blocks")
}

test_verify_one_file! {
    #[test] test_async_function_external_specification verus_code! {
        use vstd::prelude::*;
        #[verifier(external)]
        async fn negate_bool(b: bool, x: u8) -> bool {
            !b
        }

        #[verifier(external_fn_specification)]
        async fn negate_bool_requires_ensures(b: bool, x: u8) -> (ret_b: bool)
            requires x != 0,
            ensures ret_b == !b
        {
            negate_bool(b, x).await
        }

        async fn foo(){
            let future = negate_bool(true, 1);
            let ret = future.await;
            assert(ret == false);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] test_async_function_mut_ref_ok verus_code! {
        use vstd::prelude::*;
        pub async fn bar(x: &mut usize) -> (ret: ())
            ensures
                *final(x) == 2333,
        {
            *x = 2333;
        }

        async fn foo(){
            let mut x = 233;
            let future = bar(&mut x);
            future.await;
            assert(x == 2333);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] unit_return_value_issue2321 verus_code! {
        use vstd::prelude::*;
        async fn set_zero(x: &mut usize)
            ensures *final(x) == 0,
        {
            *x = 0;
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] async_impl_future_trait_issue2521 code! {
        use std::future::Future;
        use vstd::prelude::*;

        trait T {
            fn f() -> impl Future;
        }

        struct S;

        impl T for S {
          fn f() -> impl Future { async {} }
        }

        verus! {
          async fn foo();
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] async_spec_fn verus_code! {
        async spec fn foo() -> bool {
            true
        }
    } => Err(err) => assert_vir_error_msg(err, "async is only supported for `exec` functions")
}

test_verify_one_file! {
    #[test] async_proof_fn verus_code! {
        async proof fn foo() -> bool {
            true
        }
    } => Err(err) => assert_vir_error_msg(err, "async is only supported for `exec` functions")
}

test_verify_one_file! {
    #[test] async_with_returns verus_code! {
        use vstd::prelude::*;

        async fn foo() -> (ret: u64)
            returns 3u64
        {
            return 3;
        }

        async fn foo_fails() -> (ret: u64)
            returns 3u64
        {
            return 4; // FAILS
        }

        async fn get_foo() {
            let f = foo().await;
            assert(f == 3);
        }

        async fn get_foo_fails() {
            let f = foo().await;
            assert(f == 4); // FAILS
        }
    } => Err(err) => assert_fails(err, 2)
}

test_verify_one_file! {
    #[test] async_with_allow_in_spec verus_code! {
        spec fn foo_spec() -> u64 {
            3
        }

        #[verifier::allow_in_spec]
        async fn foo() -> (ret: u64)
            returns 3u64
        {
            return 3;
        }
    } => Err(err) => assert_vir_error_msg(err, "async is not supported together with `allow_in_spec`")
}

test_verify_one_file_with_options! {
    #[test] async_with_mismatch_type ["--allow-hand-written-internal-attrs"] => code! {
        #[verus::internal(verus_macro)]
        async fn foo() -> u64 {
            ::vstd::prelude::ensures(|ret: u32|
                    [::vstd::prelude::spec_eq(ret, 3u64)]);
            return 3;
        }
    } => Err(err) => assert_vir_error_msg(err, "return type does not match binder in ensures")
}

test_verify_one_file! {
    #[test] hir_typeck_depends_on_borrowck_issue2323 verus_code! {
        use vstd::prelude::*;
        use std::future::Future;

        pub fn consumes_opaque<F>(f: F)
            where
            F: Future<Output = usize> + Send,
        {}

        async fn ret42() -> (res: usize)
        {
            42
        }
        async fn verified_join_set_client() {
            let f1 = ret42();
            consumes_opaque(f1);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] hir_typeck_depends_on_borrowck_type_error verus_code! {
        use vstd::prelude::*;
        use std::future::Future;

        pub fn consumes_opaque<F>(f: F)
            where
            F: Future<Output = usize> + Send,
        {}

        async fn ret42() -> (res: usize)
        {
            42u64
        }
        async fn verified_join_set_client() {
            let f1 = ret42();
            consumes_opaque(f1);
        }
    } => Err(err) => {
        assert!(err.errors.len() == 2);
        assert!(err.errors[0].message.contains("mismatched types"));
        assert!(err.errors[1].message.contains("type-checking error"));
    }
}

test_verify_one_file! {
    #[test] hir_typeck_depends_on_borrowck_marker_trait_error verus_code! {
        use vstd::prelude::*;
        use std::future::Future;
        use std::rc::Rc;

        pub fn consumes_opaque<F>(f: F)
            where
            F: Future<Output = usize> + Send,
        {}

        async fn moo() { }

        fn consume(x: Rc<u64>) { }

        async fn ret42() -> (res: usize)
        {
            let x = Rc::new(20); // not a Send type
            moo().await;
            consume(x);
            42
        }

        async fn verified_join_set_client() {
            let f1 = ret42();
            consumes_opaque(f1);
        }
    } => Err(err) => assert_vir_error_msg(err, "future cannot be sent between threads safely")
}

test_verify_one_file! {
    #[test] hir_typeck_depends_on_borrowck_marker_trait_error_tracked verus_code! {
        use vstd::prelude::*;
        use std::future::Future;
        use std::rc::Rc;

        pub fn consumes_opaque<F>(f: F)
            where
            F: Future<Output = usize> + Send,
        {}

        async fn moo() { }

        axiom fn get_rc() -> (tracked r: Rc<u64>);
        proof fn consume(tracked x: Rc<u64>) { }

        async fn ret42() -> (res: usize)
        {
            let tracked x = get_rc(); // not a Send type
            moo().await;
            proof { consume(x); }
            42
        }

        async fn verified_join_set_client() {
            let f1 = ret42();
            consumes_opaque(f1);
        }
    } => Err(err) => assert_vir_error_msg(err, "future cannot be sent between threads safely")
}

test_verify_one_file! {
    #[test] opaque_type_with_anon_consts verus_code! {
        use vstd::prelude::*;
        use std::future::Future;

        pub fn consumes_opaque<'a, F>(f: F)
            where
            F: Future<Output = usize> + Send
        {}

        async fn ret42(r: &usize) -> (res: usize)
        {
            *r
        }

        async fn caller() {
            let j = 5;
            let f1 = ret42(&j);
            // The presence of the anonymous const (the 2 in the array type)
            // can cause dependency ordering issues if we aren't careful.
            let r: [u64; 2] = [0, 1];
            consumes_opaque(f1);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] opaque_type_with_anon_consts_fail verus_code! {
        use vstd::prelude::*;
        use std::future::Future;

        spec const N: usize = 5;

        pub fn consumes_opaque<'a, F>(f: F)
            where
            F: Future<Output = usize> + Send
        {}

        async fn ret42(r: &usize) -> (res: usize)
        {
            *r
        }

        async fn caller() {
            let j = 5;
            let f1 = ret42(&j);
            // The presence of the anonymous const (the 2 in the array type)
            // can cause dependency ordering issues if we aren't careful.
            // The dependency issues are related to this particular mode-checking error,
            // so this test is here to ensure the mode-checking error still fires
            // even in the presence of the opaque type dependency scenario.
            let r = [0u8; core::mem::size_of_val(&N)];
            consumes_opaque(f1);
        }
    } => Err(err) => assert_vir_error_msg(err, "cannot read const with mode spec")
}

test_verify_one_file! {
    #[test] custom_future_without_future_laws verus_code! {
        use vstd::prelude::*;
        use core::future::Future;
        use std::pin::Pin;
        use std::task::{Context, Poll};
        use std::sync::atomic::{AtomicU64, Ordering};

        exec static COUNTER: AtomicU64 ensures true { AtomicU64::new(0) }

        struct CustomFuture;

        impl Future for CustomFuture {
            type Output = u64;

            fn poll(self: Pin<&mut Self>, _cx: &mut Context<'_>) -> Poll<u64> {
                Poll::Ready(COUNTER.fetch_add(1, Ordering::SeqCst))
            }
        }

        impl vstd::future::FutureSpecImpl for CustomFuture {
            open spec fn obeys_future_laws(&self) -> bool {
                false
            }

            #[verifier::prophetic]
            uninterp spec fn view(&self) -> u64;

        }

        async fn equality_is_unknown() {
            let future1 = CustomFuture;
            let future2 = CustomFuture;
            assert(future1 == future2);
            let output1 = future1.await;
            let output2 = future2.await;
            assert(output1 == output2); // FAILS
        }

        async fn inequality_is_unknown() {
            let future1 = CustomFuture;
            let future2 = CustomFuture;
            assert(future1 == future2);
            let output1 = future1.await;
            let output2 = future2.await;
            assert(output1 != output2); // FAILS
        }
    } => Err(err) => assert_fails(err, 2)
}

test_verify_one_file! {
    #[test] custom_future_awaited_is_opaque verus_code! {
        use vstd::prelude::*;
        use core::future::Future;
        use std::pin::Pin;
        use std::task::{Context, Poll};

        struct CustomFuture;

        impl Future for CustomFuture {
            type Output = ();

            fn poll(self: Pin<&mut Self>, _cx: &mut Context<'_>) -> Poll<()> {
                Poll::Pending
            }
        }

        impl vstd::future::FutureSpecImpl for CustomFuture {
            open spec fn obeys_future_laws(&self) -> bool {
                false
            }

            #[verifier::prophetic]
            uninterp spec fn view(&self) -> ();
        }

        async fn no_contradiction() {
            CustomFuture.await;
            assert(false); // FAILS
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test] custom_future_poll_must_return_view verus_code! {
        use vstd::prelude::*;
        use core::future::Future;
        use std::pin::Pin;
        use std::task::{Context, Poll};
        use std::sync::atomic::{AtomicU64, Ordering};

        exec static COUNTER: AtomicU64 ensures true { AtomicU64::new(0) }

        struct CustomFuture;

        impl Future for CustomFuture {
            type Output = u64;

            fn poll(self: Pin<&mut Self>, _cx: &mut Context<'_>) -> Poll<u64> {
                Poll::Ready(COUNTER.fetch_add(1, Ordering::SeqCst))
            }
        }

        impl vstd::future::FutureSpecImpl for CustomFuture {
            open spec fn obeys_future_laws(&self) -> bool {
                true
            }

            #[verifier::prophetic]
            uninterp spec fn view(&self) -> u64;

        }
    } => Err(err) => assert_vir_error_msg(err, "postcondition not satisfied")
}

test_verify_one_file! {
    #[test] custom_future_pending_preserves_view verus_code! {
        use vstd::prelude::*;
        use core::future::Future;
        use std::pin::Pin;
        use std::task::{Context, Poll};

        pub struct Drift {
            pub output: u64,
        }

        impl Future for Drift {
            type Output = u64;

            fn poll(self: Pin<&mut Self>, _cx: &mut Context<'_>) -> Poll<u64> {
                let this = self.get_mut();
                this.output = if this.output == 0 { 1 } else { 0 };
                Poll::Pending
            }
        }

        impl vstd::future::FutureSpecImpl for Drift {
            open spec fn obeys_future_laws(&self) -> bool {
                true
            }

            #[verifier::prophetic]
            open spec fn view(&self) -> u64 {
                self.output
            }

        }
    } => Err(err) => assert_vir_error_msg(err, "postcondition not satisfied")
}

test_verify_one_file! {
    #[test] custom_future_obeys_future_laws verus_code! {
        use vstd::prelude::*;
        use vstd::future::FutureSpec;
        use core::future::Future;
        use std::pin::Pin;
        use std::task::{Context, Poll};

        pub struct Delay {
            pub output: u64,
            pub ready: bool,
        }

        impl Future for Delay {
            type Output = u64;

            fn poll(self: Pin<&mut Self>, _cx: &mut Context<'_>) -> Poll<u64> {
                let this = self.get_mut();
                if this.ready {
                    Poll::Ready(this.output)
                } else {
                    this.ready = true;
                    Poll::Pending
                }
            }
        }

        impl vstd::future::FutureSpecImpl for Delay {
            open spec fn obeys_future_laws(&self) -> bool {
                true
            }

            #[verifier::prophetic]
            open spec fn view(&self) -> u64 {
                self.output
            }

        }

        pub struct Never;

        impl Future for Never {
            type Output = u64;

            fn poll(self: Pin<&mut Self>, _cx: &mut Context<'_>) -> Poll<u64> {
                Poll::Pending
            }
        }

        impl vstd::future::FutureSpecImpl for Never {
            open spec fn obeys_future_laws(&self) -> bool {
                true
            }

            #[verifier::prophetic]
            uninterp spec fn view(&self) -> u64;

        }

        async fn run(x: u64) -> (r: u64)
            ensures r == x,
        {
            let d = Delay { output: x, ready: false };
            assert(d@ == x);
            d.await
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] into_future_await_uses_conversion verus_code! {
        use vstd::prelude::*;
        use core::future::{Future, IntoFuture};
        use std::pin::Pin;
        use std::task::{Context, Poll};

        pub struct Ready7;

        impl Future for Ready7 {
            type Output = u64;

            fn poll(self: Pin<&mut Self>, _cx: &mut Context<'_>) -> Poll<u64> {
                Poll::Ready(7)
            }
        }

        impl vstd::future::FutureSpecImpl for Ready7 {
            open spec fn obeys_future_laws(&self) -> bool {
                true
            }

            #[verifier::prophetic]
            open spec fn view(&self) -> u64 {
                7
            }
        }

        pub struct Gen;

        impl IntoFuture for Gen {
            type Output = u64;
            type IntoFuture = Ready7;

            fn into_future(self) -> Ready7 {
                Ready7
            }
        }

        async fn run() -> (r: u64)
            ensures r == 7,
        {
            Gen.await
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] into_future_await_result_is_unknown verus_code! {
        use vstd::prelude::*;
        use core::future::{Future, IntoFuture};
        use std::pin::Pin;
        use std::task::{Context, Poll};
        use std::sync::atomic::{AtomicU64, Ordering};

        exec static COUNTER: AtomicU64 ensures true { AtomicU64::new(0) }

        pub struct Val {
            pub v: u64,
        }

        impl Future for Val {
            type Output = u64;

            fn poll(self: Pin<&mut Self>, _cx: &mut Context<'_>) -> Poll<u64> {
                Poll::Ready(self.get_mut().v)
            }
        }

        impl vstd::future::FutureSpecImpl for Val {
            open spec fn obeys_future_laws(&self) -> bool {
                true
            }

            #[verifier::prophetic]
            open spec fn view(&self) -> u64 {
                self.v
            }
        }

        pub struct Gen;

        impl IntoFuture for Gen {
            type Output = u64;
            type IntoFuture = Val;

            fn into_future(self) -> Val {
                Val { v: COUNTER.fetch_add(1, Ordering::SeqCst) }
            }
        }

        async fn run() -> (r: (u64, u64))
            ensures r.0 == r.1, // FAILS
        {
            let a = Gen.await;
            let b = Gen.await;
            (a, b)
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test] into_future_await_uses_ensures verus_code! {
        use vstd::prelude::*;
        use core::future::{Future, IntoFuture};
        use std::pin::Pin;
        use std::task::{Context, Poll};

        pub struct Val {
            pub v: u64,
        }

        impl Future for Val {
            type Output = u64;

            fn poll(self: Pin<&mut Self>, _cx: &mut Context<'_>) -> Poll<u64> {
                Poll::Ready(self.get_mut().v)
            }
        }

        impl vstd::future::FutureSpecImpl for Val {
            open spec fn obeys_future_laws(&self) -> bool {
                true
            }

            #[verifier::prophetic]
            open spec fn view(&self) -> u64 {
                self.v
            }
        }

        pub struct Gen {
            pub n: u64,
        }

        impl IntoFuture for Gen {
            type Output = u64;
            type IntoFuture = Val;

            fn into_future(self) -> (r: Val)
                ensures r.v == self.n,
            {
                Val { v: self.n }
            }
        }

        async fn run(n: u64) -> (r: u64)
            ensures r == n,
        {
            Gen { n }.await
        }

        async fn run_fails(n: u64) -> (r: u64)
            ensures r == n + 1, // FAILS
        {
            Gen { n }.await
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test] closure_in_send_async_fn verus_code! {
        use vstd::prelude::*;
        fn need_send<T: Send>(t: T) {}
        pub enum E { P(u8) }
        fn ser(v: u8) -> Result<u8, u8> { Ok(v) }
        pub async fn a1(x: u8) -> Result<u8, E> {
            let y = ser(x).map_err(|e| E::P(e))?;
            Ok(y)
        }
        pub async fn g1() { let _ = a1(1).await; }
        pub fn d1() { need_send(g1()); need_send(a1(2)); }
    } => Ok(())
}

test_verify_one_file! {
    #[test] non_send_future_still_rejected verus_code! {
        use vstd::prelude::*;
        fn need_send<T: Send>(t: T) {}
        async fn yield_now() {}
        #[verifier::external_body]
        fn rc() -> std::rc::Rc<u8> { std::rc::Rc::new(1) }
        pub async fn holds_rc() -> u8 {
            let r = rc();
            yield_now().await;
            let _ = r;
            0
        }
        pub fn d1() { need_send(holds_rc()); }
    } => Err(err) => assert!(err.errors.iter().any(|e| e.message.contains("cannot be sent between threads safely")))
}

test_verify_one_file! {
    // `async fn` in a trait and its impl, with the trait outside verus! (as enum_dispatch
    // generates): rustc compares the impl's future type with the trait's and needs its
    // regions; the type_of_opaque override must not apply to it (it caused an ICE)
    #[test] test_async_fn_in_trait_impl_no_ice code! {
        use vstd::prelude::*;
        trait Run {
            async fn run(&self, x: &u8) -> u8;
        }
        verus! {
            struct C;
            impl Run for C {
                async fn run(&self, x: &u8) -> u8 { *x }
            }
            async fn go(c: &C) -> u8 {
                let y = 3u8;
                c.run(&y).await
            }
        }
    } => Ok(())
}

test_verify_one_file! {
    // a verified `async fn` in a trait impl whose future is required to be `Send`
    // (enum_dispatch-generated `Execute` impls in kraken-cli) used to crash like the free case
    #[test] test_async_fn_in_trait_impl_send code! {
        use vstd::prelude::*;
        trait Execute { async fn execute(self, ctx: &Ctx) -> u8; }
        verus! {
            pub struct Ctx { pub n: u8 }
            pub struct A { pub x: u8 }
            impl Execute for A {
                async fn execute(self, ctx: &Ctx) -> u8 { self.x }
            }
            #[verifier::external_body]
            fn require_send<T: Send>(_t: T) {}
            pub fn go(a: A, c: &Ctx) { require_send(a.execute(c)); }
        }
    } => Ok(())
}

test_verify_one_file_with_options! {
    #[test] async_fn_mut_param ["--edition 2024"] => verus_code! {
        use vstd::prelude::*;
        async fn f(mut a: u8) -> (r: u8)
            ensures r == 2,
        {
            a = 1;
            let b = &mut a;
            *b = 2;
            a
        }
        async fn g(mut a: Option<u8>) -> (r: bool)
            ensures r == a is Some,
        {
            match a.as_mut() {
                Some(x) => { *x = 1; true }
                None => false,
            }
        }
        async fn h(mut a: u8, b: u8) -> (r: u8)
            ensures r == b,
        {
            a = b;
            a
        }
        async fn wrong(mut a: u8) -> (r: u8)
            ensures r == 2, // FAILS
        {
            a = 1;
            a
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test] async_fn_tracked_param verus_code! {
        use vstd::prelude::*;

        proof fn use_tracked(tracked r: &u64) {}

        async fn ret7() -> u64 {
            7
        }

        async fn f(Tracked(r): Tracked<u64>) -> u64 {
            let x = ret7().await;
            proof {
                use_tracked(&r);
                assert(r == r);
            }
            x
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] async_fn_ghost_param verus_code! {
        use vstd::prelude::*;

        async fn ret7() -> u64 {
            7
        }

        async fn f(Ghost(g): Ghost<int>) -> u64
            requires g > 0,
        {
            let x = ret7().await;
            assert(g > 0);
            x
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] async_fn_ghost_tracked_params verus_code! {
        use vstd::prelude::*;

        async fn f(x: u64, Ghost(g): Ghost<int>, Tracked(r): Tracked<u64>) -> (ret: u64)
            requires
                r == 3,
                g == x + 1,
            ensures ret == r,
        {
            3
        }

        async fn f_fails(x: u64, Ghost(g): Ghost<int>, Tracked(r): Tracked<u64>) -> (ret: u64)
            requires
                r == 3,
                g == x + 1,
            ensures ret == g, // FAILS
        {
            3
        }

        async fn caller() {
            let ret = f(2, Ghost(3), Tracked(3)).await;
            assert(ret == 3);
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test] async_method_tracked_param verus_code! {
        use vstd::prelude::*;

        struct S {
            v: u64,
        }

        impl S {
            async fn m(&self, Tracked(r): Tracked<u64>) -> (ret: u64)
                requires r == self.v,
                ensures ret == r,
            {
                self.v
            }
        }
    } => Ok(())
}
