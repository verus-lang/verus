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
    // a call through the function item of an async function returns the future; the ensures
    // hold for the value that awaiting it produces
    #[test] async_fn_item_ensures_after_await verus_code! {
        use vstd::prelude::*;

        async fn seven(x: &u64) -> (r: u64)
            ensures r == 7,
        {
            7
        }

        async fn through_item(x: &u64) -> (r: u64)
            ensures r == 7,
        {
            let f = seven;
            let fut = f(x);
            fut.await
        }

        struct C {
            n: u64,
        }

        async fn set5(c: &mut C)
            ensures final(c).n == 5,
        {
            c.n = 5;
        }

        async fn awaited(c: &mut C)
            requires old(c).n == 0,
        {
            let f = set5;
            f(c).await;
            assert(c.n == 5);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] async_fn_item_ensures_not_before_await verus_code! {
        use vstd::prelude::*;

        struct C {
            n: u64,
        }

        async fn set5(c: &mut C)
            ensures final(c).n == 5,
        {
            c.n = 5;
        }

        fn never_awaited(c: &mut C)
            requires old(c).n == 0,
        {
            let f = set5;
            {
                let _fut = f(c);
            }
            assert(c.n == 5); // FAILS
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test] async_fn_item_diverging_body verus_code! {
        use vstd::prelude::*;

        #[verifier::exec_allows_no_decreases_clause]
        async fn stuck()
            ensures false,
        {
            loop {}
        }

        fn proves_false()
            ensures false, // FAILS
        {
            let f = stuck;
            let _fut = f();
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test] join_all_of_async_fn_futures_from_map_closure verus_code! {
        use core::future::Future;
        use vstd::prelude::*;
        use vstd::future::*;
        use vstd::std_specs::iter::IteratorSpec;

        // A trusted model of `futures::future::join_all`: it turns `iter` into an iterator,
        // runs the iterator to its end and awaits every future it yields, in order
        #[verifier::external_body]
        pub fn join_all<I: IntoIterator>(iter: I) -> (joined: Vec<<I::Item as Future>::Output>)
            where
                I::Item: Future,
            ensures
                exists|it: I::IntoIter| #[trigger] (I::into_iter).ensures((iter,), it) && (
                    IteratorSpec::obeys_prophetic_iter_laws(&it) ==> {
                        &&& joined@.len() == IteratorSpec::remaining(&it).len()
                        &&& forall|i: int| #![trigger joined@[i]] 0 <= i < joined@.len() ==> {
                            &&& IteratorSpec::produces(&it)[i]
                            &&& IteratorSpec::remaining(&it)[i].awaited()
                            &&& joined@[i] == IteratorSpec::remaining(&it)[i]@
                        }
                    }),
        {
            unimplemented!()
        }

        pub async fn acknowledged(i: u8) -> (r: u8)
            ensures r == i,
        {
            i
        }

        // An async fn's futures returned from an iterator `map` closure (the closure's
        // `FnOnce::Output` is the async fn's opaque future type)
        pub fn map_to_async_fn_futures(v: Vec<u8>) {
            let joined = join_all(v.into_iter().map(|i: u8| acknowledged(i)));
            assert(joined@.len() == v@.len());
        }

        // The same futures pushed into a vector: the joined outputs are their awaited values
        pub fn vec_of_async_fn_futures() {
            let mut futures = Vec::new();
            futures.push(acknowledged(3));
            futures.push(acknowledged(4));
            let joined = join_all(futures);
            assert(joined@.len() == 2);
            assert(joined@[0] == 3 && joined@[1] == 4);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] join_all_of_async_fn_futures_from_map_closure_fail verus_code! {
        use core::future::Future;
        use vstd::prelude::*;
        use vstd::future::*;
        use vstd::std_specs::iter::IteratorSpec;

        #[verifier::external_body]
        pub fn join_all<I: IntoIterator>(iter: I) -> (joined: Vec<<I::Item as Future>::Output>)
            where
                I::Item: Future,
            ensures
                exists|it: I::IntoIter| #[trigger] (I::into_iter).ensures((iter,), it) && (
                    IteratorSpec::obeys_prophetic_iter_laws(&it) ==> {
                        &&& joined@.len() == IteratorSpec::remaining(&it).len()
                        &&& forall|i: int| #![trigger joined@[i]] 0 <= i < joined@.len() ==> {
                            &&& IteratorSpec::produces(&it)[i]
                            &&& IteratorSpec::remaining(&it)[i].awaited()
                            &&& joined@[i] == IteratorSpec::remaining(&it)[i]@
                        }
                    }),
        {
            unimplemented!()
        }

        pub async fn acknowledged(i: u8) -> (r: u8)
            ensures r == i,
        {
            i
        }

        // The `map` closure has no postcondition, so nothing is known about the futures it
        // returns or their outputs, as when the closure's future is awaited directly (below)
        pub fn map_to_async_fn_futures(v: Vec<u8>) {
            let joined = join_all(v.into_iter().map(|i: u8| acknowledged(i)));
            assert(v@.len() > 0 ==> joined@[0] == v@[0]); // FAILS
        }

        pub async fn closure_future_awaited_directly() {
            let c = |i: u8| acknowledged(i);
            let v = c(1).await;
            assert(v == 1); // FAILS
        }

        // A future that is dropped instead of joined gives no facts
        pub fn dropped_future_not_awaited() {
            let dropped = acknowledged(5);
            let mut futures = Vec::new();
            futures.push(acknowledged(1));
            let joined = join_all(futures);
            assert(joined@[0] == 1);
            assert(dropped.awaited()); // FAILS
        }

        pub fn dropped_future_value() {
            let dropped = acknowledged(5);
            let mut futures = Vec::new();
            futures.push(acknowledged(1));
            let _joined = join_all(futures);
            assert(dropped@ == 5); // FAILS
        }

        // Before the join, the futures' values are unknown
        pub fn before_join() {
            let mut futures = Vec::new();
            futures.push(acknowledged(3));
            assert(futures@[0]@ == 3); // FAILS
            let _joined = join_all(futures);
        }
    } => Err(err) => assert_fails(err, 5)
}
