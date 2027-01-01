#![feature(rustc_private)]
#[macro_use]
mod common;
use common::*;

test_verify_one_file_with_options! {
    #[test] param_patterns_named_return ["vstd"] => code! {
        use vstd::prelude::*;

        #[verus_spec(r => ensures r == s)]
        fn strings((s, t): (String, String)) -> String {
            let _ = t;
            s
        }

        #[verus_spec(result => ensures result == value)]
        fn f<T>(_: T, value: u32, _: &mut u64) -> u32 {
            value
        }

        #[verus_spec(result => ensures result.1)]
        fn g(_: impl Sized, _: &impl Sized) -> (impl Sized, bool) {
            (true, true)
        }

        #[verus_spec]
        fn caller() {
            let mut value = 30u64;
            let result = f(false, 20, &mut value);
            proof! { assert(result == 20); }
            let result = g(true, &false);
            proof! { assert(result.1); }
        }
    } => Ok(())
}

test_verify_one_file_with_options! {
    #[test] verus_verify_basic_while ["exec_allows_no_decreases_clause"] =>  code! {
        #[verus_spec]
        fn test1() {
            let mut i = 0;
            #[verus_spec(
                invariant
                    i <= 10
            )]
            while i < 10
            {
                i = i + 1;
            }
            proof!{assert(i == 10);}
        }
    } => Ok(())
}

test_verify_one_file_with_options! {
    #[test] verus_verify_basic_loop ["exec_allows_no_decreases_clause"] => code! {
        #[verus_spec]
        fn test1() {
            let mut i = 0;
            let mut ret = 0;
            #[verus_spec(
                invariant i <= 10,
                invariant_except_break i <= 9,
                ensures i == 10, ret == 10
            )]
            loop
            {
                i = i + 1;
                if (i == 10) {
                    ret = i;
                    break;
                }
            }
            proof!{assert(ret == 10);}
        }
    } => Ok(())
}

test_verify_one_file_with_options! {
    #[test] verus_verify_basic_for_loop_verus_spec ["exec_allows_no_decreases_clause"] =>  code! {
        use vstd::prelude::*;
        #[verus_spec(v =>
            ensures
                v.len() == n,
                forall|i: int| 0 <= i < n ==> v[i] == i
        )]
        fn test_for_loop(n: u32) -> Vec<u32>
        {
            let mut v: Vec<u32> = Vec::new();
            #[verus_spec(
                invariant
                    v@ =~= Seq::new(i as nat, |k| k as u32),
            )]
            for i in 0..n
            {
                v.push(i);
            }
            v
        }
    } => Ok(())
}

test_verify_one_file_with_options! {
    #[test] verus_verify_for_loop_verus_spec_naming_iter ["exec_allows_no_decreases_clause"] =>  code! {
        use vstd::prelude::*;
        #[verus_spec(v =>
            ensures
                v.len() == n,
                forall|i: int| 0 <= i < n ==> v[i] == 0
        )]
        fn test(n: u32) -> Vec<u32>
        {
            let mut v: Vec<u32> = Vec::new();
            #[verus_spec(iter =>
                invariant
                    v@ =~= Seq::new(iter.index() as nat, |k| 0u32),
            )]
            for _ in 0..n
            {
                v.push(0);
            }
            v
        }
    } => Ok(())
}

test_verify_one_file_with_options! {
    #[test] verus_verify_basic_while_fail1 ["exec_allows_no_decreases_clause"] => code! {
        #[verus_spec]
        fn test1() {
            let mut i = 0;
            while i < 10 {
                i = i + 1;
            }
            proof!{assert(i == 10);} // FAILS
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file_with_options! {
    #[test] basic_while_false_invariant ["exec_allows_no_decreases_clause"] => code! {
        #[verus_verify]
        fn test1() {
            let mut i = 0;
            #[verus_spec(
                invariant
                    i <= 10, false
            )]
            while i < 10 {
                i = i + 1;
            }
        }
    } => Err(err) => assert_any_vir_error_msg(err, "invariant not satisfied before loop")
}

test_verify_one_file_with_options! {
    #[test] verus_verify_invariant_on_func ["exec_allows_no_decreases_clause"] => code! {
        #[verus_spec(
            invariant true
        )]
        fn test1() {}
    } => Err(err) => assert_any_vir_error_msg(err, "unexpected token")
}

test_verify_one_file! {
    #[test] test_use_macro_attributes code!{
        struct Abc<T> {
            t: T,
        }

        trait SomeTrait {
            #[verus_spec(ret =>
                requires true
                ensures ret
            )]
            fn f(&self) -> bool;
        }

        impl<S> Abc<S> {
            fn foo(&self)
                where S: SomeTrait
            {
                let ret = self.t.f();
                proof!{assert(ret);}
            }
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] test_bad_macro_attributes_in_trait code!{
        trait SomeTrait {
            #[verus_spec(
                ensures
                    true
            )]
            type T;
        }
    } => Err(err) => assert_any_vir_error_msg(err, "Misuse of #[verus_spec]")
}

test_verify_one_file_with_options! {
    #[test] test_no_verus_verify_attributes_in_trait_impl ["--no-external-by-default"] => code!{
        struct Abc<T> {
            t: T,
        }

        #[verus_verify]
        trait SomeTrait {
            #[verus_spec(requires true)]
            fn f(&self) -> bool;
        }

        impl<S> Abc<S> {
            fn foo(&self)
                where S: SomeTrait
            {
                let ret = self.t.f();
                proof!{assert(ret);}
            }
        }
    } => Err(err) => assert_vir_error_msg(err, "assertion failed")
}

test_verify_one_file! {
    #[test] test_failed_ensures_macro_attributes code!{
        #[verus_verify]
        trait SomeTrait {
            #[verus_spec(ret =>
                requires true
                ensures true, ret
            )]
            fn f(&self) -> bool;
        }

        #[verus_verify]
        impl SomeTrait for bool {
            fn f(&self) -> bool {
                *self
            }
        }
    } => Err(err) => assert_any_vir_error_msg(err, "postcondition not satisfied")
}

test_verify_one_file! {
    #[test] test_default_fn_use_macro_attributes code!{
        #[verus_verify]
        struct Abc<T> {
            t: T,
        }

        #[verus_verify]
        trait SomeTrait {
            #[verus_spec(ret =>
                requires true
                ensures ret
            )]
            fn f(&self) -> bool {
                true
            }
        }

        #[verus_verify]
        impl<S> Abc<S> {
            fn foo(&self)
                where S: SomeTrait
            {
                let ret = self.t.f();
                proof!{assert(ret);}
            }
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] test_default_failed_fn_use_macro_attributes code!{
        #[verus_verify]
        struct Abc<T> {
            t: T,
        }

        #[verus_verify(rlimit(2))]
        trait SomeTrait {
            #[verus_spec(ret =>
                requires true
                ensures ret, !ret
            )]
            fn f(&self) -> bool {
                true
            }
        }
    } => Err(err) => assert_vir_error_msg(err, "postcondition not satisfied")
}

test_verify_one_file! {
    #[test] test_external_body code!{
        #[verus_verify(external_body)]
        #[verus_spec(ret =>
            requires true
            ensures ret
        )]
        fn f() -> bool {
            false
        }

        fn g() {
            let r = f();
            proof!{assert(r);}
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] test_external_with_unsupported_features code!{
        #[verus_verify(external)]
        fn f<'a>(v: &'a mut [usize]) -> &'a mut usize {
            unimplemented!()
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] test_prover_attributes code!{
        #[verus_verify(spinoff_prover, rlimit(2))]
        #[verus_spec(
            ensures
                true
        )]
        fn test()
        {}
    } => Ok(())
}

test_verify_one_file! {
    #[test] test_invalid_combination_attr code!{
        #[verus_verify(external, spinoff_prover)]
        fn f<'a>(v: &'a mut [usize]) -> &'a mut usize {
            unimplemented!()
        }
    } => Err(e) => assert_any_vir_error_msg(e, "conflict parameters")
}

test_verify_one_file! {
    #[test] test_proof_decl code!{
        #[verus_spec]
        fn f() {}
        #[verus_spec]
        fn test() {
            proof!{
                let x = 1 as int;
                assert(x == 1);
            }
            proof_decl!{
                let ghost mut x;
                let tracked y = false;
                x = 2int;
                assert(!y);
                if x == 1 {
                    assert(false);
                }
            }

            f();
            proof!{
                assert(!y);
                assert(x == 2);
            }
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] test_proof_decl_reject_exec code!{
        #[verus_spec]
        fn f() {}
        #[verus_spec]
        fn test() {
            proof_decl!{
                f();
            }
            f();
        }
    } => Err(e) => assert_vir_error_msg(e, "cannot call function `test_crate::f` with mode exec")
}

test_verify_one_file! {
    #[test] test_proof_decl_reject_exec_local code!{
        #[verus_spec]
        fn test() {
            proof_decl!{
                let x = true;
            }
        }
    } => Err(e) => assert_vir_error_msg(e, "Exec local is not allowed in proof_decl")
}

test_verify_one_file! {
    #[test] test_proof_decl_reject_macro_assignment code!{
        macro_rules! bump {
            ($x:ident) => { $x = 1; };
        }

        #[verus_spec(r => ensures r == 1)]
        fn test() -> u32 {
            let mut x = 0u32;
            proof_decl! {
                bump!(x);
            }
            x
        }
    } => Err(e) => {
        let primary = e.errors[0].spans.iter().find(|s| s.is_primary).unwrap();
        assert_eq!(primary.line_start, primary.line_end);
        assert!(primary.text[0].text.contains("bump!(x)"));
        assert_vir_error_msg(e, "Macro statements are not supported in proof_decl!");
    }
}

test_verify_one_file! {
    #[test] test_with code!{
        #[verus_spec(ret =>
            with
                Tracked(y): Tracked<&mut int>,
                Ghost(w): Ghost<u32>,
                -> z: Ghost<u32>
            requires
                x < 100,
                *old(y) < 100,
            ensures
                *final(y) == x,
                ret == x,
                z@ == x,
        )]
        fn test_mut_tracked(x: u32) -> u32 {
            proof!{
                *y = x as int;
            }
            #[verus_spec(with |= Ghost(x))]
            x
        }

        #[verus_spec]
        fn test_call_mut_tracked(x: u32) {
            proof_decl!{
                let tracked mut y = 0;
            }
            {#[verus_spec(with Tracked(&mut y), Ghost(0) => _)]
            test_mut_tracked(1);
            };

            if x < 100 && #[verus_spec(with Tracked(&mut y), Ghost(0) => _)]test_mut_tracked(x) == 0 {
                return;
            }

            #[verus_spec(with Tracked(&mut y), Ghost(0) => Ghost(z))]
            let _ = test_mut_tracked(1);

            proof!{
                assert(y == 1);
                assert(z == 1);
            }
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] test_trait_signature code!{
        trait X {
            #[verus_spec(ret =>
                with
                    Tracked(y): Tracked<&mut u32>,
                    Ghost(w): Ghost<u32>,
                    -> z: Ghost<u32>
            )]
            fn f(&self, x: u32) -> bool;
        }
    } => Err(e) => assert_any_vir_error_msg(e, "`with` does not support trait")
}

test_verify_one_file! {
    #[test] test_unverified_code_signature code!{
        #[verus_spec(ret =>
            with
                Tracked(y): Tracked<&mut int>,
                Ghost(w): Ghost<u32>,
                -> z: Ghost<u32>
        )]
        fn test_mut_tracked(x: u32) -> u32 {
            proof!{
                *y = x as int;
            }
            #[verus_spec(with |= Ghost(x))]
            x
        }

        #[verifier::external]
        fn external_call_with_dummy(x: u32) -> u32 {
            #[verus_spec(with Tracked::assume_new(), Ghost::assume_new() => _)]
            test_mut_tracked(0)
        }

        #[verifier::external]
        fn external_call_untouched(x: u32) -> u32 {
            test_mut_tracked(0)
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] test_verified_call_unverified_signature code!{
        #[verus_spec(ret =>
            with
                Tracked(y): Tracked<&mut int>,
                Ghost(w): Ghost<u32>,
                -> z: Ghost<u32>
        )]
        fn test_mut_tracked(x: u32) -> u32 {
            proof!{
                *y = x as int;
            }
            #[verus_spec(with |= Ghost(x))]
            x
        }

        #[verus_spec]
        fn verified_call_unverified(x: u32) {
            test_mut_tracked(0); // FAILS
        }
    } => Err(e) => {
        assert!(e.errors[0].rendered.contains("with"));
        assert_one_fails(e)
    }
}

test_verify_one_file! {
    #[test] test_with2 code!{
        #[verus_spec(ret =>
            with
                Tracked(y): Tracked<&mut int>,
                Ghost(w): Ghost<u32>,
                ->  z: Ghost<u32>
            requires
                x < 100,
                *old(y) < 100,
            ensures
                *final(y) == x,
                ret == x,
                z@ == x,
        )]
        fn test_mut_tracked(x: u32) -> u32 {
            proof!{
                *y = x as int;
            }
            #[verus_spec(with |= Ghost(x))]
            x
        }

        #[verus_spec]
        fn test_cal_mut_tracked(x: u32) {
            proof_decl!{
                let ghost mut z = 0u32;
                let tracked mut y = 0;
            }
            if #[verus_spec(with Tracked(&mut y), Ghost(0) => Ghost(z))] test_mut_tracked(1) == 0 {
                proof!{
                    assert(z == 1);
                }
                return;
            }

            proof!{
                assert(y == 1);
            }
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] test_proof_with code!{
        #[verus_spec(ret =>
            with
                Tracked(y): Tracked<&mut int>,
                Ghost(w): Ghost<u32>,
                ->  z: Ghost<u32>
            requires
                x < 100,
                *old(y) < 100,
            ensures
                *final(y) == x,
                ret == x,
                z@ == x,
        )]
        fn test_mut_tracked(x: u32) -> u32 {
            proof!{
                *y = x as int;
            }
            proof_with!{|= Ghost(x)}
            x
        }

        #[verus_spec]
        fn test_cal_mut_tracked(x: u32) {
            proof_decl!{
                let ghost mut z = 0u32;
                let tracked mut y = 0;
            }
            if {
                proof_with!{Tracked(&mut y), Ghost(0) => Ghost(z)} test_mut_tracked(1)
            } == 0 {
                proof!{
                    assert(z == 1);
                }
                return;
            }

            proof!{
                assert(y == 1);
            }
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] test_proof_with_try code!{
        use vstd::prelude::*;
        #[verus_spec(
            with Tracked(y): Tracked<&mut u32>
        )]
        fn f() -> Result<(), ()> {
            Ok(())
        }

        #[verus_spec(
            with Tracked(y): Tracked<&mut u32>
        )]
        fn test_try_call() -> Result<(), ()> {
            proof_with!{Tracked(y)}
            let _ = f()?;
            Ok(())
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] test_proof_with_callee_accepted code!{
        use vstd::prelude::*;

        #[verus_spec(r => with Ghost(g): Ghost<u8> ensures r == x)]
        pub fn f(x: u8) -> u8 { x }

        pub mod m {
            use vstd::prelude::*;
            #[verus_spec(r => with Ghost(g): Ghost<u8> ensures r == x)]
            pub fn h(x: u8) -> u8 { x }
        }

        #[verus_spec(r => with Ghost(g): Ghost<u8> ensures r.is_none())]
        pub fn none<T>() -> Option<T> { None }

        #[verus_spec(r => with Ghost(g): Ghost<u8>)]
        pub fn mk<T: Copy>(x: T) -> T { x }

        #[verus_spec(r => with Ghost(g): Ghost<u8>)]
        pub fn run<F: Fn(u8) -> u8>(cl: F) -> u8 { 0 }

        #[verus_spec(r =>
            with Ghost(g): Ghost<u8> -> out: (Ghost<u8>, Ghost<u8>)
            ensures r == x, out.0@ == g
        )]
        pub fn two(x: u8) -> u8 { proof_with!{|= (Ghost(g), Ghost(g))} x }

        #[verus_verify]
        pub trait Tr {
            #[verus_spec(r => with Ghost(g): Ghost<u8> ensures r == 1)]
            fn t(&self) -> u8 { 1 }
        }

        #[verus_verify]
        pub struct A;

        #[verus_verify]
        impl Tr for A {}

        #[verus_spec]
        pub fn call(a: A) {
            proof_with!{Ghost(0u8)}
            let x = m::h(1);
            // generic argument inferred from the expected type
            let n: Option<u32> = {
                proof_with!{Ghost(0u8)}
                none()
            };
            // exec result that is itself a tuple
            let p: (u8, u16) = {
                proof_with!{Ghost(0u8)}
                mk((1, 2))
            };
            // closures in the arguments
            proof_with!{Ghost(0u8)}
            let q = run(|x: u8| { let k = |y: u8| y; k(x) });
            // nested proof_with!
            proof_with!{Ghost(0u8)}
            let r = f({ proof_with!{Ghost(1u8)} f(2) });
            // ghost outputs bound and ignored
            proof_with!{Ghost(5u8) => (Ghost(o1), Ghost(o2))}
            let s = two(9);
            proof_with!{Ghost(5u8)}
            two(9);
            // trait default method
            proof_with!{Ghost(0u8)}
            let t = a.t();
            proof!{ assert(x == 1 && n.is_none() && r == 2 && s == 9 && o1 == 5 && t == 1); }
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] test_proof_with_callee_shadowed_by_local_fn code!{
        use vstd::prelude::*;

        #[verus_spec(r =>
            with Ghost(g): Ghost<u8>
            ensures r == 1
        )]
        pub fn f(x: u8) -> u8 { 1 }

        #[verus_spec(r => ensures r == 1)]
        pub fn call() -> u8 {
            // The compiled call `f(7)` resolves to this `f`, but `_VERUS_VERIFIED_f` does not.
            #[verus_spec(r => ensures r == 0)]
            fn f(x: u8) -> u8 { 0 }

            proof_with!{Ghost(0u8)}
            f(7)
        }
    } => Err(err) => assert_vir_error_msg(err, "in the compiled program, `f` here resolves to `call::f`, not to `f` (declared with `#[verus_spec(with ...)]`)")
}

// Const evaluation runs the verified calls in unverified bodies too, so their pairs are checked
test_verify_one_file! {
    #[test] test_proof_with_callee_shadowed_by_local_fn_in_external_function code!{
        use vstd::prelude::*;

        #[verus_spec(r =>
            with Ghost(g): Ghost<u8>
            ensures r == 1
        )]
        pub const fn f(x: u8) -> u8 { 1 }

        #[verus_verify(external)]
        pub const fn call() -> u8 {
            const fn f(x: u8) -> u8 { 0 }

            proof_with!{Ghost(0u8)}
            f(7)
        }
    } => Err(err) => assert_vir_error_msg(err, "in the compiled program, `f` here resolves to `call::f`, not to `f` (declared with `#[verus_spec(with ...)]`)")
}

test_verify_one_file_with_options! {
    #[test] test_proof_with_callee_incremental ["--incremental"] => code!{
        // With incremental compilation, rustc sets the parent of item spans,
        // so the spans of `f` and `_VERUS_VERIFIED_f` differ in their parent field
        #[verus_verify]
        struct S { x: u64 }

        #[verus_verify]
        impl S {
            #[verus_spec(
                with Tracked(perm): Tracked<&mut u64>
                requires old(self).x < 10,
            )]
            fn write(&mut self, v: u64) {
                self.x = 1;
            }

            #[verus_spec(
                with Tracked(perm): Tracked<&mut u64>
                requires old(self).x < 10,
            )]
            fn caller(&mut self) {
                proof_with!(Tracked(perm));
                self.write(3);
            }
        }

        #[verus_spec(r =>
            with Ghost(g): Ghost<u8>
            ensures r == 1
        )]
        pub fn f(x: u8) -> u8 { 1 }

        #[verus_spec(r => ensures r == 1)]
        pub fn call() -> u8 {
            proof_with!{Ghost(0u8)}
            f(7)
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] test_proof_with_callee_ghost_arg_fixes_generic code!{
        use vstd::prelude::*;

        verus! {
        pub trait Tr { spec fn sv() -> u8; fn v() -> (r: u8) ensures r == Self::sv(); }
        impl Tr for u64 { open spec fn sv() -> u8 { 1 } fn v() -> u8 { 1 } }
        impl Tr for i32 { open spec fn sv() -> u8 { 0 } fn v() -> u8 { 0 } }
        }

        #[verus_spec(r =>
            with Ghost(g): Ghost<T>
            ensures r == T::sv()
        )]
        pub fn h<T: Tr>(x: T) -> u8 { T::v() }

        #[verus_spec(r => ensures r == 1)]
        pub fn call() -> u8 {
            // the verified call infers T = u64 from the ghost argument,
            // the compiled call `h(3)` infers T = i32
            proof_with!{Ghost(5u64)}
            h(3)
        }
        // (ghost code is type-checked after non-ghost code, so the ghost argument
        // doesn't determine T)
    } => Err(err) => assert_rust_error_msg(err, "mismatched types")
}

test_verify_one_file! {
    #[test] test_proof_with_trait_default_method_overridden code!{
        use vstd::prelude::*;

        #[verus_verify]
        pub trait Tr {
            #[verus_spec(r =>
                with Ghost(g): Ghost<u8>
                ensures r == 1
            )]
            fn f(&self) -> u8 { 1 }
        }

        #[verus_verify]
        pub struct A;

        #[verus_verify]
        impl Tr for A {
            // `f` is called by the compiled program, `_VERUS_VERIFIED_f` by the verified one
            fn f(&self) -> u8 { 0 }
        }

        #[verus_spec(r => ensures r == 1)]
        pub fn call<X: Tr>(a: X) -> u8 {
            proof_with!{Ghost(0u8)}
            a.f()
        }
    } => Err(err) => assert_vir_error_msg(err, "cannot override `Tr::f`: a trait method declared with `#[verus_spec(with ...)]` cannot be overridden")
}

test_verify_one_file! {
    #[test] test_proof_with_callee_handwritten_extra_stmt code!{
        use vstd::prelude::*;

        #[verus_spec(r =>
            with -> out: Ghost<u8>
            ensures r == 1
        )]
        pub fn g(x: u8) -> u8 { proof_with!{|= Ghost(0u8)} 1 }

        #[verus_spec(r => ensures r == 0)]
        pub fn other(x: u8) -> u8 { 0 }

        #[verus_spec]
        pub fn call() {
            let r = verus_builtin::proof_with_callee(
                { let (tmp, o) = _VERUS_VERIFIED_g(7); other(1); tmp },
                g(7),
            );
        }
    } => Err(err) => assert_vir_error_msg(err, "ill-formed `proof_with!` call")
}

test_verify_one_file! {
    #[test] test_proof_with_ghost_output_sealed code!{
        use vstd::prelude::*;

        pub struct S;
        impl verus_builtin::ProofWithGhostOutput for S {}
    } => Err(err) => assert_rust_error_msg(err, "the trait bound `S: verus_builtin::proof_with_sealed::SealedOutput` is not satisfied")
}

test_verify_one_file! {
    #[test] test_proof_with_err code!{
        #[verus_spec]
        fn test_mut_tracked(x: u32) -> u32 {
            proof_declare!{
                let ghost y = x;
            }
            proof_with!{Ghost(y)}
            x
        }
    } => Err(e) => assert_any_vir_error_msg(e, "with ghost inputs/outputs cannot be applied to a non-call expression")
}

const WITH_INPUT_FNS: &str = code_str! {
    use vstd::prelude::*;

    verus! {
    pub fn set(c: &mut u32) -> (g: Ghost<u8>)
        ensures *final(c) == 5
    {
        *c = 5;
        Ghost(7)
    }

    pub struct W {
        pub g: Ghost<u8>,
    }

    pub struct D {
        pub w: W,
    }

    impl core::ops::Deref for D {
        type Target = W;

        fn deref(&self) -> (r: &W)
            ensures r == &self.w
        {
            &self.w
        }
    }
    }

    #[verus_spec(r => with Ghost(g): Ghost<u8> ensures r == x)]
    pub fn f(x: u32) -> u32 {
        x
    }

    #[verus_verify]
    impl W {
        #[verus_spec(r => with Ghost(a): Ghost<u8>, Ghost(b): Ghost<u8> ensures r == x)]
        pub fn m(&self, x: u32) -> u32 {
            x
        }
    }
};

const WITH_INPUT_ERROR: &str = "a `with` input or follow must not run exec code";

test_verify_one_file! {
    #[test] test_with_inputs_that_run_exec_code_rejected WITH_INPUT_FNS.to_string() + code_str! {
        // The binary never runs `set`, so the postcondition would not hold at run time
        #[verus_spec(r => ensures r == 5)]
        pub fn exec_call() -> u32 {
            let mut c: u32 = 0;
            proof_with!{set(&mut c)}
            f(1);
            c
        }

        // `Deref::deref` runs for the field access
        #[verus_spec]
        pub fn implicit_deref(d: D) {
            proof_with!{d.g}
            f(2);
        }

        #[verus_spec]
        pub fn explicit_deref_in_second_input(w: W, d: D) {
            proof_with!{Ghost(7u8), (*d).g}
            w.m(3);
        }

        verus! {
        #[verifier::exec_allows_no_decreases_clause]
        pub fn diverge() -> (g: Ghost<u8>)
            ensures false
        {
            loop {}
        }
        }

        // The binary never runs `diverge`, so `false` would hold only in verification
        #[verus_spec(r => with -> z: Ghost<u8> ensures r == 5)]
        pub fn exec_follow() -> u32 {
            proof_with!{|= diverge()}
            0
        }
    } => Err(err) => assert_vir_error_msgs(err, &[WITH_INPUT_ERROR; 4])
}

test_verify_one_file! {
    #[test] test_with_inputs_without_exec_code_accepted WITH_INPUT_FNS.to_string() + code_str! {
        #[verus_spec(r => ensures r == 5)]
        pub fn exec_value_computed_before_the_call() -> u32 {
            let mut c: u32 = 0;
            let g = set(&mut c);
            proof_with!{g}
            f(1);
            c
        }

        verus! {
        pub struct Witness(pub Tracked<u8>, pub i8);

        proof fn inspect(tracked witnesses: &[Witness; 2]) {}
        }

        // The borrowed follow lives as long as `observation`, as in any `let` initializer
        #[verus_spec]
        pub fn borrowed_follow(x: u8, left: Tracked<u8>, right: Tracked<u8>) {
            proof_with!{|= &[Witness(left, -1), Witness(right, 1)]}
            let observation = x;
            proof!{ inspect(observation.1); }
        }

        #[verus_verify(external_body)]
        #[verus_spec]
        pub fn unverified() -> u32 {
            proof_with!{Ghost::assume_new()}
            f(2)
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] test_dual_spec code!{
        #[verus_verify(dual_spec(spec_f))]
        #[verus_spec(
            requires
                x < 100,
                y < 100,
            returns f(x, y)
        )]
        fn f(x: u32, y: u32) -> u32 {
            proof!{
                assert(true);
            }
            {
                proof!{assert(true);}
                x + y
            }
        }

        #[verus_verify(dual_spec)]
        #[verus_spec(
            requires
                x < 100,
            returns
                f2(x),
        )]
        pub fn f2(x: u32) -> u32 {
            f(x, 1)
        }

        #[verus_verify]
        struct S;

        impl S {
            #[verus_verify(dual_spec)]
            #[verus_spec(
                returns
                    self.foo(x),
            )]
            fn foo(&self, x: u32) -> u32 {
                x
            }
        }

        verus!{
        proof fn lemma_f(x: u32, y: u32)
        requires
            x < 100,
        ensures
            y == 1 ==> f(x, y) == f2(x),
            f(x, y) == spec_f(x, y),
            f2(x) == __VERUS_SPEC_f2(x),
            f(x, y) == (x + y) as u32,
            __VERUS_SPEC_f2(x) == x + 1,
        {}

        mod inner {
            use super::*;
            proof fn lemma_f(x: u32)
            requires
                x < 100,
            ensures
                f2(x) == __VERUS_SPEC_f2(x),
                __VERUS_SPEC_f2(x) == (x + 1),
            {}
        }
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] test_dual_spec_open code!{
        mod m {
            use super::*;
            #[verus_verify(dual_spec, open)]
            #[verus_spec(returns f(x))]
            pub fn f(x: u32) -> u32 {
                x / 2
            }
        }

        verus!{
        proof fn lemma_f(x: u32)
            ensures crate::m::f(x) == x / 2,
        {}
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] test_dual_spec_closed code!{
        mod m {
            use super::*;
            #[verus_verify(dual_spec, closed)]
            #[verus_spec(returns f(x))]
            pub fn f(x: u32) -> u32 {
                x / 2
            }
        }

        verus!{
        proof fn lemma_f(x: u32)
            ensures crate::m::f(x) == x / 2,
        {}
        }
    } => Err(e) => assert_vir_error_msg(e, "postcondition not satisfied")
}

test_verify_one_file! {
    #[test] test_dual_spec_opaque code!{
        #[verus_verify(dual_spec(f_spec), open, opaque)]
        #[verus_spec(returns f(x))]
        pub fn f(x: u32) -> u32 {
            proof!{ reveal(f_spec); }
            x / 2
        }

        verus!{
        proof fn lemma_f(x: u32)
            ensures f(x) == x / 2,
        {
            reveal(f_spec);
        }
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] test_dual_spec_opaque_not_revealed code!{
        #[verus_verify(dual_spec, open, opaque)]
        #[verus_spec(returns f(x))]
        pub fn f(x: u32) -> u32 {
            proof!{ reveal(__VERUS_SPEC_f); }
            x / 2
        }

        verus!{
        proof fn lemma_f(x: u32)
            ensures f(x) == x / 2,
        {}
        }
    } => Err(e) => assert_vir_error_msg(e, "postcondition not satisfied")
}

test_verify_one_file! {
    #[test] test_dual_spec_open_not_pub code!{
        #[verus_verify(dual_spec, open)]
        #[verus_spec(returns f(x))]
        fn f(x: u32) -> u32 {
            x / 2
        }
    } => Err(e) => assert_vir_error_msg(e, "function is marked `open` but not marked `pub`")
}

test_verify_one_file! {
    #[test] test_publish_without_dual_spec code!{
        #[verus_verify(open)]
        pub fn f(x: u32) -> u32 {
            x / 2
        }
    } => Err(e) => assert_vir_error_msg(e, "publish modifiers in #[verus_verify(...)] require `dual_spec`")
}

test_verify_one_file! {
    #[test] test_dual_spec_unsupported_body code!{
        #[verus_verify(dual_spec(spec_f))]
        #[verus_spec(
            requires
                *x < 100,
                y < 100,
            returns
                f(x, y),
        )]
        fn f(x: &mut u32, y: u32) -> u32 {
            *x = *x + y;
            *x
        }
    } => Err(e) => assert_vir_error_msg(e, "`when_used_as_spec` not supported for function with a mutable reference parameter")
}

test_verify_one_file! {
    #[test] test_dual_spec_unsupported_trait code!{
        trait X {
            fn f(&self) -> u32;
        }

        impl X for u32 {
            #[verus_verify(dual_spec(spec_f))]
            #[verus_spec(
                ensures
                    self.spec_f(),
            )]
            fn f(&self) -> u32{
                *self
            }
        }

    } => Err(e) => assert_rust_error_msg(e, "method `spec_f` is not a member of trait `X`")
}

test_verify_one_file! {
    #[test] test_proof_decl_via_macro code!{
        macro_rules! inline_proof {
            ($val: expr => $x: ident, $y: ident) => {
                proof_decl!{
                    let tracked $x: int = $val;
                    let ghost $y: int = $val;
                    assert($x == $y);
                }
             }
        }

        #[verus_spec]
        fn test_inline_proof_via_macro() {
            inline_proof!(0 => x, y);
            proof!{
                assert(x == 0);
                assert(y == 0);
            }
        }

    } => Ok(())
}

test_verify_one_file! {
    #[test] basic_test code! {
        use vstd::prelude::*;

        fn testfn() {

            let f =
            #[verus_spec(z: u64 =>
                requires y == 2
                ensures z == 2
            )]
            |y: u64| { y };

            proof!{
                assert(f.requires((2,)));
                assert(!f.ensures((2,),3));
            }

            let t = f(2);
            proof!{
                assert(t == 2);
            }
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] test_no_ret_fails code! {
        use vstd::prelude::*;

        fn testfn() {

            let f =
            #[verus_spec(
                requires y == 2
            )]
            |y: u64| {  };
        }
    } => Err(e) => assert_any_vir_error_msg(e, "Closure must have a return type")
}

test_verify_one_file! {
    #[test] test_no_ret_ok code! {
        use vstd::prelude::*;

        fn testfn() {

            let f1 =
            #[verus_spec(
                requires y == 2
            )]
            |y: u64| -> () {  };

            let f2 =
            #[verus_spec(ret: () =>
                requires y == 2
            )]
            |y: u64| {  };
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] test_closure_ret_type_not_used_for_exec_inference code! {
        use vstd::prelude::*;

        // The `r: u8` annotation must not fix the type of `255`,
        // since the compiled program erases the annotation (where `255` becomes i32).
        #[verus_spec(r => ensures r == 0)]
        fn f() -> u64 {
            let c = #[verus_spec(r: u8 => ensures r == 255u8)]
            || 255;
            let v = c();
            proof!{ assert(!v == 0) by (bit_vector) requires v == 255u8; }
            (!v) as u64
        }
    } => Err(e) => assert_vir_error_msg(e, "should match the actual closure return type (`ensures` clause type: `u8`, closure return type: `i32`)")
}

test_verify_one_file! {
    #[test] test_closure_ret_type_annotations_ok code! {
        use vstd::prelude::*;

        #[verus_spec(r => ensures r == 255)]
        fn typed_ok() -> u8 {
            let c = #[verus_spec(r: u8 => ensures r == 255u8)]
            || 255u8;
            c()
        }

        #[verus_spec(r => ensures r == 7)]
        fn existing_ret() -> u8 {
            let c = #[verus_spec(r => ensures r == 7u8)]
            || -> u8 { 7 };
            c()
        }

        #[verus_spec(r => ensures r == 7)]
        fn existing_ret_and_typed() -> u8 {
            let c = #[verus_spec(r: u8 => ensures r == 7u8)]
            || -> u8 { 7 };
            c()
        }

        #[verus_spec(r => ensures r == 3)]
        fn with_arg() -> u8 {
            let c = #[verus_spec(r: u8 => requires x < 100, ensures r == x + 1)]
            |x: u8| x + 1;
            c(2)
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] test_const_fn_eval_via_proxy code!{
        use vstd::prelude::*;
        #[verus_spec(ret =>
            ensures ret == x
        )]
        #[allow(unused_variables)]
        pub const fn const_fn(x: u64) -> u64 {
            proof!{
                assert(true);
            }
            {
                proof!{assert(true);}
            }
            x
        }

        pub const X: u64 = const_fn(1);
    } => Ok(())
}

test_verify_one_file! {
    #[test] test_const_fn_with_verus_spec_and_then_verus_verify code!{
        use vstd::prelude::*;
        #[verus_spec(ret =>
            ensures ret == x
        )]
        #[verus_verify(rlimit(1))]
        pub const fn const_fn(x: u64) -> u64 {
            proof!{
                assert(true);
            }
            {
                proof!{assert(true);}
            }
            x
        }
    } => Err(e) => assert_any_vir_error_msg(e, "#[verus_verify] attributes should be applied before #[verus_spec].")
}

test_verify_one_file! {
    /// A bad style to mix verus and verus_spec
    /// This is not recommanded, but we allow it for this test
    /// to avoid confusing error messages.
    /// But we will raise a warning message saying #[verus_spec] is used inside verus!
    #[test] test_const_fn_inside_verus_macro_with_warning code!{
        use vstd::prelude::*;
        verus!{
        #[verus_spec(ensures false)]
        pub const fn const_fn(x: u64) -> u64
        {
            x
        }

        #[verus_spec]
        const C: u8 = 8;
        }
    } => Err(e) => assert!(e.warnings.iter().any(|x| x.message.contains("#[verus_spec] is likely used inside a verus! block.")))
}

test_verify_one_file! {
    #[test] test_duplicated_verus_spec code!{
        use vstd::prelude::*;
        verus!{
        #[verus_spec(ret =>
            ensures ret == x
        )]
        #[verus_spec]
        pub fn const_fn(x: u64) -> u64
        {
            x
        }
        }
    } => Err(e) => assert_any_vir_error_msg(e, "Multiple #[verus_spec] attributes are not allowed.")
}

test_verify_one_file! {
    #[test] test_const_fn_with_ghost code!{
        use vstd::prelude::*;
        #[verus_spec(ret =>
            with Ghost(g): Ghost<u64>
        )]
        #[allow(unused_variables)]
        pub const fn const_fn(x: u64) -> u64 {
            proof!{
                assert(true);
            }
            {
                proof!{assert(true);}
            }
            x
        }

        #[verus_spec(
            with Ghost(g): Ghost<u64>
        )]
        pub const fn call_const_fn(x: u64) -> u64 {
            proof_with!{Ghost(g)}
            const_fn(x)
        }


        // external call to const_fn does not need ghost var.
        pub const X: u64 = const_fn(1);
    } => Ok(())
}

test_verify_one_file! {
    #[test] test_const_fn_with_ghost_direct_call code!{
        use vstd::prelude::*;
        #[verus_spec(with Ghost(g): Ghost<u8>)]
        pub const fn f(x: u8) -> u8 { x }

        #[verus_spec]
        pub fn direct() {
            let _r = f(3); // FAILS
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test] test_proof_with_callee_in_const_fn_compiled_typing code!{
        use vstd::prelude::*;
        // The proof block would make `v: u8` in `_VERUS_VERIFIED_f`, but `v: i32` in the compiled `f`
        // (this is prevented by type-checking ghost code after non-ghost code)
        #[verus_spec(r => with Ghost(g): Ghost<u8>)]
        pub const fn f() -> usize {
            let v = 0;
            proof!{
                let x: i32 = v;
                let _y: u8 = g@; // The executable copy must erase this ghost input reference
            }
            if !v > 0 { 1 } else { 2 }
        }

        #[verus_spec]
        pub const fn g() -> usize {
            proof_with!{Ghost(0u8)}
            f()
        }

        #[verus_spec(ensures true)]
        pub const K: usize = g();

        // Const evaluation of `K` runs the compiled `f`, which returns 2
        #[verus_spec(r => ensures r == 2)]
        pub fn check() -> usize {
            let a = [0u8; K];
            a.len()
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] test_verus_spec_closure_in_with_const_fn_const_evaluation code!{
        use vstd::prelude::*;
        #[verus_spec(r => with Ghost(g): Ghost<u8>)]
        pub const fn h() -> usize {
            let w = 1u64;
            let _c = #[verus_spec(result: u64 => ensures result == w)] move || w;
            core::mem::size_of_val(&w)
        }

        #[verus_spec]
        pub const fn call_h() -> usize {
            proof_with!{Ghost(0u8)}
            h()
        }

        #[verus_spec(ensures true)]
        pub const W: usize = call_h();

        const _: () = assert!(W == 8);
    } => Ok(())
}

test_verify_crates! {
    #[test] test_proof_with_callee_in_const_fn_ghost_outputs_cross_crate [
        "a" => code! {
            use vstd::prelude::*;

            #[verus_spec(r =>
                with Ghost(g): Ghost<u8> -> out: (Ghost<u8>, Ghost<u8>)
                ensures r == 2, out.0@ == g, out.1@ == g
            )]
            pub const fn f() -> usize {
                proof_with!{|= (Ghost(g), Ghost(g))}
                2
            }
        },
        "b" => code! {
            use vstd::prelude::*;

            #[verus_spec(r => ensures r == 2)]
            pub const fn g() -> usize {
                // Ignoring outputs exercises erasure of the tuple returned by the verified call
                { proof_with!{Ghost(0u8)} a::f(); }
                proof_with!{Ghost(5u8) => (Ghost(o1), Ghost(o2))}
                let r = a::f();
                proof!{ assert(o1 == 5 && o2 == 5); }
                r
            }

            #[verus_spec(ensures true)]
            pub const K: usize = g();

            #[verus_spec(r => ensures r == 2)]
            pub fn check() -> usize {
                let a = [0u8; K];
                a.len()
            }
        },
    ] => Ok(())
}

// Check const drop glue without the test prelude's const_destruct feature.
test_verify_one_file_with_options! {
    #[test] const_fn_with_an_output_whose_value_has_drop_glue ["--compile", "no-auto-import-verus_builtin"] => code! {
        #![feature(proc_macro_hygiene)]
        use vstd::prelude::*;

        #[verus_spec(r => with Ghost(g): Ghost<u8> -> out: (Ghost<u8>, Ghost<u8>))]
        pub const fn make_vec() -> Vec<u8> {
            proof_with!{|= (Ghost(g), Ghost(g))}
            Vec::new()
        }

        #[verus_spec]
        pub const fn bound() -> Vec<u8> {
            proof_with!{Ghost(1u8) => (Ghost(a), Ghost(b))}
            let v = make_vec();
            v
        }

        #[verus_spec]
        pub const fn discarded() -> Vec<u8> {
            proof_with!{Ghost(1u8) => _}
            make_vec()
        }

        pub const BOUND: Vec<u8> = bound();
        pub const DISCARDED: Vec<u8> = discarded();
    } => Ok(())
}

// A `proof_with!` call that a macro puts in an argument of another `proof_with!` call is checked
// inside the outer call as written (`proof_with_callee`'s second argument).
test_verify_one_file! {
    #[test] test_proof_with_callee_from_a_macro_in_an_argument code!{
        use vstd::prelude::*;

        #[verus_spec(r => with Ghost(tag): Ghost<u8> ensures r == x)]
        pub fn tagged(x: u8) -> u8 { x }

        macro_rules! inner {
            ($x:expr) => {{
                #[verus_spec(with Ghost(1u8))]
                tagged($x)
            }};
        }

        #[verus_spec(r => ensures r == x)]
        pub fn caller(x: u8) -> u8 {
            proof_with! { Ghost(2u8) }
            tagged(inner!(x))
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] test_impl_method code!{
        use vstd::prelude::*;

        pub struct Foo;

        #[verus_verify]
        impl Foo {
            #[verus_spec(ret =>
                with
                    Tracked(c): Tracked<&mut ()>
                requires
                    true,
                ensures
                    ret == 1,
            )]
            fn test(a: u64, b: u64) -> u64 {
                1
            }
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] test_no_verus_verify_attribute_on_impl_block_fails code!{
        use vstd::prelude::*;

        pub struct Foo;

        impl Foo {
            #[verus_verify]
            #[verus_spec(ret =>
                with
                    Tracked(c): Tracked<&mut ()>
                requires
                    true,
                ensures
                    ret == 1,
            )]
            fn test(a: u64, b: u64) -> u64 {
                1
            }
        }
    } => Err(_) => {}
}

test_verify_one_file! {
    #[test] test_unverified_in_impl code!{
        use vstd::prelude::*;

        pub struct X;

        #[verus_verify]
        impl X {
            fn unverified() {}
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] test_item_const_dual code!{
        use vstd::prelude::*;

        #[verus_spec]
        const CONST_ITEM: u64 = 42;

        #[verus_spec]
        fn test() {
            let v = CONST_ITEM;
            proof! {
                assert(v == 42);
                assert(CONST_ITEM == 42);
            }
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] test_item_const_error code!{
        use vstd::prelude::*;

        const CONST_ITEM: u64 = 42;

        #[verus_spec]
        fn test() {
            let v = CONST_ITEM;
            proof! {
                assert(v == 42);
            }
        }
    } => Err(e) => assert_any_vir_error_msg(e, "cannot use function `test_crate::CONST_ITEM` which is ignored")
}

test_verify_one_file! {
    #[test] test_item_const_ensures code!{
        use vstd::prelude::*;

        #[verus_spec(ret=>
            ensures ret == 42
        )]
        const fn const_item_fn() -> u64 {
            42
        }

        #[verus_spec(
            ensures CONST_ITEM == 42
        )]
        const CONST_ITEM: u64 = const_item_fn();

        #[verus_spec]
        fn test() {
            let v = CONST_ITEM;
            proof! {
                assert(v == 42);
            }
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] test_item_const_ensures_is_exec_mode code!{
        use vstd::prelude::*;

        #[verus_spec(ret=>
            ensures ret == 42
        )]
        const fn const_item_fn() -> u64 {
            42
        }

        #[verus_spec(
            ensures CONST_ITEM == 42
        )]
        const CONST_ITEM: u64 = const_item_fn();

        #[verus_spec]
        fn test() {
            proof! {
                assert(CONST_ITEM == 42);
            }
        }
    } => Err(e) => assert_any_vir_error_msg(e, "cannot read const with mode exec")
}

test_verify_one_file! {
    #[test] test_impl_item_const_dual code!{
        use vstd::prelude::*;

        struct X;

        #[verus_verify]
        impl X {
            const A: usize = 1;
            const B: usize = Self::A + 1;
            const C: usize = Self::B + 1;
        }

        #[verus_verify]
        trait HasValue {
            const VALUE: usize;
        }

        #[verus_verify]
        impl HasValue for u8 {
            const VALUE: usize = 3 + 4;
        }

         #[verus_spec(ensures true)]
        fn test() {
            let v = X::C;
            let trait_value = <u8 as HasValue>::VALUE;
            proof! {
                assert(v == 3);
                assert(X::A == 1);
                assert(X::B == 2);
                assert(X::C == 3);
                assert(trait_value == 7);
            }
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] test_impl_item_const_requires_erasure code!{
        use vstd::prelude::*;

        struct X;

        #[verus_verify]
        impl X {
            const A: usize = 1;
        }

        // This requires to use const_proxy in const.
        #[verus_verify]
        enum Y {
            A,
            B = (1 << X::A) - 1,
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] test_impl_item_const_use_unverified code!{
        use vstd::prelude::*;

        struct X;

        const fn const_fn() -> u64 {
            42
        }

        #[verus_verify]
        impl X {
            const CONST_ITEM: u64 = const_fn();
        }
    } => Err(e) => assert_any_vir_error_msg(e, "cannot use function `test_crate::const_fn` which is ignored")
}

test_verify_one_file! {
    #[test] test_impl_item_const_external code!{
        use vstd::prelude::*;

        struct X;

        const fn const_fn() -> u64 {
            42
        }

        #[verus_verify]
        impl X {
            #[verus_verify(external)]
            const CONST_ITEM: u64 = const_fn();
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] test_impl_item_const_ensures code!{
        use vstd::prelude::*;

        struct X;

        #[verus_spec(ret=>
            ensures ret == 42
        )]
        const fn const_fn() -> u64 {
            42
        }

        #[verus_verify]
        impl X {
            #[verus_spec(ensures Self::CONST_ITEM != 42)]
            const CONST_ITEM: u64 = const_fn();
        }
    } => Err(e) => assert_any_vir_error_msg(e, "postcondition not satisfied")
}

test_verify_one_file! {
    #[test] test_verus_spec_with_trailing_comma_simple code! {
        use vstd::prelude::*;

        #[verus_spec(ret =>
            with
                Tracked(y): Tracked<&mut u32>,
                Ghost(w): Ghost<u32>,
            requires
                x < 100,
            ensures
        )]
        fn foo(x: u32) -> u32 {
            (x + 1)
        }

        #[verus_spec(ret =>
            with
                Tracked(y): Tracked<&mut u32>,
            requires
                x < 100,
        )]
        fn bar(x: u32) -> u32 {
            (x + 1)
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] test_verus_spec_with_trailing_comma_complex code!{
        use vstd::prelude::*;

        #[verus_spec(ret =>
            with
                Tracked(y): Tracked<&mut u32>,
                Ghost(w): Ghost<u32>,
                    -> z: Ghost<u32>,
            requires
                x < 100,
            ensures
                ret == x + 1,
                z@ == x,
            )]
        fn foo(x: u32) -> u32 {
            proof_with!(|= Ghost(x));
            (x + 1)
        }

        #[verus_spec(ret =>
            with
                Tracked(y): Tracked<&mut u32>,
                Ghost(w): Ghost<u32>
                    -> z: Ghost<u32>,
            requires
                x < 100,
            ensures
                ret == x + 1,
                z@ == x,
        )]
        fn bar(x: u32) -> u32 {
            proof_with!(|= Ghost(x));
            (x + 1)
        }

        #[verus_spec(ret =>
            with
                Tracked(y): Tracked<&mut u32>,
                Ghost(w): Ghost<u32>,
                    -> z: Ghost<u32>
            requires
                x < 100,
            ensures
                ret == x + 1,
                z@ == x,
        )]
        fn baz(x: u32) -> u32 {
            proof_with!(|= Ghost(x));
            (x + 1)
        }

        #[verus_spec(ret =>
            with
                Tracked(y): Tracked<&mut u32>,
                Ghost(w): Ghost<u32>
                    -> z: Ghost<u32>
            requires
                x < 100,
            ensures
                ret == x + 1,
                z@ == x,
        )]
        fn qux(x: u32) -> u32 {
            proof_with!(|= Ghost(x));
            (x + 1)
        }
    } => Ok(())
}

test_verify_one_file! {
    // Several extra outputs make the function return the tuple `(ret, (y, z))`,
    // which the tuple a `|=` clause supplies and the tuple pattern a `=>`
    // clause binds match directly.
    #[test] test_verus_spec_with_multiple_extra_outputs code!{
        use vstd::prelude::*;

        #[verus_spec(ret =>
            with -> y: Ghost<u8>, z: Ghost<u32>
            ensures ret == 1u64, y@ == 3u8, z@ == 2u32,
        )]
        fn test() -> u64 {
            proof_with!{|= (Ghost(3u8), Ghost(2u32))}
            1
        }

        #[verus_spec]
        fn call_test() {
            proof_with!{=> (Ghost(y), Ghost(z))}
            let r = test();
            proof!{
                assert(r == 1);
                assert(y == 3);
                assert(z == 2);
            }
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] test_verus_verify_external_type_specification code!{
        #[verus_verify(external)]
        struct MyExtStruct<T> { t: T }

        #[verus_verify(external_type_specification)]
        struct ExMyExtStruct<U>(MyExtStruct<U>);

        verus! {
        fn test_ext_type_spec() {
            let s = MyExtStruct::<u64> { t: 5 };
            assert(s.t == 5);
        }
        } // verus!
    } => Ok(())
}

test_verify_one_file! {
    #[test] test_verus_verify_ext_equal code!{
        #[verus_verify(ext_equal)]
        struct MyStruct {
            x: u32,
            y: u64
        }

        verus! {
        fn test_ext_equal(s1: MyStruct, s2: MyStruct)
            requires
                s1.x == s2.x,
                s1.y == s2.y,
            ensures
                s1 == s2,
        {
            assert(s1 =~= s2);
        }
        } // verus!
    } => Ok(())
}

test_verify_one_file! {
    #[test] test_verus_verify_reject_recursive_types code!{
        #[verus_verify(reject_recursive_types(T))]
        enum X<T> {
            ZZ(T),
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] test_verus_verify_external_type_spec_with_reject_recursive code!{
        #[verus_verify(external)]
        struct MyExtBody<T> { t: T }

        #[verus_verify(external_type_specification, external_body, reject_recursive_types(U))]
        struct ExMyExtBody<U>(MyExtBody<U>);
    } => Ok(())
}

test_verify_one_file! {
    // Check that a postcondition failure in #[verus_spec] points at the specific
    // failing ensures clause, not at the `ensures` keyword.
    #[test] test_verus_spec_ensures_span_on_failure code!{
        #[verus_spec(ret =>
            ensures
                ret > 0,
                ret < 0, // FAILS
        )]
        fn returns_one() -> i8 {
            1
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test] test_erase_unverified_code code!{
        use vstd::prelude::*;
        #[verus_spec(
            with Tracked(x): Tracked<()>,
            ensures true,
        )]
        fn foo() {
            proof!{
                let abcd = Tracked(x);
                let y = x;
            }
            #[cfg_attr(not(customized_cfg), verus_spec(
                invariant x == (),
            ))]
            for i in 0..10 {
            }
        }
    } => Ok(())
}

// A user's macro can refer to ghost inputs and locals in the executable copy.
#[test]
fn test_unverified_callers_run_the_executable_code() {
    let stdout = verify_compile_and_run(
        code_str! {
            use vstd::prelude::*;

            verus! {
            pub proof fn lemma_le(a: int, b: int) requires a <= b ensures a <= b {}
            }

            macro_rules! check_le {
                ($a:expr, $b:ident) => { proof_decl! { lemma_le($a, $b); } };
            }

            #[verus_spec(r => with Ghost(bound): Ghost<int>, Tracked(t): Tracked<&mut int>
                -> out: Ghost<int>
                requires x as int <= bound, bound < 10)]
            pub fn checked(x: u32) -> u32 {
                proof_decl! { let ghost twice_bound: int = 2 * bound; }
                check_le!(x as int, bound);
                check_le!(x as int, twice_bound);
                proof! { *t = *t + 1; }
                proof_with! { |= Ghost(twice_bound) }
                x
            }

            #[verifier::external]
            fn main() {
                println!("{}", checked(5));
            }
        },
        &[],
    );
    assert_eq!(stdout, "5\n");
}

test_verify_one_file! {
    #[test] test_unverified_copy_passes_on_an_unwrapped_input code!{
        use vstd::prelude::*;

        #[verus_spec(r => with tag: Ghost<u8> ensures r == x)]
        fn inner(x: u8) -> u8 { x }

        #[deny(unused_variables)]
        #[verus_spec(r =>
            with tag: Ghost<u8>, Ghost(g): Ghost<u8>, Tracked(t): Tracked<u8>
            requires g == 1,
            ensures r == x
        )]
        fn outer(x: u8) -> u8 {
            proof_with!{ tag }
            inner(x)
        }

        #[verus_spec(with n: u8)]
        fn plain_input(x: u8) {}

        // The copy leaves out a follow, also under a path to the attribute
        #[verus_spec(r => with -> out: Ghost<u8>)]
        fn output(x: u8) -> u8 {
            #[vstd::prelude::verus_spec(with |= Ghost(x))]
            x
        }
    } => Ok(())
}

// test forloop without verus_spec invariant, which should be allowed with exec_allows_no_decreases_clause
test_verify_one_file! {
    #[test] test_for_loop_without_loop_spec code!{
        use vstd::prelude::*;
        #[verus_spec]
        fn test_for_loop()
        {
            for i in 0..10
            {
            }
        }
    } => Ok(())
}

// test forloop without verus_spec on either function or loop
test_verify_one_file! {
    #[test] test_verus_verify_on_func_for_loop code!{
        use vstd::prelude::*;
        #[verus_verify]
        fn test_for_loop()
        {
            for i in 0..10
            {
            }
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] test_skip_desugar_loop_with_external_body code!{
        #[verus_verify]
        struct A;

        impl Iterator for A {
            type Item = u32;
            fn next(&mut self) -> Option<Self::Item> {
                None
            }
        }

        #[verus_verify(external_body)]
        #[verus_spec(ensures false)]
        fn test_for_loop()
        {
            fn child() {
                for _ in 0..1 {}
            }
            const C: fn() = || {
                for _ in 0..1 {}
            };
            static S: fn() = || {
                for _ in 0..1 {}
            };

            let a = A;
            for i in a
            {
            }
            child();
            C();
            S();
        }

        #[verus_spec]
        fn checked_parent() {
            struct Local;

            #[verifier::external]
            impl Local {
                fn ignored() {
                    for _ in 0..1 {}
                }
            }

            impl Local {
                #[verus_spec(r => ensures r == 7)]
                fn seven() -> u64 {
                    7
                }
            }

            let seven = Local::seven();
            proof! {
                assert(seven == 7);
            }
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] test_proof_with_struct code!{
        use vstd::prelude::*;
        use vstd::raw_ptr::PointsToRaw;

        #[verus_verify]
        pub struct STest {
            pub u: u32,
            #[cfg(verus_keep_ghost_body)]
            pub p: Tracked<PointsToRaw>,
        }

        // Test with trailing comma in struct literal
        #[verus_spec(result =>
            with
                Tracked(p): Tracked<PointsToRaw>,
            ensures
                result.u == u,
        )]
        pub fn make_s_test_trailing(u: u32) -> STest
        {
            proof_with!{ p: Tracked(p) }
            STest {
                u,
            }
        }

        // Test without trailing comma in struct literal
        #[verus_spec(result =>
            with
                Tracked(p): Tracked<PointsToRaw>,
            ensures
                result.u == u,
        )]
        pub fn make_s_test_no_trailing(u: u32) -> STest
        {
            proof_with!{ p: Tracked(p) }
            STest { u }
        }

        // Test with let binding
        #[verus_spec(result =>
            with
                Tracked(p): Tracked<PointsToRaw>,
            ensures
                result.u == u,
        )]
        pub fn make_s_test_let(u: u32) -> STest
        {
            proof_with!{ p: Tracked(p) }
            let s = STest { u };
            s
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] test_proof_with_struct_and_follows code!{
        use vstd::prelude::*;

        #[verus_verify]
        pub struct TestStruct {
            pub x: u32,
            #[cfg(verus_keep_ghost_body)]
            pub y: Ghost<int>,
        }

        // Test combined struct fields and |= follow output in a single proof_with!
        #[verus_spec(s =>
            with
                -> g: Ghost<int>
            requires
                x < u32::MAX,
            ensures
                s.x == x + 1,
                s.y == 2 * s.x,
                g == 3 * x,
        )]
        fn make_struct_with_follows(x: u32) -> TestStruct
        {
            proof_decl! {
                let ghost g = 3 * x;
            }
            proof_with! {
                y: Ghost(2 * (x + 1)),
                |= Ghost(g)
            }
            TestStruct{
                x: x + 1,
            }
        }

        // Test combined struct fields and |= follow output with let binding
        #[verus_spec(s =>
            with
                -> g: Ghost<int>
            requires
                x < u32::MAX,
            ensures
                s.x == x + 1,
                s.y == 2 * s.x,
                g == 3 * x,
        )]
        fn make_struct_with_follows_let(x: u32) -> TestStruct
        {
            proof_decl! {
                let ghost g = 3 * x;
            }
            proof_with! { y: Ghost(2 * (x + 1))}
            let s = TestStruct{
                x: x + 1,
            };
            proof_with! { |= Ghost(g) }
            s
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] test_proof_invalid_ghost_with_struct code!{
        use vstd::prelude::*;

        #[verus_verify]
        pub struct TestStruct {
            pub x: u32,
            #[cfg(verus_keep_ghost_body)]
            pub y: int,
        }

        #[verus_spec]
        fn make_struct_with_follows_let(x: u32) -> TestStruct
        {
            proof_with! { y: 1 }
            let s = TestStruct{
                x: x + 1,
            };
        }
    } => Err(e) => assert_any_vir_error_msg(e, "A ghost/tracked field must be a tracked/ghost expression" )
}

test_verify_one_file! {
    // Regression test for https://github.com/verus-lang/verus/issues/2283
    // proof_with! with only |= follow output before a struct constructor
    // should not attempt to parse the follow as struct fields.
    #[test] test_proof_with_follows_only_before_struct code!{
        use vstd::prelude::*;

        #[verus_verify]
        pub struct S {}

        #[verus_spec(
            with
                -> res: Ghost<int>
            ensures
                res == 0,
        )]
        pub fn f() -> S {
            proof_with!(|= Ghost(0int));
            S {}
        }
    } => Ok(())
}

test_verify_one_file! {
    // Test that `|` in a struct field expression inside proof_with! doesn't
    // get confused with `|=` follow syntax. Uses bitwise OR on integers.
    #[test] test_proof_with_struct_field_with_bitor code!{
        use vstd::prelude::*;

        #[verus_verify]
        pub struct TestInt {
            pub x: u32,
            #[cfg(verus_keep_ghost_body)]
            pub g: Ghost<u32>,
        }

        #[verus_spec(s =>
            requires
                x < u32::MAX,
            ensures
                s.x == x + 1,
                s.g == (x | 1u32),
        )]
        fn make_with_bitor(x: u32) -> TestInt
        {
            proof_with! { g: Ghost(x | 1u32) }
            TestInt {
                x: x + 1,
            }
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] test_verus_verify_on_const code! {
        #[verus_verify]
        const MY_CONST1: u64 = 1u64;

        #[verus_verify(external_body)]
        #[verus_spec(
            ensures MY_CONST2 == 1
        )]
        const MY_CONST2: u64 = 0;

        #[verus_verify]
        #[verus_spec]
        const MY_CONST3: u64 = 0;

        #[verus_verify]
        #[cfg_attr(not(customized_cfg), verus_spec(
            ensures MY_CONST4 == 0
        ))]
        const MY_CONST4: u64 = 0;

        #[verus_spec]
        fn test_use_const() {
            let x = MY_CONST1;
            let y = MY_CONST2;
            let z = MY_CONST3;
            let w = MY_CONST4;
            proof!{
                assert(x == 1);
                assert(y == 1);
                assert(z == 0);
                assert(w == 0);
            }
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] test_verus_verify_on_static code! {
        #[verus_verify]
        static MY_STATIC1: u64 = 1u64;

        #[verus_verify]
        #[verus_spec]
        static MY_STATIC3: u64 = 0;

        #[verus_verify]
        #[cfg_attr(not(customized_cfg), verus_spec(
            ensures MY_STATIC4 == 0
        ))]
        static MY_STATIC4: u64 = 0;

        #[verus_spec]
        fn test_use_static() {
            let x = MY_STATIC1;
            let y = MY_STATIC3;
            let z = MY_STATIC4;
            proof!{
                assert(u64::MIN <= x <= u64::MAX);
                assert(u64::MIN <= y <= u64::MAX);
                assert(z == 0);
            }
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] test_verus_verify_on_static_failed code! {
        #[verus_spec]
        static MY_STATIC1: u64 = 0;

        #[verus_spec(ensures
            MY_STATIC2 == 1 // FAILS
        )]
        static MY_STATIC2: u64 = 0;

        #[verus_spec]
        fn test_use_static_failed() {
            let x = MY_STATIC1;
            proof!{
                assert(x == 0); // FAILS
            }
        }


    } => Err(e) => assert_fails(e, 2)
}

test_verify_one_file! {
    #[test] test_verus_verify_on_static_with_external_body code! {
        #[verus_verify(external_body)]
        static MY_STATIC2: u64 = 0;
    } => Err(e) => assert_any_vir_error_msg(e, "`#[verifier::external_body]` doesn't make sense for this item type -- it is only applicable to functions and datatype declarations" )
}

test_verify_one_file! {
    // specifications gated on a cfg (`cfg_attr(verus_only, verus_spec(..))`, for code also built
    // without Verus) inside an impl marked #[verus_verify]: the impl must not add a second
    // #[verus_spec] to the method or its loops
    #[test] test_cfg_attr_verus_spec_in_impl code!{
        #[verus_verify]
        struct S { x: u64 }

        #[verus_verify]
        impl S {
            #[cfg_attr(verus_only, verus_spec(r =>
                requires self.x < 100,
                ensures r == self.x + 1,
            ))]
            fn inc(&self) -> u64 {
                let mut i: u64 = 0;
                #[cfg_attr(verus_only, verus_spec(invariant i <= self.x, decreases self.x - i))]
                while i < self.x { i += 1; }
                i + 1
            }

            #[cfg_attr(verus_only, verus_spec(r => ensures r == 2))] // FAILS
            fn two(&self) -> u64 {
                3
            }
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    // as above, but the cfg_attr predicate does not hold (`any()`): the item still needs the
    // empty #[verus_spec] that #[verus_verify] adds, here for its `for` loop
    #[test] test_cfg_attr_verus_spec_in_impl_pred_false code!{
        use vstd::prelude::*;
        #[verus_verify]
        struct S { x: u64 }

        #[verus_verify]
        impl S {
            #[cfg_attr(any(), verus_spec(r => ensures r == 0))]
            fn count(&self) -> u64 {
                let mut n: u64 = 0;
                for i in 0..10u64 {
                    n = i;
                }
                n
            }
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] verus_verify_external_body_with_spec_with_decreases code! {
        struct X { }

        #[verus_verify]
        impl X {
            #[verus_verify(external_body)]
            #[verus_spec(ret =>
                requires true,
                ensures true,
                decreases 255 - i,
            )]
            fn test(i: u8) -> bool {
                proof!{
                    let x = 5int;
                }

                if i < 255 {
                    Self::test(i + 1)
                } else {
                    true
                }
            }
        }
    } => Ok(())
}
