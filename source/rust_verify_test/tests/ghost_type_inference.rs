#![feature(rustc_private)]
#[macro_use]
mod common;
use common::*;

// Ghost code is type-checked after the non-ghost code, so it can't influence the types
// of non-ghost code (which would make the verified program differ from the compiled program).
// See https://github.com/verus-lang/verus/issues/3172

test_verify_one_file! {
    #[test] proof_block_fixes_literal_type_issue3172 verus_code! {
        fn not255() -> (r: u32)
            ensures r == 0
        {
            let a = 255;
            proof {
                let g: u8 = a; // the only constraint on the type of `a`
                assert(!g == 0) by (bit_vector) requires g == 255u8;
            }
            (!a) as u32
        }
    } => Err(err) => assert_rust_error_msg(err, "mismatched types")
}

test_verify_one_file! {
    #[test] let_ghost_fixes_literal_type_issue3172 verus_code! {
        fn via_let_ghost() -> (r: u64) ensures r == 4_000_000_000 {
            let a = 2_000_000_000;
            let ghost g: u64 = a;
            (a + a) as u64
        }
    } => Err(err) => assert_rust_error_msg(err, "mismatched types")
}

test_verify_one_file! {
    #[test] ghost_arg_fixes_literal_type_issue3172 verus_code! {
        fn take_ghost(Ghost(x): Ghost<u64>) {}

        fn via_ghost_arg() -> (r: u64) ensures r == 4_000_000_000 {
            let a = 2_000_000_000;
            take_ghost(Ghost(a));
            (a + a) as u64
        }
    } => Err(err) => assert_rust_error_msg(err, "mismatched types")
}

test_verify_one_file! {
    #[test] invariant_fixes_literal_type_issue3172 verus_code! {
        spec fn ok(x: u64) -> bool { x <= 2_000_000_000 && x % 1_000_000_000 == 0 }

        fn via_invariant() -> (r: u64) ensures r == 4_000_000_000 {
            let mut i = 0;
            while i < 2_000_000_000
                invariant ok(i),
                decreases 2_000_000_000 - i,
            {
                i = i + 1_000_000_000;
            }
            (i + i) as u64
        }
    } => Err(err) => assert_rust_error_msg(err, "mismatched types")
}

test_verify_one_file! {
    #[test] exec_const_issue3172 verus_code! {
        exec const C: u32
            ensures C == 0
        {
            let a = 255;
            proof {
                let b: u8 = a;
                assert(!b == 0) by (bit_vector) requires b == 255u8;
            }
            (!a) as u32
        }
    } => Err(err) => assert_rust_error_msg(err, "mismatched types")
}

test_verify_one_file! {
    #[test] float_literal_issue3172 verus_code! {
        pub trait Width { spec fn w() -> u64; fn width(&self) -> (r: u64) ensures r == Self::w(); }
        impl Width for f32 { open spec fn w() -> u64 { 32 } fn width(&self) -> (r: u64) { 32 } }
        impl Width for f64 { open spec fn w() -> u64 { 64 } fn width(&self) -> (r: u64) { 64 } }

        fn test() -> (r: u64)
            ensures r == 32,
        {
            let a = 0.5;
            let ghost g: f32 = a; // only ghost code fixes a: f32
            a.width()
        }
    } => Err(err) => assert_rust_error_msg(err, "mismatched types")
}

test_verify_one_file! {
    #[test] never_type_fallback_issue3172 verus_code! {
        use vstd::layout::*;
        broadcast use layout_of_primitives;

        fn sz<T>(_o: Option<T>) -> (r: usize)
            ensures r == size_of::<T>(),
        {
            core::mem::size_of::<T>()
        }

        #[allow(unreachable_code)]
        fn test(b: bool) -> (r: usize)
            ensures r == 8,
        {
            let o = if b { None } else { let x = return 8; Some(x) };
            proof { let g: Option<u64> = o; } // only ghost code fixes T = u64
            sz(o)
        }
    } => Err(err) => assert_rust_error_msg(err, "mismatched types")
}

test_verify_one_file! {
    #[test] ghost_code_fixes_type_param verus_code! {
        use vstd::prelude::*;

        fn test() {
            let v = Vec::new();
            proof {
                let w: Vec<u8> = v; // the only constraint on the element type
            }
        }
    } => Err(err) => assert_rust_error_msg(err, "type annotations needed")
}

test_verify_one_file! {
    #[test] ghost_code_fixes_closure_param_type verus_code! {
        fn test() {
            let f = |x| { proof { let y: u8 = x; } };
            f(5);
        }
    } => Err(err) => assert_rust_error_msg(err, "mismatched types")
}

test_verify_one_file! {
    #[test] ghost_code_uses_exec_types verus_code! {
        use vstd::prelude::*;

        fn take_ghost<A>(Ghost(a): Ghost<A>) {}
        fn take_tracked<A>(Tracked(a): Tracked<A>) {}

        fn test(n: u64) -> (r: u64)
            requires n < 100,
            ensures r == n + 1,
        {
            let a = 255u8;
            proof {
                let g: u8 = a;
                assert(g == 255);
            }
            let x: Ghost<u8> = Ghost(a);
            let y: Ghost<int> = Ghost(5int);
            let t: Tracked<u8> = Tracked(a);
            take_ghost::<int>(Ghost(n as int + 1));
            take_tracked::<Ghost<u8>>(Tracked(x));
            assert(x@ == 255);
            let mut v = Vec::new();
            let ghost s = v@;
            assert(s.len() == 0);
            v.push(n);
            let ghost s2 = v@;
            assert(s2[0] == n);
            let mut i = 0;
            while i < n
                invariant i <= n,
                decreases n - i,
            {
                i = i + 1;
            }
            assert(i == n);
            let f = |z: u64| -> (r: u64)
                requires z < 100,
                ensures r == z + 1,
            {
                proof { let zz = z; }
                z + 1
            };
            f(i)
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] ghost_code_with_control_flow verus_code! {
        proof fn lemma(x: u64) -> (r: u64) ensures r == x { x }

        fn test(n: u64) -> (r: u64)
            ensures r == n,
        {
            let mut j: u64 = 0;
            loop
                invariant j <= 10,
                decreases 10 - j,
            {
                proof {
                    let k = if j == 5 { lemma(j) } else { j };
                    assert(k == j);
                }
                if j == 10 {
                    break;
                }
                j = j + 1;
            }
            proof {
                let k = lemma(n);
                assert(k == n);
            }
            let ghost t = lemma(n);
            n
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] method_call_on_ghost_var_in_exec_code verus_code! {
        fn test(i: u8) {
            let ghost s = i;
            let n = s.clone();
        }
    } => Err(err) => assert_vir_error_msg(err, "cannot access spec-mode place in executable context")
}

test_verify_one_file! {
    #[test] ghost_arg_determines_type_arg verus_code! {
        use vstd::prelude::*;
        use vstd::layout::*;
        broadcast use layout_of_primitives;

        fn sz<A>(Ghost(a): Ghost<A>) -> (r: usize)
            ensures r == size_of::<A>()
        {
            core::mem::size_of::<A>()
        }

        fn test() -> (r: usize)
            ensures r == 1
        {
            // In the compiled program, A would be inferred as `()`
            sz(Ghost(5u8))
        }
    } => Err(err) => assert_vir_error_msg(err, "type annotations needed: this type is only determined by ghost code")
}

test_verify_one_file! {
    #[test] ghost_arg_with_explicit_type_arg verus_code! {
        use vstd::prelude::*;
        use vstd::layout::*;
        broadcast use layout_of_primitives;

        fn sz<A>(Ghost(a): Ghost<A>) -> (r: usize)
            ensures r == size_of::<A>()
        {
            core::mem::size_of::<A>()
        }

        fn test1() -> (r: usize)
            ensures r == 1
        {
            sz::<u8>(Ghost(5u8))
        }

        fn test2() -> (r: usize)
            ensures r == 1
        {
            sz(Ghost::<u8>(5u8))
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] ghost_wrapper_type_from_ghost_code verus_code! {
        fn test(a: u8) {
            // T in Ghost<T> is only determined by the (ghost) argument
            let x = Ghost(a);
        }
    } => Err(err) => assert_vir_error_msg(err, "type annotations needed: this type is only determined by ghost code")
}

test_verify_one_file! {
    #[test] ghost_wrapper_type_from_annotation verus_code! {
        fn test(a: u8) {
            let x: Ghost<u8> = Ghost(a);
            let y = Ghost::<u8>(a);
            assert(x@ == y@);
        }
    } => Ok(())
}

// The ghost statement that closes an invariant block is not linted as unreachable when the body
// never completes. An exec statement after the block still is.
test_verify_one_file! {
    #[test] invariant_block_whose_body_never_completes verus_code! {
        use vstd::prelude::*;
        use vstd::invariant::*;

        #[verifier::external_body]
        fn halt() -> !
            opens_invariants none
            no_unwind
        {
            std::process::exit(0)
        }

        pub fn after_block<A, B: InvariantPredicate<A, u8>>(Tracked(i): Tracked<LocalInvariant<A, u8, B>>) -> u8 {
            open_local_invariant!(&i => inner => {
                halt();
            });
            let y = 3u8;
            y
        }
    } => Ok(err) => {
        let unreachable: Vec<_> =
            err.warnings.iter().filter(|w| w.message == "unreachable statement").collect();
        assert_eq!(unreachable.len(), 1, "{:#?}", err.warnings);
        assert!(unreachable[0].rendered.contains("let y = 3u8;"), "{}", unreachable[0].rendered);
    }
}

// `Tracked(x)` parameters bind proof variables, which exec code can't use.
test_verify_one_file! {
    #[test] tracked_parameter_in_exec_code verus_code! {
        fn t(Tracked(x): Tracked<u64>) -> u64 { x }
    } => Err(err) => assert_vir_error_msg(err, "cannot access proof-mode place in executable context")
}
