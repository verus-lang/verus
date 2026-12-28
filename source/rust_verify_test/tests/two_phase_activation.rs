#![feature(rustc_private)]
#[macro_use]
mod common;
use common::*;

// rust-lang/rust#160598 and #166316: rustc's check of a two-phase borrow decides by a dominator
// test whether the borrow is still only reserved at a later access. An argument that leaves the
// call with `break`, `continue` or a labeled block makes the test wrong, and rustc accepts an
// access that conflicts with the active borrow. Verus rejects the shape. Each rejected program
// verified (and compiled) before the check existed.

// a method receiver
test_verify_one_file_with_options! {
    #[test] receiver_160598 ["vstd"] => verus_code! {
        pub struct S { pub x: u32 }
        impl S {
            #[verifier::external_body]
            fn ins(&mut self, y: u32) -> (r: &mut u32)
                ensures *r == y, final(self).x == *final(r)
            { self.x = y; &mut self.x }
        }
        fn test() -> (res: (u32, u32)) ensures res.0 == res.1 {
            let mut v = S { x: 0 };
            let mut o: Option<&mut u32> = None;
            let c = true;
            'b: {
                o = Some(v.ins(match c { false => break 'b, true => 1 }));
            }
            let s = &v;
            let before = s.x;
            match o { Some(r) => { *r = 2; }, None => {} }
            (before, s.x)
        }
    } => Err(err) => assert_vir_error_msg(err, "rust-lang/rust#160598")
}

// the reborrow of a `&mut` argument of a function (no method receiver)
test_verify_one_file_with_options! {
    #[test] fn_argument_reborrow_160598 ["vstd"] => verus_code! {
        pub struct S { pub x: u32 }
        #[verifier::external_body]
        fn ins(v: &mut S, y: u32) -> (r: &mut u32)
            ensures *r == y, final(v).x == *final(r)
        { v.x = y; &mut v.x }
        fn test() -> (res: (u32, u32)) ensures res.0 == res.1 {
            let mut v = S { x: 0 };
            let rv = &mut v;
            let mut o: Option<&mut u32> = None;
            let c = true;
            'b: {
                o = Some(ins(rv, match c { false => break 'b, true => 1 }));
            }
            let s = &*rv;
            let before = s.x;
            match o { Some(r) => { *r = 2; }, None => {} }
            (before, s.x)
        }
    } => Err(err) => assert_vir_error_msg(err, "rust-lang/rust#160598")
}

// rust-lang/rust#166316: the `break 'b` path loops back to the reservation
test_verify_one_file_with_options! {
    #[test] loop_166316 ["vstd"] => verus_code! {
        pub struct S { pub x: u32 }
        impl S {
            #[verifier::external_body]
            fn ins(&mut self, y: u32) -> (r: &mut u32)
                ensures *r == y, final(self).x == *final(r)
            { self.x = y; &mut self.x }
        }
        #[verifier::external_body]
        fn stop(n: u32) -> (b: bool) ensures b == (n >= 2) { n >= 2 }
        fn test(c: bool) -> (res: (u32, u32)) ensures res.0 == res.1 {
            let mut v = S { x: 0 };
            let mut n = 0u32;
            loop
                invariant_except_break n <= 100,
                ensures false,
                decreases 100 - n,
            {
                n = n + 1;
                if n > 99 { return (0, 0); }
                let mut o: Option<&mut u32> = None;
                'b: {
                    o = Some(v.ins(match c { false => break 'b, true => 1 }));
                    if stop(n) { return (0, 0); }
                }
                let s = &v;
                let before = s.x;
                match o { Some(r) => { *r = 2; }, None => {} }
                assert(before == s.x);
            }
        }
    } => Err(err) => assert_vir_error_msg(err, "#166316")
}

// `?`, `return`, `break` and `continue` in an argument, when the borrowed place is not accessed
// while the borrow is in scope, and ordinary two-phase calls
test_verify_one_file_with_options! {
    #[test] benign_two_phase_calls ["vstd"] => verus_code! {
        use vstd::prelude::*;
        fn f(v: &mut Vec<u32>, x: Option<u32>) -> (r: Option<()>) {
            v.push(x?);
            Some(())
        }
        fn g(v: &mut Vec<u32>, x: Option<u32>) {
            v.push(match x { None => return, Some(y) => y });
        }
        fn h(v: &mut Vec<u32>) {
            if v.len() < 100 {
                v.push(v.len() as u32);
            }
        }
        fn k(it: &Vec<u32>) -> (out: Vec<u32>) {
            let mut out: Vec<u32> = Vec::new();
            let mut i = 0usize;
            while i < it.len()
                invariant i <= it.len(),
                decreases it.len() - i,
            {
                let x: Option<u32> = if it[i] > 0 { Some(it[i]) } else { None };
                out.push(match x { None => break, Some(y) => y });
                i = i + 1;
            }
            out.push(7);
            out
        }
        fn m(v: &mut Vec<u32>, c: bool) {
            let mut i = 0usize;
            while i < 3
                invariant i <= 3,
                decreases 3 - i,
            {
                i = i + 1;
                v.push(match c { false => continue, true => 1 });
            }
        }
    } => Ok(())
}

// the argument leaves the call with `break`, and the borrowed place is read afterwards, but the
// result of the call does not keep the borrow in scope
test_verify_one_file_with_options! {
    #[test] benign_break_in_argument_borrow_not_live ["vstd"] => verus_code! {
        pub struct S { pub x: u32 }
        impl S {
            #[verifier::external_body]
            fn set(&mut self, y: u32) ensures final(self).x == y { self.x = y; }
        }
        fn test(c: bool) -> (res: u32) {
            let mut v = S { x: 0 };
            'b: {
                v.set(match c { false => break 'b, true => 1 });
            }
            let s = &v;
            s.x
        }
    } => Ok(())
}

// the shape in the body of a closure, and in an async fn (rustc checks these bodies separately
// from the function that contains them)
test_verify_one_file_with_options! {
    #[test] closure_body_160598 ["vstd"] => verus_code! {
        pub struct S { pub x: u32 }
        impl S {
            #[verifier::external_body]
            fn ins(&mut self, y: u32) -> (r: &mut u32)
                ensures *r == y, final(self).x == *final(r)
            { self.x = y; &mut self.x }
        }
        fn test() -> (res: (u32, u32)) ensures res.0 == res.1 {
            let c = true;
            let g = || -> (res: (u32, u32)) ensures res.0 == res.1 {
                let mut v = S { x: 0 };
                let mut o: Option<&mut u32> = None;
                'b: {
                    o = Some(v.ins(match c { false => break 'b, true => 1 }));
                }
                let s = &v;
                let before = s.x;
                match o { Some(r) => { *r = 2; }, None => {} }
                (before, s.x)
            };
            g()
        }
    } => Err(err) => assert_vir_error_msg(err, "rust-lang/rust#160598")
}

test_verify_one_file_with_options! {
    #[test] async_fn_160598 ["vstd"] => verus_code! {
        pub struct S { pub x: u32 }
        impl S {
            #[verifier::external_body]
            fn ins(&mut self, y: u32) -> (r: &mut u32)
                ensures *r == y, final(self).x == *final(r)
            { self.x = y; &mut self.x }
        }
        async fn test(c: bool) -> (u32, u32) {
            let mut v = S { x: 0 };
            let mut o: Option<&mut u32> = None;
            'b: {
                o = Some(v.ins(match c { false => break 'b, true => 1 }));
            }
            let s = &v;
            let before = s.x;
            match o { Some(r) => { *r = 2; }, None => {} }
            let res = (before, s.x);
            assert(res.0 == res.1);
            res
        }
    } => Err(err) => assert_vir_error_msg(err, "rust-lang/rust#160598")
}
