#![feature(rustc_private)]
#[macro_use]
mod common;
use common::*;

test_verify_one_file! {
    #[test] test1 verus_code! {
        enum Maybe<A> {
            None,
            Some(A),
        }

        fn test() {
            let x = Maybe::Some(100u64);
            let i = match x {
                Maybe::None => 1,
                Maybe::Some(n) if n < 10 => n + 2,
                Maybe::Some(n) if n < 100 => n + 3,
                Maybe::Some(n) if n < 200 => n + 4,
                Maybe::Some(n) => n + 5,
            };
            assert(i == 104);
            let mut j: u64 = 0;
            match x {
                Maybe::None => { j = 1; }
                Maybe::Some(hd) => { j = hd; }
            }
            assert(j == 100);
            let k: u32 = match Maybe::Some(100u64) {
                Maybe::None => { j = 11; 6 }
                Maybe::Some(h) => { j = h + 1; 7 }
            };
            assert(j == 101);
            assert(k == 7);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] test1_fails verus_code! {
        enum Maybe<A> {
            None,
            Some(A),
        }

        fn test() {
            let x = Maybe::Some(100u64);
            let i = match x {
                Maybe::None => 1,
                Maybe::Some(n) if n < 10 => n + 2,
                Maybe::Some(n) if n < 100 => n + 3,
                Maybe::Some(n) if n < 200 => n + 4,
                Maybe::Some(n) => n + 5,
            };
            assert(i == 104);
            let mut j: u64 = 0;
            match x {
                Maybe::None => { j = 1; }
                Maybe::Some(hd) => { j = hd; }
            }
            assert(j == 100);
            let k: u32 = match Maybe::Some(100u64) {
                Maybe::None => { j = 11; 6 }
                Maybe::Some(h) => { j = h + 1; 7 }
            };
            assert(j != 101); // FAILS
            assert(k == 7);
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file_with_options! {
    #[test] test2 ["exec_allows_no_decreases_clause"] => verus_code! {
        use vstd::std_specs::alloc::*;
        enum List<A> {
            Nil,
            Cons(A, Box<List<A>>),
        }

        spec fn len<A>(list: &List<A>) -> nat
            decreases list
        {
            match list {
                List::Nil => 0,
                List::Cons(_, tl) => 1 + len(tl),
            }
        }

        fn get_len<A>(list: &List<A>) -> (r: u64)
            requires
                len(list) <= 0xffffffffffffffff,
            ensures
                r == len(list),
        {
            let mut n: u64 = 0;
            let mut done = false;
            let mut iter = list;
            while !done
                invariant
                    len(list) <= 0xffffffffffffffff,
                    n + len(iter) == len(list),
                    done ==> len(iter) == 0,
            {
                match iter {
                    List::Nil => {
                        done = true;
                    }
                    List::Cons(_, tl) => {
                        iter = tl;
                        proof {
                            reveal_with_fuel(len, 2);
                        }
                        n = n + 1;
                    }
                }
            }
            n
        }
    } => Ok(())
}

test_verify_one_file_with_options! {
    #[test] test2_struct ["exec_allows_no_decreases_clause"] => verus_code! {
        use vstd::std_specs::alloc::*;
        enum List<A> {
            Nil,
            Cons { hd: A, tl: Box<List<A>> },
        }

        spec fn len<A>(list: &List<A>) -> nat
            decreases list
        {
            match list {
                List::Nil => 0,
                List::Cons { hd: _, tl } => 1 + len(tl),
            }
        }

        fn get_len<A>(list: &List<A>) -> (r: u64)
            requires
                len(list) <= 0xffffffffffffffff,
            ensures
                r == len(list),
        {
            let mut n: u64 = 0;
            let mut done = false;
            let mut iter = list;
            while !done
                invariant
                    len(list) <= 0xffffffffffffffff,
                    n + len(iter) == len(list),
                    done ==> len(iter) == 0,
            {
                match iter {
                    List::Nil => {
                        done = true;
                    }
                    List::Cons { hd: _, tl } => {
                        iter = tl;
                        proof {
                            reveal_with_fuel(len, 2);
                        }
                        n = n + 1;
                    }
                }
            }
            n
        }
    } => Ok(())
}

test_verify_one_file_with_options! {
    #[test] test2_fails ["exec_allows_no_decreases_clause"] => verus_code! {
        use vstd::std_specs::alloc::*;
        enum List<A> {
            Nil,
            Cons(A, Box<List<A>>),
        }

        spec fn len<A>(list: &List<A>) -> nat
            decreases list
        {
            match list {
                List::Nil => 0,
                List::Cons(_, tl) => 1 + len(tl),
            }
        }

        fn get_len<A>(list: &List<A>) -> (r: u64)
            requires
                len(list) <= 0xffffffffffffffff,
            ensures
                r == len(list),
        {
            let mut n: u64 = 0;
            let mut done = false;
            let mut iter = list;
            while !done
                invariant
                    n + len(iter) == len(list),
                    done ==> len(iter) == 0,
            {
                match iter {
                    List::Nil => {
                        done = true;
                    }
                    List::Cons(_, tl) => {
                        iter = tl;
                        proof {
                            reveal_with_fuel(len, 2);
                        }
                        n = n + 1; // FAILS
                        assume(n + len(iter) == len(list));
                    }
                }
            }
            n
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test] test2_unreached verus_code! {
        enum Hand {
            Left,
            Right,
        }

        fn test() -> (ret: u64)
            ensures ret == 10
        {
            match Hand::Left {
                Hand::Left => 10,
                Hand::Right => vstd::pervasive::unreached(),
            }
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] test2_unreached_fail verus_code! {
        enum Hand {
            Left,
            Right,
        }

        fn test() -> (ret: u64)
            // ensures ret == 10 // TODO(main_new) add `ensures false` to `unreached` for this?
        {
            match Hand::Right {
                Hand::Left => 10,
                Hand::Right => vstd::pervasive::unreached(), // FAILS
            }
        }
    } => Err(err) => assert_one_fails(err)
}

/////////

test_verify_one_file! {
    #[test] test3 verus_code! {
        enum Pair<A, B> {
            Pair(A, B),
        }

        fn test() {
            let Pair::Pair(mut y, z) = Pair::Pair(true, false);
            assert(y);
            y = false;
            assert(!y);
            assert(!z);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] test3_enum_struct verus_code! {
        enum Pair<A, B> {
            Pair { a: A, b: B },
        }

        fn test() {
            let Pair::Pair { a: mut y, b: z } = Pair::Pair { a: true, b: false };
            assert(y);
            y = false;
            assert(!y);
            assert(!z);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] test3_struct verus_code! {
        struct Pair<A, B> { a: A, b: B }

        fn test() {
            let Pair { a: mut y, b: z } = Pair { a: true, b: false };
            assert(y);
            y = false;
            assert(!y);
            assert(!z);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] test3_tuple_struct verus_code! {
        struct Pair<A, B>(A, B);

        fn test() {
            let Pair(mut y, z) = Pair(true, false);
            assert(y);
            y = false;
            assert(!y);
            assert(!z);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] test3_struct_dots verus_code! {
        struct Pair<A, B> { a: A, b: B }

        fn test() {
            let Pair { b: z, .. } = Pair { a: true, b: false };
            assert(!z);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] test3_struct_dots_fail verus_code! {
        struct Pair<A, B> { a: A, b: B }

        fn test() {
            let Pair { b: z, .. } = Pair { a: true, b: false };
            assert(z); // FAILS
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test] test3b verus_code! {
        enum Pair<A, B> {
            Pair(A, B),
        }

        fn test() {
            let x = Pair::Pair(true, false);
            let Pair::Pair(mut y, z) = x;
            assert(y);
            y = false;
            assert(!y);
            assert(!z);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] test3_fails verus_code! {
        enum Pair<A, B> {
            Pair(A, B),
        }

        fn test() {
            let Pair::Pair(mut y, z) = Pair::Pair(true, false);
            assert(!y); // FAILS
            y = false;
            assert(!y);
            assert(!z);
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test] test3_fails2 verus_code! {
        enum Pair<A, B> {
            Pair(A, B),
        }

        fn test() {
            let Pair::Pair(mut y, z) = Pair::Pair(true, false);
            assert(y);
            y = false;
            assert(y); // FAILS
            assert(!z);
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test] test3_fails3 verus_code! {
        enum Pair<A, B> {
            Pair(A, B),
        }

        fn test() {
            let x = Pair::Pair(true, false);
            let Pair::Pair(mut y, z) = x;
            assert(y);
            y = false;
            assert(!y);
            assert(z); // FAILS
        }
    } => Err(err) => assert_one_fails(err)
}

/////////

test_verify_one_file! {
    #[test] test4 verus_code! {
        fn test() {
            let (mut y, z) = (true, false);
            assert(y);
            y = false;
            assert(!y);
            assert(!z);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] test4b verus_code! {
        fn test() {
            let x = (true, false);
            let (mut y, z) = x;
            assert(y);
            y = false;
            assert(!y);
            assert(!z);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] test4_fails verus_code! {
        fn test() {
            let (mut y, z) = (true, false);
            assert(!y); // FAILS
            y = false;
            assert(!y);
            assert(!z);
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test] test4_fails2 verus_code! {
        fn test() {
            let (mut y, z) = (true, false);
            assert(y);
            y = false;
            assert(y); // FAILS
            assert(!z);
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test] test4_fails3 verus_code! {
        fn test() {
            let x = (true, false);
            let (mut y, z) = x;
            assert(y);
            y = false;
            assert(!y);
            assert(z); // FAILS
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test] test5 verus_code! {
        fn test<A>(t: (bool, u8, A)) {
            let (x, y, z) = t;
            assert(equal((x, y, z), t));
            assert(x == t.0);
            assert(y == t.1);
            assert(equal(z, t.2));
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] test5_fails verus_code! {
        fn test<A>(t: (bool, u8, A)) {
            let (x, y, z) = t;
            assert(equal((x, y, z), t));
            assert(x == t.0);
            assert(y == t.1);
            assert(equal(z, t.2));
            assert(false); // FAILS
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test] test_if_let1 verus_code! {
        enum E { X(u64), Y(bool) }

        proof fn test_ep(e: &E) {
            if let E::X(u) = e {
                assert(*u as int >= 0);
            }
        }

        fn test_ee(e: &E) {
            if let E::X(u) = e {
                assert(*u as int >= 0);
            }
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] test_if_let1_fails verus_code! {
        enum E { X(u64), Y(bool) }

        proof fn test_ep(e: &E) {
            if let E::X(u) = e {
                assert(*u as int == 5); // FAILS
            }
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test] test_if_let2 verus_code! {
        enum E { X(u64) }

        proof fn test_ep(e: &E) {
            #[allow(irrefutable_let_patterns)]
            if let E::X(u) = e {
                assert(*u as int >= 0);
            } else {
                assert(false);
            }
        }

        fn test_ee(e: &E) {
            #[allow(irrefutable_let_patterns)]
            if let E::X(u) = e {
                assert(*u as int >= 0);
            } else {
                assert(false);
            }
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] test_if_let2_fails1 verus_code! {
        enum E { X(u64), Y(bool) }

        proof fn test_ep(e: &E) {
            if let E::X(u) = e {
                assert(*u as int >= 0);
            } else {
                assert(false); // FAILS
            }
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test] test_if_let2_fails2 verus_code! {
        enum E { X(u64), Y(bool) }

        fn test_ee(e: &E) {
            if let E::X(u) = e {
                assert(*u as int >= 0);
            } else {
                assert(false); // FAILS
            }
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test] test_or_patterns verus_code! {
        use vstd::std_specs::alloc::*;
        #[is_variant]
        enum Foo {
            Bar(u64),
            Qux(u64),
            Duck(u64),
        }

        spec fn match_spec(foo: Foo) -> int {
            match foo {
                Foo::Bar(x) | Foo::Qux(x) => x as int + 1,
                Foo::Duck(x) => x as int,
            }
        }

        proof fn test_match_spec(foo: Foo) {
            assert(foo.is_Bar() ==>
                match_spec(foo) == foo.get_Bar_0() as int + 1);
            assert(foo.is_Qux() ==>
                match_spec(foo) == foo.get_Qux_0() as int + 1);
            assert(foo.is_Duck() ==>
                match_spec(foo) == foo.get_Duck_0() as int);
        }

        proof fn test_match_statements(foo: Foo) {
            match foo {
                Foo::Bar(x) | Foo::Qux(x) => {
                    assert(foo.is_Bar() || foo.is_Qux());
                    if foo.is_Bar() {
                        assert(x == foo.get_Bar_0());
                    } else {
                        assert(x == foo.get_Qux_0());
                    }
                }
                Foo::Duck(x) => {
                    assert(foo.is_Duck());
                    assert(x == foo.get_Duck_0());
                }
            }
        }

        proof fn test_match_statements2(foo: Foo) {
            match foo {
                Foo::Bar(x) | Foo::Qux(x) => {
                    assert(false); // FAILS
                }
                _ => { }
            }
        }

        #[is_variant]
        enum Dinosaur {
            TRex(int, int),
            Bird(int, int),
            Brachiosaurus(int, int),
        }

        proof fn test_vars_bound_not_in_same_order(dino: Dinosaur) {
            match dino {
                Dinosaur::TRex(x, y) | Dinosaur::Bird(y, x) => {
                    assert(dino.is_TRex() || dino.is_Bird());
                    if dino.is_TRex() {
                        assert(x == dino.get_TRex_0());
                        assert(y == dino.get_TRex_1());
                    } else {
                        assert(x == dino.get_Bird_1());
                        assert(y == dino.get_Bird_0());
                    }
                }
                Dinosaur::Brachiosaurus(_, _) => {
                    assert(dino.is_Brachiosaurus());
                }
            }
        }

        #[is_variant]
        enum Path {
            Left(Box<Path>),
            Right(Box<Path>),
            Middle(Box<Path>),
            Up(Box<Path>),
            Sideways(Box<Path>),
            Inwards,
        }

        proof fn test_threeway_or(p: Path) {
            match p {
                Path::Left(deref!(q)) | q | Path::Right(deref!(q)) => {
                    // If 'p' matches multiple, then it should be the first
                    if p.is_Left() {
                        assert(q == *p.get_Left_0());
                    } else {
                        assert(q == p);
                    }
                }
                _ => {
                    // can't get here
                    assert(false);
                }
            }
        }

        proof fn test_threeway_or2(p: Path) {
            match p {
                Path::Left(deref!(q)) | Path::Right(deref!(q)) | q => {
                    // If 'p' matches multiple, then it should be the first
                    if p.is_Left() {
                        assert(q == *p.get_Left_0());
                    } else if p.is_Right() {
                        assert(q == *p.get_Right_0());
                    } else {
                        assert(q == p);
                    }
                }
                _ => {
                    // can't get here
                    assert(false);
                }
            }
        }

        proof fn test_threeway_or3(p: Path) {
            match p {
                Path::Left(deref!(q)) | q | Path::Right(deref!(q)) => {
                    if p.is_Left() {
                        assert(p == q); // FAILS
                    }
                }
            }
        }
    } => Err(err) => assert_fails(err, 2)
}

test_verify_one_file! {
    #[test] match_single_arm_issue_444 verus_code! {
        enum A { B }
        impl A {
            fn c(self) {
                let (d, e) = match self {
                    A::B => (0, 0),
                };
                assert(d == 0);
            }

            fn c_fail(self) {
                let (d, e) = match self {
                    A::B => (0, 0),
                };
                assert(false); // FAILS
            }


            spec fn d(self) -> (int, int) {
                match self {
                    A::B => (0, 0)
                }
            }

            proof fn test_d(self) {
                let p = self.d();
                assert(p.0 == 0);
            }

            proof fn test_d_fails(self) {
                let p = self.d();
                assert(false); // FAILS
            }

        }
    } => Err(err) => assert_fails(err, 2)
}

test_verify_one_file! {
    #[test] match_arm_returns_poly_issue_523 verus_code! {
        enum Option<A> { Some(A), None }

        #[verifier(external_body)]
        fn unreached<A>() -> A {
            panic!()
        }

        fn test(x: Option<Option<bool>>) -> u8 {
            match x {
                Option::Some(m) =>
                    match m {
                        Option::Some(_) => {
                            return 77;
                        }
                        _ => {
                            unreached()
                        },
                    },
                _ => {
                    unreached()
                }
            }
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] dot_dot_patterns verus_code! {
        use vstd::prelude::*;

        #[derive(Clone, Copy)]
        struct R { }

        fn test_tuple() {
            let tup = (1, false, 3, R { });

            let (x, .., y) = tup;
            assert(x == 1);
            assert(y == R { });

            let (w, ..) = tup;
            assert(w == 1);

            let (.., b, c, d) = tup;
            assert(b == false);
            assert(c == 3);
            assert(d == R { });

            let (..) = tup;
        }

        enum Foo {
            Bar(u8, bool, u8, R),
        }

        fn test_tuple_ctor() {
            let tup = Foo::Bar(1, false, 3, R { });

            let Foo::Bar(x, .., y) = tup;
            assert(x == 1);
            assert(y == R { });

            let Foo::Bar(w, ..) = tup;
            assert(w == 1);

            let Foo::Bar(.., b, c, d) = tup;
            assert(b == false);
            assert(c == 3);
            assert(d == R { });

            let Foo::Bar(..) = tup;
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] at_patterns verus_code! {
        enum Opt<V> {
            Some(V),
            None,
        }
        use Opt::Some;
        use Opt::None;

        fn test1(x: &Opt<Opt<u8>>) {
            match x {
                Some(None) => { }
                Some(y @ Some(z)) => {
                    assert(x == Some(Some(*z)));
                    assert(y == Some(*z));
                }
                None => {
                }
            }
        }

        fn test2(x: &Opt<Opt<u8>>) {
            match x {
                Some(y @ Some(z)) => {
                    assert(x == Some(Some(*z)));
                    assert(y == Some(*z));
                }
                _ => {
                    assert(x is None || x->Some_0 is None);
                }
            }
        }

        fn test3(x: &Opt<Opt<u8>>) {
            match x {
                Some(None) => { }
                Some(y @ Some(z)) => {
                    assert(x == Some(Some(*z)));
                    assert(y == Some(*z));
                    assert(false); // FAILS
                }
                None => {
                }
            }
        }

        spec fn some_fn(x: Opt<Opt<u8>>) -> (u8, Opt<u8>) {
            match x {
                Some(y @ Some(z)) => (z, y),
                Some(y @ None) => (0, y),
                None => (1, None),
            }
        }

        fn test4() {
            assert(some_fn(Some(Some(4))) == (4, Some(4)));
            assert(some_fn(Some(None)) == (0, None));
            assert(some_fn(None) == (1, None));
        }

        fn test5() {
            assert(some_fn(Some(Some(4))) == (4, Some(4)));
            assert(some_fn(Some(None)) == (0, None));
            assert(some_fn(None) == (1, None));
            assert(false); // FAILS
        }

        enum Foo {
            Bar(u8, Opt<u8>),
            Qux(Opt<u8>),
            Zaz(bool),
        }

        proof fn test6(foo: Foo) {
            match foo {
                Foo::Bar(x, y) | Foo::Qux(y @ Some(x)) => {
                    if foo is Bar {
                        assert(x == foo->Bar_0);
                        assert(y == foo->Bar_1);
                    } else if foo is Qux {
                        assert(foo == Foo::Qux(y));
                        assert(foo == Foo::Qux(Some(x)));
                    } else {
                        assert(false);
                    }
                }
                Foo::Qux(z @ _) => {
                    assert(z is None);
                }
                Foo::Zaz(_) => {
                }
            }
        }

        proof fn test7(foo: Foo) {
            match foo {
                Foo::Bar(x, y) | Foo::Qux(y @ Some(x)) => {
                    if foo is Bar {
                        assert(y == foo->Qux_0); // FAILS
                    } else if foo is Qux {
                    } else {
                    }
                }
                _ => { }
            }
        }
    } => Err(err) => assert_fails(err, 3)
}

test_verify_one_file! {
    #[test] const_and_literals verus_code! {
        spec fn m_bool_lit(x: bool) -> u64 {
            match x {
                true => 0,
                t => 20,
            }
        }

        proof fn test() {
            assert(m_bool_lit(true) == 0);
            assert(m_bool_lit(false) == 20);
        }

        const I: u64 = 20;

        spec fn m_int_const(x: u64) -> u64 {
            match x {
                I => 0,
                t => t,
            }
        }

        proof fn test2() {
            assert(m_int_const(20) == 0);
            assert(m_int_const(19) == 19);
        }

        fn test3(x: i64) {
            let z = match x {
                7 => 0,
                -16 => 1,
                t => t,
            };

            assert(x == 7 ==> z == 0);
            assert(x == -16 ==> z == 1);
            assert(x != 7 && x != -16 ==> z == x);
        }

        fn test4(x: u64) {
            let z = match x {
                I => 0,
                t => t,
            };

            assert(x == I ==> z == 0);
            assert(x == 20 ==> z == 0);
            assert(x != 20 ==> z == x);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] const_wrong_mode verus_code! {
        spec const I: u64 = 20u64;

        fn test(j: u64) {
            match j {
                I => { }
                _ => { }
            }
        }
    } => Err(err) => assert_vir_error_msg(err, "cannot read const with mode spec")
}

test_verify_one_file! {
    #[test] matching_literal_arms_get_checked verus_code! {
        tracked struct X { }
        proof fn use_x(tracked x: X) { }

        proof fn test(j: u64) {
            let tracked x = X { };
            use_x(x);

            match j {
                20u64 => { }
                30u64 => {
                    use_x(x);
                }
                _ => {
                }
            }
        }
    } => Err(err) => assert_rust_error_msg(err, "use of moved value: `x`")
}

test_verify_one_file! {
    #[test] matching_const_arms_get_checked verus_code! {
        const X: u64 = 30;
        const Y: u64 = 32;

        tracked struct X { }
        proof fn use_x(tracked x: X) { }

        proof fn test(j: u64) {
            let tracked x = X { };
            use_x(x);

            match j {
                X => { }
                Y => {
                    use_x(x);
                }
                _ => {
                }
            }
        }
    } => Err(err) => assert_rust_error_msg(err, "use of moved value: `x`")
}

test_verify_one_file! {
    #[test] const_pattern_gets_wf_checked verus_code! {
        #[verifier::external]
        const X: u64 = 30;

        fn test(x: u64) {
            match x {
                X => { }
                _ => { }
            }
        }
    } => Err(err) => assert_vir_error_msg(err, "cannot use function `test_crate::X` which is ignored")
}

test_verify_one_file! {
    #[test] pattern_ranges verus_code! {
        spec fn m_range(x: u64) -> bool {
            match x {
                5u64 .. => true,
                _ => false,
            }
        }

        spec fn m_range2(x: u64) -> bool {
            match x {
                ..=5u64 => true,
                _ => false,
            }
        }

        spec fn m_range3(x: u64) -> bool {
            match x {
                ..5u64 => true,
                _ => false,
            }
        }

        spec fn m_range4(x: u64) -> bool {
            match x {
                3u64..5u64 => true,
                _ => false,
            }
        }

        spec fn m_range5(x: u64) -> bool {
            match x {
                3u64..=5u64 => true,
                _ => false,
            }
        }

        spec fn m_range6(x: u64) -> bool {
            match x {
                3u64..=3u64 => true,
                _ => false,
            }
        }

        spec fn m_range7(x: i64) -> bool {
            match x {
                -4i64..=3i64 => true,
                _ => false,
            }
        }

        const A: u64 = 3;
        const B: u64 = 17;

        spec fn m_range8(x: u64) -> bool {
            match x {
                A..=B => true,
                _ => false,
            }
        }

        proof fn test(x: u64, y: i64) {
            assert(m_range(x) <==> 5 <= x);
            assert(m_range2(x) <==> x <= 5);
            assert(m_range3(x) <==> x < 5);
            assert(m_range4(x) <==> 3 <= x < 5);
            assert(m_range5(x) <==> 3 <= x <= 5);
            assert(m_range6(x) <==> x == 3);
            assert(m_range7(y) <==> -4 <= y <= 3);
            assert(m_range8(x) <==> 3 <= x <= 17);
        }

        fn test_exec(x: u64, y: i64) {
            let a = match x {
                5u64 .. => true,
                _ => false,
            };
            assert(a <==> 5 <= x);

            let b = match x {
                ..=5u64 => true,
                _ => false,
            };
            assert(b <==> x <= 5);

            let c = match x {
                ..5u64 => true,
                _ => false,
            };
            assert(c <==> x < 5);

            let d = match x {
                3u64..5u64 => true,
                _ => false,
            };
            assert(d <==> 3 <= x < 5);

            let e = match x {
                3u64..=5u64 => true,
                _ => false,
            };
            assert(e <==> 3 <= x <= 5);

            let f = match x {
                3u64..=3u64 => true,
                _ => false,
            };
            assert(f <==> x == 3);

            let g = match y {
                -4i64..=3i64 => true,
                _ => false,
            };
            assert(g <==> -4 <= y <= 3);

            let h = match x {
                A..=B => true,
                _ => false,
            };
            assert(h <==> 3 <= x <= 17);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] pattern_ranges_unsuffixed_literals_issue2850 verus_code! {
        spec fn m_range(x: u8) -> u8 {
            match x {
                0 ..= 128 => 0,
                _ => 1,
            }
        }

        spec fn m_range_half_open(x: u8) -> bool {
            match x {
                0 .. 128 => true,
                _ => false,
            }
        }

        proof fn test(x: u8) {
            assert(m_range(0) == 0);
            assert(m_range(128) == 0);
            assert(m_range(129) == 1);
            assert(m_range_half_open(127) == true);
            assert(m_range_half_open(128) == false);
        }

        fn test_exec(x: u8) -> (r: u8)
            ensures r == m_range(x)
        {
            match x {
                0 ..= 128 => 0,
                _ => 1,
            }
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] pattern_ranges_bad_range verus_code! {
        spec fn m_range6(x: u64) -> bool {
            match x {
                5u64..=3u64 => true,
                _ => false,
            }
        }
    } => Err(err) => assert_rust_error_msg(err, "lower bound for range pattern must be less than or equal to upper")
}

test_verify_one_file! {
    #[test] pattern_ranges_bad_range_closure verus_code! {
        spec fn m_range6(x: u64) -> spec_fn() -> bool {
            || match x {
                5u64..=3u64 => true,
                _ => false,
            }
        }
    } => Err(err) => assert_rust_error_msg(err, "lower bound for range pattern must be less than or equal to upper")
}

test_verify_one_file! {
    #[test] pattern_ranges_const_mode_error verus_code! {
        spec const A: u64 = 3u64;
        spec const B: u64 = 17u64;

        fn test(x: u64) {
            match x {
                A..=B => { }
                _ => { }
            }
        }
    } => Err(err) => assert_vir_error_msg(err, "cannot read const with mode spec")
}

test_verify_one_file! {
    #[test] pattern_has_both_or_pat_and_if_guard_issue1208 verus_code! {
        fn stuff() {
            let m = match (true, false) {
                (true, a) | (a, false) if a => {
                    // Rust enters this block
                    assert(false); // FAILS
                }
                _ => { }
            };
        }
    //} => Err(err) => assert_one_fails(err)
    } => Err(err) => assert_vir_error_msg(err, "Verus does not currently support a match arm containing both an or-pattern (|) and a match guard")
}

test_verify_one_file! {
    #[test] pattern_with_no_initializer verus_code! {
        struct X { u: u32 }

        struct B { b: bool, x: u32 }
        struct B2 { b: B }

        fn test1() {
            let _: X;

            let (_, _): (X, X);
            let (mut a, mut b): (X, X);

            a = X { u: 20 };
            b = X { u: 23 };

            let X { u: mut ur }: X;
            ur = 20;
            assert(ur == 20);
        }

        fn test2() {
            let _: X;

            let X { u: mut ur }: X;
            ur = 20;
            assert(false); // FAILS
        }

        fn test3() {
            let _: X;

            let (_, _): (X, X);
            let (a, b): (X, X);

            assert(false); // FAILS
        }

        fn test4() {
            let B { b: true | false, x: mut y }: B;

            y = 5;
            assert(y == 5);

            let B2 { b: B { b: true, x: mut x } | B { b: false, x: mut x } }: B2;
            x = 5;
            assert(x == 5);
        }

        fn test5() {
            let B { b: true | false, x: mut y }: B;

            y = 5;
            assert(y == 5);

            let B2 { b: B { b: true, x: mut x } | B { b: false, x: mut x } }: B2;
            x = 5;
            assert(x == 5);

            assert(false); // FAILS
        }
    } => Err(err) => assert_fails(err, 3)
}

test_verify_one_file! {
    #[test] or_pattern_1_disjunct_issue1588 verus_code! {
        enum Foo {
            A,
            B,
        }

        fn test(foo: &Foo) {
            match foo {
                | Foo::A => {
                    assert(foo == Foo::A);
                }
                _ => {
                    assert(foo == Foo::B);
                }
            }
        }

        fn test2(foo: &Foo) {
            match foo {
                | Foo::A => {
                    assert(foo == Foo::A);
                    assert(false); // FAILS
                }
                _ => {
                    assert(foo == Foo::B);
                }
            }
        }

        fn test3(foo: &Foo) {
            match foo {
                | Foo::A => {
                    assert(foo == Foo::A);
                }
                _ => {
                    assert(foo == Foo::B);
                    assert(false); // FAILS
                }
            }
        }
    } => Err(err) => assert_fails(err, 2)
}

test_verify_one_file! {
    #[test] non_exhaustive_spec_ranges verus_code! {
        spec fn check_range2(x: u64) -> bool {
            match x {
                3u64..=5u64 => true,
                7u64..=9u64 => true,
            }
        }
    } => Err(err) => assert_rust_error_msg(err, "non-exhaustive patterns")
}

test_verify_one_file! {
    #[test] non_exhaustive_spec_ranges_nested verus_code! {
        enum Option<A> { Some(A), None }
        spec fn check_range_nested(x: u64, t: Option<u64>) -> bool {
            match x {
                3u64..=5u64 => true,
                7u64..=9u64 => {
                    match t {
                        Option::None => { true }
                    }
                }
            }
        }
    } => Err(err) => assert_rust_error_msgs(err, &[
        "non-exhaustive patterns",
        "non-exhaustive patterns",
    ])
}

test_verify_one_file! {
    #[test] non_exhaustive_in_closure verus_code! {
        spec fn check_match_in_closure2(x: u64) -> spec_fn() -> bool {
            || match x {
                3u64..=5u64 => true,
            }
        }
    } => Err(err) => assert_rust_error_msg(err, "non-exhaustive patterns")
}

test_verify_one_file! {
    #[test] refut_let verus_code! {
        enum Option<A> { Some(A), None }
        spec fn check_refut_let(x: Option<u64>) -> bool {
            let Option::None = x;
            true
        }
    } => Err(err) => assert_rust_error_msg(err, "refutable pattern in local binding")
}

test_verify_one_file! {
    #[test] int_intrinsic_consts_in_patterns verus_code! {
        fn example1(x: u64) {
            let mut b = false;
            match x {
                u64::MIN => { b = true; },
                _ => ()
            }
            assert(b <==> x == 0);
        }

        fn example2(x: u64) {
            let mut b = false;
            match x {
                u64::MAX => { b = true; },
                _ => ()
            }
            assert(b <==> x == 0xffff_ffff_ffff_ffff);
        }

        fn example3(x: i64) {
            let mut b = false;
            match x {
                i64::MAX => { b = true; },
                _ => ()
            }
            assert(b <==> x == 0x7fff_ffff_ffff_ffff);
        }

        fn example4(x: i64) {
            let mut b = false;
            match x {
                i64::MIN => { b = true; },
                _ => ()
            }
            assert(b <==> x == -0x8000_0000_0000_0000);
        }

        fn example5(x: usize) {
            let mut b = false;
            match x {
                usize::MAX => { b = true; },
                _ => ()
            }
            assert(usize::BITS == 64 ==> (b <==> x == 0xffff_ffff_ffff_ffff));
            assert(usize::BITS == 32 ==> (b <==> x == 0xffff_ffff));
        }

        fn example6(x: usize) {
            let mut b = false;
            match x {
                usize::MIN => { b = true; },
                _ => ()
            }
            assert(b <==> x == 0);
        }

        fn example7(x: isize) {
            let mut b = false;
            match x {
                isize::MAX => { b = true; },
                _ => ()
            }
            assert(usize::BITS == 64 ==> (b <==> x == 0x7fff_ffff_ffff_ffff));
            assert(usize::BITS == 32 ==> (b <==> x == 0x7fff_ffff));
        }

        fn example8(x: isize) {
            let mut b = false;
            match x {
                isize::MIN => { b = true; },
                _ => ()
            }
            assert(usize::BITS == 64 ==> (b <==> x == -0x8000_0000_0000_0000));
            assert(usize::BITS == 32 ==> (b <==> x == -0x8000_0000));
        }

        fn example9(x: isize) {
            let mut b = false;
            match x {
                isize::MIN .. isize::MAX => { b = true; },
                _ => ()
            }
            assert(b <==> x != isize::MAX);
        }

        spec fn s1(x: isize) -> bool {
            match x {
                isize::MIN => true,
                _ => false,
            }
        }

        fn spec_example1(x: isize) {
            assert(s1(x) <==> x == isize::MIN);
        }

        spec fn s2(x: isize) -> bool {
            match x {
                isize::MIN .. isize::MAX => true,
                _ => false,
            }
        }

        fn spec_example2(x: isize) {
            assert(s2(x) <==> x != isize::MAX);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] assoc_consts_in_patterns verus_code! {
        struct X { }
        impl X {
            const SOME_CONST: u64 = 13;
        }

        fn test(x: u64) {
            let mut b = false;
            match x {
                X::SOME_CONST => { b = true; }
                _ => { }
            }
            assert(b <==> x == 13);
        }

        spec fn s1(x: u64) -> bool {
            match x {
                X::SOME_CONST => true,
                _ => false,
            }
        }

        fn test2(x: u64) {
            assert(s1(x) <==> x == 13);
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] let_decl_with_uninhabited_ghost_field_issue1764 verus_code! {
        use vstd::prelude::*;

        #[verifier::external_body]
        tracked struct False {
        }

        axiom fn false_from_False(tracked f: False)
            ensures false;

        // Since Rust 1.100, `std::convert::Infallible` is an alias for `!`,
        // so we use a user-defined uninhabited type instead.
        #[verifier::external]
        enum Uninhabited {}

        #[verifier::external_type_specification]
        #[verifier::external_body]
        struct ExUninhabited(Uninhabited);

        tracked enum Enum {
            GhostNvr { ghost ghost_never: Uninhabited },
            TrackedNvr { tracked tracked_never: False },
        }

        proof fn test()
            ensures false
        {
            let tracked e = Enum::GhostNvr { ghost_never: arbitrary() };
            let tracked Enum::TrackedNvr { tracked_never } = e; // FAILS
            false_from_False(tracked_never);
        }
    } => Err(err) => {
        assert!(err.errors[0].message.contains("unable to prove this pattern will successfully match"));
        assert_fails(err, 1);
    }
}

test_verify_one_file! {
    #[test] match_with_uninhabited_ghost_field_issue1764 verus_code! {
        use vstd::prelude::*;

        #[verifier::external_body]
        tracked struct False {
        }

        axiom fn false_from_False(tracked f: False)
            ensures false;

        // Since Rust 1.100, `std::convert::Infallible` is an alias for `!`,
        // so we use a user-defined uninhabited type instead.
        #[verifier::external]
        enum Uninhabited {}

        #[verifier::external_type_specification]
        #[verifier::external_body]
        struct ExUninhabited(Uninhabited);

        tracked enum Enum {
            GhostNvr { ghost ghost_never: Uninhabited },
            TrackedNvr { tracked tracked_never: False },
        }

        proof fn test2()
            ensures false
        {
            let tracked e = Enum::GhostNvr { ghost_never: arbitrary() };
            match e {
                Enum::TrackedNvr { tracked_never } => { // FAILS
                    false_from_False(tracked_never);
                }
            }
        }
} => Err(err) => {
        assert!(err.errors[0].message.contains("unable to prove this pattern will successfully match"));
        assert_fails(err, 1);
    }
}

test_verify_one_file! {
    #[test] ref_patterns verus_code! {
        fn test(x: &u64) {
            match x {
                &y => { assert(x == y); }
            }
        }

        fn test2(x: &mut u64) {
            match x {
                &mut y => { assert(*x == y); }
            }
        }
    } => Ok(())
}

test_verify_one_file! {
    #[test] float_patterns verus_code! {
        const ZERO: f64 = 0.0;
        const NEG_ZERO: f64 = -0.0;

        struct X { }

        impl X {
            const ZERO: f64 = 0.0;
        }

        fn matches_zero(x: f64) -> (r: bool)
            ensures x == NEG_ZERO ==> !r // should fail
        {
            match x {
                ZERO => true,
                _ => false,
            }
        }

        fn matches_zero_lit(x: f64) -> (r: bool)
            ensures x == NEG_ZERO ==> !r // should fail
        {
            match x {
                0.0 => true,
                _ => false,
            }
        }

        fn matches_zero_assoc_const(x: f64) -> (r: bool)
            ensures x == NEG_ZERO ==> !r // should fail
        {
            match x {
                X::ZERO => true,
                _ => false,
            }
        }
    } => Err(err) => assert_vir_error_msgs(err, &[
        "equality-testing this type in a pattern: f64",
        "equality-testing this type in a pattern: f64",
        "equality-testing this type in a pattern: f64",
    ])
}

test_verify_one_file! {
    #[test] ghost_field_of_never_type verus_code! {
        // Since Rust 1.100, `std::convert::Infallible` is an alias for `!`.
        // A ghost field of type `!` must not allow us to prove false.
        use vstd::prelude::*;

        tracked enum Enum {
            GhostNvr { ghost ghost_never: std::convert::Infallible },
            Other,
        }

        proof fn test(tracked e: Enum)
            ensures false
        {
            let tracked Enum::Other = e;
        }
    } => Err(err) => assert_vir_error_msg(err, "never-to-any coercion is not allowed in spec mode")
}

test_verify_one_file! {
    #[test] deref_patterns_box verus_code! {
        use vstd::prelude::*;

        enum Tree {
            Leaf,
            Node(Box<Tree>, Box<Tree>),
        }

        fn explicit_deref(t: Tree) -> (r: bool)
            ensures r == (t matches Tree::Node(l, _) && *l == Tree::Leaf)
        {
            match t {
                Tree::Node(deref!(Tree::Leaf), _) => true,
                _ => false,
            }
        }

        fn implicit_deref(t: Tree) -> (r: bool)
            ensures r == (t matches Tree::Node(l, _) && *l == Tree::Leaf)
        {
            match t {
                Tree::Node(Tree::Leaf, _) => true,
                _ => false,
            }
        }

        fn implicit_deref_fails(t: Tree) {
            match t {
                Tree::Node(Tree::Leaf, _) => {
                    assert(false); // FAILS
                }
                _ => {}
            }
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test] explicit_deref_pattern_rc_unsupported verus_code! {
        use std::rc::Rc;

        fn test(r: Rc<u8>) {
            match r {
                deref!(_) => {}
            }
        }
    } => Err(err) => assert_vir_error_msg(err, "deref patterns on types other than Box")
}

test_verify_one_file! {
    #[test] implicit_deref_pattern_rc_unsupported verus_code! {
        use std::rc::Rc;

        fn test(r: Rc<Option<u8>>) {
            match r {
                Some(_) => {}
                None => {}
            }
        }
    } => Err(err) => assert_vir_error_msg(err, "overloaded deref in pattern")
}

test_verify_one_file! {
    #[test] const_patterns_derived_partial_eq verus_code! {
        use vstd::prelude::*;
        use core::marker::PhantomData;

        #[derive(PartialEq, Eq)]
        pub enum E { A, B(u8) }
        const EB: E = E::B(3);

        #[derive(PartialEq, Eq)]
        pub struct G { pub a: u8, pub p: PhantomData<u8> }
        const C: G = G { a: 1, p: PhantomData };

        fn m(e: E) -> (r: bool)
            ensures r == (e == E::B(3))
        {
            match e { EB => true, _ => false }
        }

        fn n(v: G) -> (r: bool)
            ensures r == (v.a == 1)
        {
            match v { C => true, _ => false }
        }

        fn s(x: &str) -> u8 {
            match x { "abc" => 1, _ => 0 }
        }

        fn wrong(e: E) -> (r: bool)
            ensures r == (e == E::B(4)) // FAILS
        {
            match e { EB => true, _ => false }
        }
    } => Err(err) => assert_one_fails(err)
}

test_verify_one_file! {
    #[test] nested_float_patterns verus_code! {
        use vstd::prelude::*;
        #[derive(PartialEq)]
        pub struct F { pub x: f64 }
        const ZF: F = F { x: 0.0 };
        const ZO: Option<f64> = Some(0.0);
        const ZT: (u8, f32) = (1, 0.0);
        const ZB: Option<Box<f64>> = None;

        fn f(v: F) -> bool { match v { ZF => true, _ => false } }
        fn o(v: Option<f64>) -> bool { match v { ZO => true, _ => false } }
        fn t(v: (u8, f32)) -> bool { match v { ZT => true, _ => false } }
        fn b(v: Option<Box<f64>>) -> bool { match v { ZB => true, _ => false } }
    } => Err(err) => assert_vir_error_msgs(err, &[
        "equality-testing this type in a pattern: F",
        "equality-testing this type in a pattern: std::option::Option<f64>",
        "equality-testing this type in a pattern: (u8, f32)",
        "equality-testing this type in a pattern: std::option::Option<std::boxed::Box<f64, std::alloc::Global>>",
    ])
}

test_verify_one_file! {
    #[test] ghost_field_patterns verus_code! {
        #[derive(PartialEq, Eq)]
        pub struct S { pub b: u8, pub ghost a: u8 }
        const C: S = S { b: 0, a: 5 };

        fn m(s: S) -> (r: bool)
            ensures r ==> s.a == 5
        {
            match s { C => true, _ => false }
        }

        #[derive(PartialEq, Eq)]
        pub enum T<A: 'static> { Leaf(A), Node(&'static T<(A, A)>) }
        const L: T<u8> = T::Leaf(0);

        fn n(v: T<u8>) -> bool { match v { L => true, _ => false } }
    } => Err(err) => assert_vir_error_msgs(err, &[
        "equality-testing this type in a pattern: S",
        "equality-testing this type in a pattern: T<u8>",
    ])
}

test_verify_one_file! {
    #[test] external_body_patterns verus_code! {
        #[verifier::external_body]
        #[derive(PartialEq, Eq)]
        pub struct S { x: u8 }
        #[verifier::external_body]
        const C: S = S { x: 1 };

        fn m(s: S) { match s { C => {} _ => {} } }

        #[derive(PartialEq, Eq)]
        pub struct W { s: S }
        #[verifier::external_body]
        const D: W = W { s: S { x: 1 } };

        fn n(w: W) { match w { D => {} _ => {} } }
    } => Err(err) => assert_vir_error_msgs(err, &[
        "constant patterns are not supported for opaque (external_body) datatypes",
        "constant patterns are not supported for opaque (external_body) datatypes",
    ])
}

test_verify_one_file! {
    #[test] external_body_structural_patterns verus_code! {
        #[verifier::external_body]
        #[derive(PartialEq, Eq, Structural)]
        pub struct S { x: u8 }
        #[verifier::external_body]
        const C: S = S { x: 1 };

        fn m(s: S) { match s { C => {} _ => {} } }
    } => Ok(())
}

test_verify_one_file! {
    #[test] recursive_type_patterns verus_code! {
        use vstd::prelude::*;

        #[derive(PartialEq, Eq)]
        pub struct BinaryTree {
            pub left: Option<Box<BinaryTree>>,
            pub right: Option<Box<BinaryTree>>,
        }
        const LEAF: BinaryTree = BinaryTree { left: None, right: None };

        fn m(t: BinaryTree) -> (r: bool)
            ensures r ==> t.left is None
        {
            match t { LEAF => true, _ => false }
        }
    } => Ok(())
}
