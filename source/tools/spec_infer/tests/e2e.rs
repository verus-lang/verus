//! End-to-end tests: run the tool on a source file and check the edited source and the report.

use rust_verify_test_macros::verus_code_str;
use spec_infer_lib::{Check, Config, FunctionReport, Report, Status};
use std::path::PathBuf;

fn verus_path() -> PathBuf {
    let manifest_dir = PathBuf::from(std::env::var("CARGO_MANIFEST_DIR").unwrap());
    let target = manifest_dir.join("../../target-verus");
    let release = target.join("release/verus");
    if release.exists() { release } else { target.join("debug/verus") }
}

const VERUS_ARGS: &[&str] = &["--crate-type=lib"];

/// Run the tool on `source` in a temporary directory. Returns the report and the edited source.
fn infer(source: &str) -> (Report, String) {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("test.rs");
    std::fs::write(&path, source).unwrap();
    let config = Config {
        verus: verus_path(),
        file: path.clone(),
        verus_args: VERUS_ARGS.iter().map(|s| s.to_string()).collect(),
    };
    let report = spec_infer_lib::run(&config).unwrap();
    (report, std::fs::read_to_string(&path).unwrap())
}

fn get<'a>(report: &'a Report, name: &str) -> &'a FunctionReport {
    report
        .functions
        .iter()
        .find(|f| f.name == format!("crate::{}", name))
        .unwrap_or_else(|| panic!("no report for {}", name))
}

fn assert_applied(report: &Report, name: &str, round: usize) {
    let f = get(report, name);
    assert_eq!(f.status, Status::Applied, "{}", name);
    assert_eq!(f.round, Some(round), "{}", name);
    assert_eq!(f.check, Some(Check::Verified), "{}: {:?}", name, f.errors);
}

const SINGLE_FUNCTION_INPUT: &str = verus_code_str! {
    use vstd::prelude::*;

    fn f(a: u8, b: u8, v: &Vec<u8>) -> u8 {
        let s = a + b;
        if s < 10 { v[s as usize] } else { s }
    }
};

const SINGLE_FUNCTION_EXPECTED: &str = verus_code_str! {
    use vstd::prelude::*;

    fn f(a: u8, b: u8, v: &Vec<u8>) -> u8
        requires
            a + b <= u8::MAX,
            a + b < 10 ==> a + b < v@.len(),
        returns
            (if a + b < 10 { v@[a + b] as int } else { a + b }) as u8,
    {
        let s = a + b;
        if s < 10 { v[s as usize] } else { s }
    }
};

#[test]
fn single_function() {
    let (report, source) = infer(SINGLE_FUNCTION_INPUT);
    assert_eq!(report.rounds, 1);
    assert_applied(&report, "f", 1);
    assert_eq!(source, SINGLE_FUNCTION_EXPECTED);
}

const TWO_LEVELS_INPUT: &str = verus_code_str! {
    use vstd::prelude::*;

    fn add_one(a: u8) -> u8 {
        a + 1
    }

    fn twice(a: u8) -> u8 {
        let x = add_one(a);
        add_one(x)
    }
};

const TWO_LEVELS_EXPECTED: &str = verus_code_str! {
    use vstd::prelude::*;

    fn add_one(a: u8) -> u8
        requires
            a + 1 <= u8::MAX,
        returns
            (a + 1) as u8,
    {
        a + 1
    }

    fn twice(a: u8) -> u8
        requires
            a + 1 <= 255,
            (a + 1) as u8 + 1 <= 255,
        returns
            ((a + 1) as u8 + 1) as u8,
    {
        let x = add_one(a);
        add_one(x)
    }
};

#[test]
fn two_levels() {
    let (report, source) = infer(TWO_LEVELS_INPUT);
    assert_eq!(report.rounds, 2);
    assert_applied(&report, "add_one", 1);
    assert_applied(&report, "twice", 2);
    assert_eq!(source, TWO_LEVELS_EXPECTED);
}

const THREE_LEVELS_INPUT: &str = verus_code_str! {
    use vstd::prelude::*;

    fn inc(a: u8) -> u8 { a + 1 }

    fn double(a: u8) -> u8 { a * 2 }

    fn inc_then_double(a: u8) -> u8 {
        let x = inc(a);
        double(x)
    }

    fn top(a: u8, b: u8) -> u8 {
        if a < b { inc_then_double(a) } else { inc(b) }
    }
};

const THREE_LEVELS_EXPECTED: &str = verus_code_str! {
    use vstd::prelude::*;

    fn inc(a: u8) -> u8
        requires
            a + 1 <= u8::MAX,
        returns
            (a + 1) as u8,
    { a + 1 }

    fn double(a: u8) -> u8
        requires
            a * 2 <= u8::MAX,
        returns
            (a * 2) as u8,
    { a * 2 }

    fn inc_then_double(a: u8) -> u8
        requires
            a + 1 <= 255,
            (a + 1) as u8 * 2 <= 255,
        returns
            ((a + 1) as u8 * 2) as u8,
    {
        let x = inc(a);
        double(x)
    }

    fn top(a: u8, b: u8) -> u8
        requires
            a < b ==> a + 1 <= 255 && (a + 1) as u8 * 2 <= 255,
            a >= b ==> b + 1 <= 255,
        returns
            if a < b { ((a + 1) as u8 * 2) as u8 } else { (b + 1) as u8 },
    {
        if a < b { inc_then_double(a) } else { inc(b) }
    }
};

#[test]
fn three_levels_() {
    let (report, source) = infer(THREE_LEVELS_INPUT);
    assert_eq!(report.rounds, 3);
    assert_applied(&report, "inc", 1);
    assert_applied(&report, "double", 1);
    assert_applied(&report, "inc_then_double", 2);
    assert_applied(&report, "top", 3);
    assert_eq!(source, THREE_LEVELS_EXPECTED);
}

const FOUR_LEVELS_INPUT: &str = verus_code_str! {
    use vstd::prelude::*;

    fn level4(a: u8) -> u8 { level3(a) }

    fn level3(a: u8) -> u8 { level2(a) }

    fn level2(a: u8) -> u8 { level1(a) }

    fn level1(a: u8) -> u8 { a + 1 }
};

const FOUR_LEVELS_EXPECTED: &str = verus_code_str! {
    use vstd::prelude::*;

    fn level4(a: u8) -> u8
        requires
            a + 1 <= 255,
        returns
            (a + 1) as u8,
    { level3(a) }

    fn level3(a: u8) -> u8
        requires
            a + 1 <= 255,
        returns
            (a + 1) as u8,
    { level2(a) }

    fn level2(a: u8) -> u8
        requires
            a + 1 <= 255,
        returns
            (a + 1) as u8,
    { level1(a) }

    fn level1(a: u8) -> u8
        requires
            a + 1 <= u8::MAX,
        returns
            (a + 1) as u8,
    { a + 1 }
};

#[test]
fn four_levels() {
    let (report, source) = infer(FOUR_LEVELS_INPUT);
    assert_eq!(report.rounds, 4);
    assert_applied(&report, "level1", 1);
    assert_applied(&report, "level2", 2);
    assert_applied(&report, "level3", 3);
    assert_applied(&report, "level4", 4);
    assert_eq!(source, FOUR_LEVELS_EXPECTED);
}

const UNSUPPORTED_CALLEE_INPUT: &str = verus_code_str! {
    use vstd::prelude::*;

    fn count(n: u8) -> u8 {
        let mut i = 0;
        while i < n
            invariant i <= n,
            decreases n - i,
        {
            i = i + 1;
        }
        i
    }

    fn calls_count(n: u8) -> u8 { count(n) }

    fn above(n: u8) -> u8 { calls_count(n) }
};

#[test]
fn unsupported_callee() {
    let (report, source) = infer(UNSUPPORTED_CALLEE_INPUT);
    assert_eq!(report.rounds, 0);
    assert_eq!(source, UNSUPPORTED_CALLEE_INPUT);
    let count = get(&report, "count");
    assert_eq!(count.status, Status::Unsupported);
    assert_eq!(count.reason.as_deref(), Some("loop"));
    let calls_count = get(&report, "calls_count");
    assert_eq!(calls_count.status, Status::Blocked);
    assert_eq!(calls_count.blocked_on, ["crate::count"]);
    let above = get(&report, "above");
    assert_eq!(above.status, Status::Blocked);
    assert_eq!(above.blocked_on, ["crate::calls_count"]);
}

const ALREADY_SPECIFIED_CALLEE_INPUT: &str = verus_code_str! {
    use vstd::prelude::*;

    fn helper(a: u8) -> (r: u8)
        requires a < 100,
        ensures r == a + 1,
    { a + 1 }

    fn caller(a: u8) -> u8 { helper(a) }
};

const ALREADY_SPECIFIED_CALLEE_EXPECTED: &str = verus_code_str! {
    use vstd::prelude::*;

    fn helper(a: u8) -> (r: u8)
        requires a < 100,
        ensures r == a + 1,
    { a + 1 }

    fn caller(a: u8) -> u8
        requires
            a < 100,
        ensures
            a + 1 <= u8::MAX,
        returns
            (a + 1) as u8,
    { helper(a) }
};

#[test]
fn already_specified_callee() {
    let (report, source) = infer(ALREADY_SPECIFIED_CALLEE_INPUT);
    assert_eq!(report.rounds, 1);
    assert_eq!(get(&report, "helper").status, Status::AlreadySpecified);
    assert_applied(&report, "caller", 1);
    assert_eq!(source, ALREADY_SPECIFIED_CALLEE_EXPECTED);
}

const CALLEE_WITH_NO_CLAUSES_INPUT: &str = verus_code_str! {
    use vstd::prelude::*;

    fn noop(a: u8) { }

    fn calls_noop(a: u8) -> u8 { noop(a); a }
};

const CALLEE_WITH_NO_CLAUSES_EXPECTED: &str = verus_code_str! {
    use vstd::prelude::*;

    fn noop(a: u8) { }

    fn calls_noop(a: u8) -> u8
        returns
            a,
    { noop(a); a }
};

#[test]
fn callee_with_no_clauses() {
    let (report, source) = infer(CALLEE_WITH_NO_CLAUSES_INPUT);
    assert_eq!(report.rounds, 2);
    assert_applied(&report, "noop", 1);
    assert_applied(&report, "calls_noop", 2);
    assert_eq!(source, CALLEE_WITH_NO_CLAUSES_EXPECTED);
}

const TRIGGER_REJECTED_INPUT: &str = verus_code_str! {
    use vstd::prelude::*;

    fn bounded(a: u8) -> (r: u8)
        ensures r <= a,
    { a / 2 }

    fn calls_bounded(a: u8) -> u8 {
        let x = bounded(a);
        255 - x
    }

    fn above(a: u8) -> u8 { calls_bounded(a) }

    fn other(a: u8) -> u8 { a + 1 }
};

const TRIGGER_REJECTED_EXPECTED: &str = verus_code_str! {
    use vstd::prelude::*;

    fn bounded(a: u8) -> (r: u8)
        ensures r <= a,
    { a / 2 }

    fn calls_bounded(a: u8) -> (ret: u8)
        requires
            forall|r1: u8| r1 <= a ==> 0 <= 255 - r1 && 255 - r1 <= u8::MAX,
        ensures
            exists|r1: u8| r1 <= a && ret == 255 - r1,
    {
        let x = bounded(a);
        255 - x
    }

    fn above(a: u8) -> u8 { calls_bounded(a) }

    fn other(a: u8) -> u8
        requires
            a + 1 <= u8::MAX,
        returns
            (a + 1) as u8,
    { a + 1 }
};

#[test]
fn trigger_rejected() {
    let (report, source) = infer(TRIGGER_REJECTED_INPUT);
    assert_eq!(report.rounds, 1);
    let calls_bounded = get(&report, "calls_bounded");
    assert_eq!(calls_bounded.status, Status::Applied);
    assert_eq!(calls_bounded.check, Some(Check::Failed));
    assert_eq!(calls_bounded.errors.len(), 1);
    assert!(calls_bounded.errors[0].contains("could not automatically infer triggers"));
    let above = get(&report, "above");
    assert_eq!(above.status, Status::Blocked);
    assert_eq!(above.blocked_on, ["crate::calls_bounded"]);
    assert_applied(&report, "other", 1);
    assert_eq!(source, TRIGGER_REJECTED_EXPECTED);
}

#[test]
fn trait_postcondition_not_met() {
    // vstd gives `From::from` a postcondition that holds only of types that say what their
    // conversion is. The error is reported at that postcondition, in vstd, and names the
    // function as the place that does not meet it.
    let (report, _) = infer(verus_code_str! {
        use vstd::prelude::*;

        struct W(u8);

        impl From<u8> for W {
            fn from(x: u8) -> W { W(x) }
        }
    });
    // Verus names the function by its `impl` block.
    let from = report.functions.iter().find(|f| f.name.ends_with("::from")).unwrap();
    assert_eq!(from.status, Status::Applied);
    assert_eq!(from.check, Some(Check::Failed));
    assert_eq!(from.errors, ["postcondition not satisfied"]);
}

const CROSS_MODULE_INPUT: &str = verus_code_str! {
    use vstd::prelude::*;

    struct S { x: u8 }

    impl S {
        fn get(&self) -> u8 { self.x }
    }

    mod m {
        use vstd::prelude::*;

        pub fn inc(a: u8) -> u8 { a + 1 }
    }

    fn uses_mod(a: u8) -> u8 { m::inc(a) }
};

const CROSS_MODULE_EXPECTED: &str = verus_code_str! {
    use vstd::prelude::*;

    struct S { x: u8 }

    impl S {
        fn get(&self) -> u8
            returns
                self.x,
        { self.x }
    }

    mod m {
        use vstd::prelude::*;

        pub fn inc(a: u8) -> u8
            requires
                a + 1 <= u8::MAX,
            returns
                (a + 1) as u8,
        { a + 1 }
    }

    fn uses_mod(a: u8) -> u8
        requires
            a + 1 <= 255,
        returns
            (a + 1) as u8,
    { m::inc(a) }
};

#[test]
fn cross_module() {
    let (report, source) = infer(CROSS_MODULE_INPUT);
    assert_eq!(report.rounds, 2);
    assert_applied(&report, "m::inc", 1);
    assert_applied(&report, "uses_mod", 2);
    let get_method = report.functions.iter().find(|f| f.name.ends_with("::get")).unwrap();
    assert_eq!(get_method.status, Status::Applied);
    assert_eq!(get_method.check, Some(Check::Verified));
    assert_eq!(source, CROSS_MODULE_EXPECTED);
}

const PRIVATE_FIELDS_INPUT: &str = verus_code_str! {
    use vstd::prelude::*;

    pub mod m {
        use vstd::prelude::*;

        pub struct Counter<T> { count: u8, item: T }

        enum Mode { Off, On(u8) }

        pub struct Switch { mode: Mode }

        impl<T> Counter<T> {
            pub fn count(&self) -> u8 { self.count }

            pub fn item_if_counted(&self) -> Option<&T> {
                if self.count() > 0 { Some(&self.item) } else { None }
            }
        }

        impl Switch {
            pub fn off() -> Switch { Switch { mode: Mode::Off } }

            pub fn level(&self) -> u8 {
                match self.mode { Mode::On(level) => level, Mode::Off => 0 }
            }
        }
    }
};

const PRIVATE_FIELDS_EXPECTED: &str = verus_code_str! {
    use vstd::prelude::*;

    pub mod m {
        use vstd::prelude::*;

        pub struct Counter<T> { count: u8, item: T }

        // Spec functions added by spec_infer: a public specification cannot name private fields.
        impl<T> Counter<T> {
            /// The field `count`. Automatically generated by `spec_infer`.
            pub closed spec fn spec_count(&self) -> u8 {
                self.count
            }

            /// The field `item`. Automatically generated by `spec_infer`.
            pub closed spec fn spec_item(&self) -> T {
                self.item
            }
        }

        enum Mode { Off, On(u8) }

        // Spec functions added by spec_infer: a public specification cannot name private fields.
        impl Mode {
            /// A value with the given fields. Automatically generated by `spec_infer`.
            pub closed spec fn spec_off() -> Self {
                Self::Off
            }

            /// The field `0` of `On`. Automatically generated by `spec_infer`.
            pub closed spec fn spec_on_0(&self) -> u8 {
                self->On_0
            }
        }

        pub struct Switch { mode: Mode }

        // Spec functions added by spec_infer: a public specification cannot name private fields.
        impl Switch {
            /// A value with the given fields. Automatically generated by `spec_infer`.
            pub closed spec fn spec_new(mode: Mode) -> Self {
                Self { mode }
            }

            /// The field `mode`. Automatically generated by `spec_infer`.
            pub closed spec fn spec_mode(&self) -> Mode {
                self.mode
            }
        }

        impl<T> Counter<T> {
            pub fn count(&self) -> u8
                returns
                    self.spec_count(),
            { self.count }

            pub fn item_if_counted(&self) -> Option<&T>
                returns
                    if self.spec_count() > 0 { Some::<&T>(&self.spec_item()) } else { None::<&T> },
            {
                if self.count() > 0 { Some(&self.item) } else { None }
            }
        }

        impl Switch {
            pub fn off() -> Switch
                returns
                    crate::m::Switch::spec_new(crate::m::Mode::spec_off()),
            { Switch { mode: Mode::Off } }

            pub fn level(&self) -> u8
                returns
                    if self.spec_mode() is On { self.spec_mode().spec_on_0() } else { 0 },
            {
                match self.mode { Mode::On(level) => level, Mode::Off => 0 }
            }
        }
    }
};

#[test]
fn private_fields() {
    let (report, source) = infer(PRIVATE_FIELDS_INPUT);
    assert_eq!(report.rounds, 2);
    // Methods are reported under the crate's name.
    let assert_method_applied = |name: &str, round: usize| {
        let f = report.functions.iter().find(|f| f.name.ends_with(name)).unwrap();
        assert_eq!(f.status, Status::Applied, "{}", name);
        assert_eq!(f.round, Some(round), "{}", name);
        assert_eq!(f.check, Some(Check::Verified), "{}: {:?}", name, f.errors);
    };
    assert_method_applied("::Counter::count", 1);
    assert_method_applied("::Switch::off", 1);
    assert_method_applied("::Switch::level", 1);
    // In the second round the block of `Counter` gains `spec_item`.
    assert_method_applied("::Counter::item_if_counted", 2);
    assert_eq!(source, PRIVATE_FIELDS_EXPECTED);
}

const PRIVATE_REFERENCE_FIELD_INPUT: &str = verus_code_str! {
    use vstd::prelude::*;

    pub mod m {
        use vstd::prelude::*;

        pub struct Cursor<'a> { target: &'a mut u8 }

        impl<'a> Cursor<'a> {
            pub fn new(target: &'a mut u8) -> Cursor<'a> { Cursor { target } }

            pub fn set(self, x: u8) { *self.target = x; }
        }
    }

    pub fn set_through_cursor(x: &mut u8) { m::Cursor::new(x).set(1); }
};

const PRIVATE_REFERENCE_FIELD_EXPECTED: &str = verus_code_str! {
    use vstd::prelude::*;

    pub mod m {
        use vstd::prelude::*;

        pub struct Cursor<'a> { target: &'a mut u8 }

        // Spec functions added by spec_infer: a public specification cannot name private fields.
        impl<'a> Cursor<'a> {
            /// The value that the field `target` points to. Automatically generated by `spec_infer`.
            pub closed spec fn spec_target(&self) -> u8 {
                *self.target
            }

            /// The final value that the field `target` points to. Automatically generated by `spec_infer`.
            #[verifier::prophetic]
            pub closed spec fn spec_target_final(&self) -> u8 {
                *final(self.target)
            }
        }

        impl<'a> Cursor<'a> {
            pub fn new(target: &'a mut u8) -> (ret: Cursor<'a>)
                ensures
                    ret.spec_target() == *old(target),
                    *final(target) == ret.spec_target_final(),
            { Cursor { target } }

            pub fn set(self, x: u8)
                ensures
                    self.spec_target_final() == x,
            { *self.target = x; }
        }
    }

    pub fn set_through_cursor(x: &mut u8)
        ensures
            exists|r2: crate::m::Cursor| *final(x) == r2.spec_target_final() && (r2.spec_target() == *old(x) && r2.spec_target_final() == 1),
    { m::Cursor::new(x).set(1); }
};

#[test]
fn private_reference_field() {
    let (report, source) = infer(PRIVATE_REFERENCE_FIELD_INPUT);
    // A private field that is a reference gets a spec function for what it points to and a
    // prophetic one for what it points to when its borrow ends. The caller, in the second
    // round, is specified through them.
    assert_eq!(report.rounds, 2);
    for f in report.functions.iter() {
        assert_eq!(f.check, Some(Check::Verified), "{}: {:?}", f.name, f.errors);
    }
    assert_eq!(source, PRIVATE_REFERENCE_FIELD_EXPECTED);
}

const CRATE_VISIBLE_FIELD_INPUT: &str = verus_code_str! {
    use vstd::prelude::*;

    pub mod list {
        pub struct List { pub(crate) len: u8 }

        impl List {
            pub fn len(&self) -> u8 { self.len }
        }
    }

    pub mod build {
        use super::list::List;

        pub fn empty() -> List { List { len: 0 } }

        pub fn empty_len() -> u8 { empty().len() }
    }
};

const CRATE_VISIBLE_FIELD_EXPECTED: &str = verus_code_str! {
    use vstd::prelude::*;

    pub mod list {
        pub struct List { pub(crate) len: u8 }

        // Spec functions added by spec_infer: a public specification cannot name private fields.
        impl List {
            /// The field `len`. Automatically generated by `spec_infer`.
            pub open(crate) spec fn spec_len(&self) -> u8 {
                self.len
            }

            /// A value with the given fields. Automatically generated by `spec_infer`.
            pub open(crate) spec fn spec_new(len: u8) -> Self {
                Self { len }
            }
        }

        impl List {
            pub fn len(&self) -> u8
                returns
                    self.spec_len(),
            { self.len }
        }
    }

    pub mod build {
        use super::list::List;

        pub fn empty() -> List
            returns
                crate::list::List::spec_new(0),
        { List { len: 0 } }

        pub fn empty_len() -> u8
            returns
                0u8,
        { empty().len() }
    }
};

#[test]
fn crate_visible_field() {
    let (report, source) = infer(CRATE_VISIBLE_FIELD_INPUT);
    // The fields are visible in the whole crate, so the spec functions are open there:
    // another module can build a value and prove what the functions say of it.
    for f in report.functions.iter() {
        assert_eq!(f.check, Some(Check::Verified), "{}: {:?}", f.name, f.errors);
    }
    assert_eq!(source, CRATE_VISIBLE_FIELD_EXPECTED);
}

const TRAIT_METHOD_IMPLEMENTATION_INPUT: &str = verus_code_str! {
    use vstd::prelude::*;

    pub trait Shape {
        fn area(&self, scale: u8) -> u8;
    }

    pub struct Square { pub side: u8 }

    impl Shape for Square {
        fn area(&self, scale: u8) -> u8 { self.side * scale }
    }

    fn square_area(s: &Square) -> u8 { s.area(2) }

    fn any_area<T: Shape>(s: &T) -> u8 { s.area(2) }
};

const TRAIT_METHOD_IMPLEMENTATION_EXPECTED: &str = verus_code_str! {
    use vstd::prelude::*;

    pub trait Shape {
        /// What an implementation requires of a call to `area`. Automatically generated by `spec_infer`.
        open spec fn area_requires(&self, scale: u8) -> bool {
            true
        }

        fn area(&self, scale: u8) -> u8
            requires
                Self::area_requires(self, scale),
        ;
    }

    pub struct Square { pub side: u8 }

    impl Shape for Square {
        /// What this implementation requires of a call to `area`. Automatically generated by `spec_infer`.
        open spec fn area_requires(&self, scale: u8) -> bool {
            self.side * scale <= u8::MAX
        }

        fn area(&self, scale: u8) -> u8
            returns
                (self.side * scale) as u8,
        { self.side * scale }
    }

    fn square_area(s: &Square) -> u8
        requires
            s.side * 2 <= 255,
        returns
            (s.side * 2) as u8,
    { s.area(2) }

    fn any_area<T: Shape>(s: &T) -> (ret: u8)
        requires
            <T as crate::Shape>::area_requires(s, 2),
        ensures
            call_ensures(<T as crate::Shape>::area, (s, 2), ret),
    { s.area(2) }
};

#[test]
fn trait_method_implementation() {
    let (report, source) = infer(TRAIT_METHOD_IMPLEMENTATION_INPUT);
    // Verus takes the preconditions of an implementation's method from the trait. The trait's
    // `area` first gets one that each implementation states, in the spec function
    // `area_requires`; the implementation for `Square` then states its own there.
    // A call on a `Square` runs that implementation, which is specified first. A call on a
    // type parameter requires and ensures what the implementation that runs does.
    assert_eq!(source, TRAIT_METHOD_IMPLEMENTATION_EXPECTED);
    let area = report.functions.iter().find(|f| f.name.ends_with("Square::area")).unwrap();
    assert_eq!(area.requires_fn.as_deref(), Some("area_requires"));
    assert_applied(&report, "any_area", 1);
    assert_applied(&report, "square_area", 2);
}

const TRAIT_METHOD_UNKNOWN_PRECONDITION_INPUT: &str = verus_code_str! {
    use vstd::prelude::*;

    pub trait Shape {
        fn area(&self, scale: u8) -> u8;
    }

    pub struct Square { pub side: u8 }

    impl Shape for Square {
        fn area(&self, scale: u8) -> u8 {
            let mut i = 0;
            while i < scale decreases scale - i { i += 1; }
            self.side
        }
    }

    pub struct Dot;

    impl Shape for Dot {
        /// What this implementation requires of a call to `area` could not be inferred. Automatically generated by `spec_infer`.
        open spec fn area_requires(&self, scale: u8) -> bool {
            false
        }

        fn area(&self, scale: u8) -> u8 { 1 }
    }

    fn square_area(s: &Square) -> u8 { s.area(2) }
};

const TRAIT_METHOD_UNKNOWN_PRECONDITION_EXPECTED: &str = verus_code_str! {
    use vstd::prelude::*;

    pub trait Shape {
        /// What an implementation requires of a call to `area`. Automatically generated by `spec_infer`.
        open spec fn area_requires(&self, scale: u8) -> bool {
            true
        }

        fn area(&self, scale: u8) -> u8
            requires
                Self::area_requires(self, scale),
        ;
    }

    pub struct Square { pub side: u8 }

    impl Shape for Square {
        /// What this implementation requires of a call to `area` could not be inferred. Automatically generated by `spec_infer`.
        open spec fn area_requires(&self, scale: u8) -> bool {
            false
        }

        fn area(&self, scale: u8) -> u8 {
            let mut i = 0;
            while i < scale decreases scale - i { i += 1; }
            self.side
        }
    }

    pub struct Dot;

    impl Shape for Dot {
        fn area(&self, scale: u8) -> u8
            returns
                1u8,
        { 1 }
    }

    fn square_area(s: &Square) -> u8 { s.area(2) }
};

#[test]
fn trait_method_unknown_precondition() {
    let (report, source) = infer(TRAIT_METHOD_UNKNOWN_PRECONDITION_INPUT);
    // The loop keeps `Square::area` from getting a specification, so what it requires is not
    // known: its `area_requires` says `false`, and no call to it can be verified. Its caller
    // stays without a specification. `Dot::area` had such a function from an earlier run;
    // it requires nothing, so the trait's `true` holds for it again.
    assert_eq!(source, TRAIT_METHOD_UNKNOWN_PRECONDITION_EXPECTED);
    let area = report.functions.iter().find(|f| f.name.ends_with("Square::area")).unwrap();
    assert_eq!(area.status, Status::Unsupported);
    assert_eq!(area.unknown_requires_fn.as_deref(), Some("area_requires"));
    assert_eq!(get(&report, "square_area").status, Status::Blocked);
    // Another run finds the same and changes nothing.
    let (report, again) = infer(&source);
    assert_eq!(again, source);
    assert_eq!(get(&report, "square_area").status, Status::Blocked);
}

const SAME_NAME_INPUT: &str = verus_code_str! {
    use vstd::prelude::*;

    fn bounded(a: u8) -> (r: u8)
        ensures r <= a,
    { a / 2 }

    pub struct A(pub u8);

    pub struct B(pub u8);

    impl From<A> for Option<bool> {
        fn from(a: A) -> Option<bool> { Some(bounded(a.0) < 3) }
    }

    impl From<B> for Option<bool> {
        fn from(b: B) -> Option<bool> { Some(bounded(b.0) < 4) }
    }
};

const SAME_NAME_EXPECTED: &str = verus_code_str! {
    use vstd::prelude::*;

    fn bounded(a: u8) -> (r: u8)
        ensures r <= a,
    { a / 2 }

    pub struct A(pub u8);

    pub struct B(pub u8);

    impl From<A> for Option<bool> {
        fn from(a: A) -> (ret: Option<bool>)
            ensures
                exists|r1: u8| r1 <= a.0 && ret == Some::<bool>(r1 < 3),
        { Some(bounded(a.0) < 3) }
    }

    impl From<B> for Option<bool> {
        fn from(b: B) -> (ret: Option<bool>)
            ensures
                exists|r1: u8| r1 <= b.0 && ret == Some::<bool>(r1 < 4),
        { Some(bounded(b.0) < 4) }
    }
};

#[test]
fn same_name() {
    let (report, source) = infer(SAME_NAME_INPUT);
    // Verus reports the two `from` under one name, `core::option::Option::from`. Each gets
    // its own specification, also when Verus rejects both and they are written at the end.
    assert_eq!(source, SAME_NAME_EXPECTED);
    let ensures: Vec<&str> = report
        .functions
        .iter()
        .filter(|f| f.name.ends_with("::from"))
        .map(|f| f.ensures[0].as_str())
        .collect();
    assert_eq!(
        ensures,
        [
            "exists|r1: u8| r1 <= a.0 && ret == Some::<bool>(r1 < 3)",
            "exists|r1: u8| r1 <= b.0 && ret == Some::<bool>(r1 < 4)"
        ]
    );
}

const CONSTANTS_INPUT: &str = verus_code_str! {
    use vstd::prelude::*;

    exec const LIMIT: u8 = 10;

    exec const DOUBLE: u8 = {
        LIMIT + LIMIT
    };

    fn below(a: u8) -> bool {
        a < DOUBLE
    }
};

const CONSTANTS_EXPECTED: &str = verus_code_str! {
    use vstd::prelude::*;

    exec const LIMIT: u8
        ensures
            LIMIT == 10,
    {
        10
    }

    exec const DOUBLE: u8
        ensures
            DOUBLE == 20,
    {
        LIMIT + LIMIT
    }

    fn below(a: u8) -> bool
        returns
            a < 20,
    {
        a < DOUBLE
    }
};

#[test]
fn constants() {
    let (report, source) = infer(CONSTANTS_INPUT);
    // A constant with a specification is written with a block for its value.
    assert_applied(&report, "LIMIT", 1);
    assert_applied(&report, "DOUBLE", 2);
    assert_applied(&report, "below", 3);
    assert_eq!(source, CONSTANTS_EXPECTED);
}

const TRAIT_DEFAULT_METHOD_INPUT: &str = verus_code_str! {
    use vstd::prelude::*;

    pub trait Shape {
        spec fn spec_side(&self) -> u8;

        fn side(&self) -> (r: u8)
            ensures
                r == self.spec_side(),
        ;

        fn half_side(&self) -> u8 {
            self.side() / 2
        }
    }

    pub struct Flat;

    impl Shape for Flat {
        open spec fn spec_side(&self) -> u8 {
            0
        }

        fn side(&self) -> (r: u8) {
            0
        }

        fn half_side(&self) -> u8 {
            1
        }
    }
};

const TRAIT_DEFAULT_METHOD_EXPECTED: &str = verus_code_str! {
    use vstd::prelude::*;

    pub trait Shape {
        spec fn spec_side(&self) -> u8;

        /// What an implementation requires of a call to `side`. Automatically generated by `spec_infer`.
        open spec fn side_requires(&self) -> bool {
            true
        }

        fn side(&self) -> (r: u8)
            requires
                Self::side_requires(self),
            ensures
                r == self.spec_side(),
        ;

        /// What an implementation requires of a call to `half_side`. Automatically generated by `spec_infer`.
        open spec fn half_side_requires(&self) -> bool {
            true
        }

        fn half_side(&self) -> (ret: u8)
            requires
                Self::half_side_requires(self),
                <Self as crate::Shape>::side_requires(self),
            default_ensures
                ret == (<Self as crate::Shape>::spec_side(self) / 2) as u8,
        {
            self.side() / 2
        }
    }

    pub struct Flat;

    impl Shape for Flat {
        open spec fn spec_side(&self) -> u8 {
            0
        }

        fn side(&self) -> (r: u8)
            returns
                0u8,
        {
            0
        }

        fn half_side(&self) -> u8
            returns
                1u8,
        {
            1
        }
    }
};

#[test]
fn trait_default_method() {
    let (report, source) = infer(TRAIT_DEFAULT_METHOD_INPUT);
    // What the body in the trait ensures is written as `default_ensures`: it does not hold
    // for the implementation that replaces the body, which gets its own specification.
    // What the body requires (here, what `side` requires) is added to the `requires` clause
    // of the trait's method.
    for f in report.functions.iter() {
        assert_eq!(f.check, Some(Check::Verified), "{}: {:?}", f.name, f.errors);
    }
    assert_eq!(source, TRAIT_DEFAULT_METHOD_EXPECTED);
}

const RERUN_NO_CHANGE: &str = verus_code_str! {
    use vstd::prelude::*;

    fn inc(a: u8) -> u8 { a + 1 }

    fn calls_inc(a: u8) -> u8 { inc(a) }
};

#[test]
fn rerun_no_change() {
    let (_, first) = infer(RERUN_NO_CHANGE);
    let (report, second) = infer(&first);
    assert_eq!(report.rounds, 0);
    assert_eq!(second, first);
    assert_eq!(get(&report, "inc").status, Status::AlreadySpecified);
    assert_eq!(get(&report, "calls_inc").status, Status::AlreadySpecified);
    // The spec functions for the preconditions of trait methods are not written twice.
    let (report, again) = infer(TRAIT_METHOD_IMPLEMENTATION_EXPECTED);
    assert_eq!(report.rounds, 0);
    assert_eq!(again, TRAIT_METHOD_IMPLEMENTATION_EXPECTED);
}

const COMMAND_LINE_INPUT: &str = verus_code_str! {
    use vstd::prelude::*;

    fn inc(a: u8) -> u8 { a + 1 }
};

const COMMAND_LINE_EXPECTED: &str = verus_code_str! {
    use vstd::prelude::*;

    fn inc(a: u8) -> u8
        requires
            a + 1 <= u8::MAX,
        returns
            (a + 1) as u8,
    { a + 1 }
};

#[test]
fn command_line() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("test.rs");
    std::fs::write(&path, COMMAND_LINE_INPUT).unwrap();
    let output = std::process::Command::new(env!("CARGO_BIN_EXE_spec_infer"))
        .arg("--verus")
        .arg(verus_path())
        .arg(&path)
        .arg("--")
        .args(VERUS_ARGS)
        .output()
        .unwrap();
    assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
    let report: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(report["rounds"], 1);
    assert_eq!(report["functions"][0]["name"], "crate::inc");
    assert_eq!(report["functions"][0]["status"], "applied");
    assert_eq!(report["functions"][0]["check"], "verified");
    assert_eq!(std::fs::read_to_string(&path).unwrap(), COMMAND_LINE_EXPECTED);
}
