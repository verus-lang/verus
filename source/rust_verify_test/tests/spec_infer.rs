//! End-to-end tests for `-V observer=spec-infer`: the inferred `requires`/`ensures`/`returns` text,
//! and that plain Verus accepts the source once that text is pasted into it.

#![feature(rustc_private)]
#[macro_use]
mod common;
use common::*;

#[derive(serde::Deserialize, Default)]
#[serde(default)]
struct Callee {
    name: String,
    has_requires: bool,
    has_ensures: bool,
}

#[derive(serde::Deserialize, Default)]
#[serde(default)]
struct Helper {
    #[serde(rename = "type")]
    typ: String,
    variant: Option<String>,
    field: Option<String>,
    reference: Option<String>,
    open: Option<String>,
    name: String,
}

#[derive(serde::Deserialize, Default)]
#[serde(default)]
struct F {
    name: String,
    line: Option<u32>,
    status: String,
    reason: Option<String>,
    requires: Vec<String>,
    requires_fn: Option<String>,
    trait_requires_fn: Option<String>,
    ensures: Vec<String>,
    returns: Option<String>,
    ret_name: Option<String>,
    callees: Vec<Callee>,
    helpers: Vec<Helper>,
}

fn parse(err: &TestErr) -> Vec<F> {
    let mut functions = Vec::new();
    for n in err.notes.iter() {
        let t = n.rendered.strip_prefix("note: ").unwrap_or(&n.rendered);
        if let Some(json) = t.trim().strip_prefix("SPEC-INFER:") {
            let fs: Vec<F> = serde_json::from_str(json)
                .unwrap_or_else(|e| panic!("SPEC-INFER note is not valid JSON: {}\n{}", e, json));
            functions.extend(fs);
        }
    }
    functions
}

fn get<'a>(functions: &'a [F], name: &str) -> &'a F {
    functions
        .iter()
        .find(|f| f.name.ends_with(&format!("::{}", name)))
        .unwrap_or_else(|| panic!("no report for {}", name))
}

fn strs(v: &[String]) -> Vec<&str> {
    v.iter().map(|s| s.as_str()).collect()
}

/// Insert each inferred specification into `code` at its function's signature. Handles
/// only signatures of the form `fn name(...) -> T {` or `fn name<...>(...) -> T {` with no
/// `{` before the body.
fn paste(code: &str, functions: &[F]) -> String {
    let mut out = code.to_string();
    for f in functions.iter().filter(|f| f.status == "inferred") {
        let short = f.name.rsplit("::").next().unwrap();
        let start = out
            .find(&format!("fn {}(", short))
            .or_else(|| out.find(&format!("fn {}<", short)))
            .expect("function in source");
        let brace = start + out[start..].find('{').expect("function body");
        let mut sig = out[start..brace].trim_end().to_string();
        if let Some(ret_name) = &f.ret_name {
            let arrow = sig.rfind("->").expect("return type");
            let typ = sig[arrow + 2..].trim().to_string();
            sig = format!("{}-> ({}: {})", &sig[..arrow], ret_name, typ);
        }
        if f.requires.len() > 0 {
            sig.push_str(&format!("\n    requires {},", f.requires.join(", ")));
        }
        if f.ensures.len() > 0 {
            sig.push_str(&format!("\n    ensures {},", f.ensures.join(", ")));
        }
        if let Some(returns) = &f.returns {
            sig.push_str(&format!("\n    returns {},", returns));
        }
        out = format!("{}{}\n{}", &out[..start], sig, &out[brace..]);
    }
    out
}

/// Run inference on `code` and return the reports. The functions may fail verification as
/// written; the report is emitted either way.
fn infer(name: &str, code: &str) -> Vec<F> {
    let result = verify_one_file(name, code.to_string(), &["observer=spec-infer"]);
    parse(match &result {
        Ok(err) | Err(err) => err,
    })
}

/// Run inference on `code`, then run plain Verus on `code` with the inferred specifications
/// pasted in. Returns the inference reports and the result of that second run.
fn round_trip(name: &str, code: &str) -> (Vec<F>, Result<TestErr, TestErr>) {
    let functions = infer(name, code);
    let pasted = paste(code, &functions);
    let result = verify_one_file(&format!("{}_pasted", name), pasted, &[]);
    (functions, result)
}

/// `round_trip`, requiring that the pasted source verifies.
fn infer_and_round_trip(name: &str, code: &str) -> Vec<F> {
    let (functions, result) = round_trip(name, code);
    if let Err(err) = result {
        panic!("pasted source does not verify:\n{:#?}", err.errors);
    }
    functions
}

/// Verus rejects the pasted source, and only because it cannot choose triggers for the
/// quantified clauses.
fn assert_rejected_only_for_triggers(pasted_result: Result<TestErr, TestErr>) {
    let err = pasted_result.expect_err("pasted quantified specifications should be rejected");
    assert!(err.errors.len() > 0);
    for e in err.errors.iter() {
        assert!(
            e.message.contains("could not automatically infer triggers"),
            "unexpected error: {}",
            e.message
        );
    }
}

#[test]
fn arithmetic_branch_and_index() {
    let code = verus_code! {
        use vstd::prelude::*;
        fn f(a: u8, b: u8, v: &Vec<u8>) -> u8 {
            let s = a + b;
            if s < 10 { v[s as usize] } else { s }
        }
    };
    // As written, `f` does not verify.
    assert!(verify_one_file("arithmetic_branch_and_index_plain", code.clone(), &[]).is_err());
    let fs = infer_and_round_trip("arithmetic_branch_and_index", &code);
    let f = get(&fs, "f");
    assert_eq!(f.status, "inferred");
    assert!(f.line.is_some());
    assert_eq!(strs(&f.requires), ["a + b <= u8::MAX", "a + b < 10 ==> a + b < v@.len()"]);
    assert!(f.ensures.is_empty());
    assert_eq!(
        f.returns.as_deref(),
        Some("(if a + b < 10 { v@[a + b] as int } else { a + b }) as u8")
    );
    // No `ensures` clause names the return value.
    assert_eq!(f.ret_name, None);
    assert_eq!(f.callees.len(), 1);
    assert!(f.callees[0].name.ends_with("vec_index"));
    assert!(f.callees[0].has_requires && f.callees[0].has_ensures);
}

#[test]
fn exact_match_condition_deduped() {
    let code = verus_code! {
        use vstd::prelude::*;
        fn early(a: u8, b: u8) -> u8 {
            if a == 0 { return b; }
            let c = b / a;
            c
        }
    };
    let fs = infer_and_round_trip("exact_match_condition_deduped", &code);
    let early = get(&fs, "early");
    // since the division's precondition a != 0 is exact match for the case where the if is not satisfied,
    // we can dedup them
    assert!(early.requires.is_empty());
    assert!(early.ensures.is_empty());
    assert_eq!(early.returns.as_deref(), Some("if a == 0 { b } else { (b / a) as u8 }"));
}

#[test]
fn nonexact_match_condition_kept() {
    let code = verus_code! {
        use vstd::prelude::*;
        fn early(a: u8, b: u8) -> u8 {
            if a <= 1 { return b; }
            let c = b / a;
            c
        }
    };
    let fs = infer_and_round_trip("nonexact_match_condition_kept", &code);
    let early = get(&fs, "early");
    // even though this is logically trivial, since the conditions are not exact matches,
    // we cannot dedup them
    assert_eq!(strs(&early.requires), ["a > 1 ==> a != 0"]);
    assert!(early.ensures.is_empty());
    assert_eq!(early.returns.as_deref(), Some("if a <= 1 { b } else { (b / a) as u8 }"));
}

#[test]
fn mutable_local() {
    let code = verus_code! {
        use vstd::prelude::*;
        fn mut_local(a: u16, flag: bool) -> u16 {
            let mut x = a;
            if flag { x = x + 1; }
            x * 2
        }
    };
    let fs = infer_and_round_trip("mutable_local", &code);
    let m = get(&fs, "mut_local");
    assert_eq!(
        strs(&m.requires),
        ["flag ==> a + 1 <= u16::MAX && (a + 1) * 2 <= u16::MAX", "!flag ==> a * 2 <= u16::MAX"]
    );
    assert!(m.ensures.is_empty());
    assert_eq!(m.returns.as_deref(), Some("(if flag { (a + 1) * 2 } else { a * 2 }) as u16"));
}

#[test]
fn nested_branches() {
    let code = verus_code! {
        use vstd::prelude::*;
        fn nested(a: i32, b: i32) -> i32 {
            if a > 0 { if b > 0 { a + b } else { a } } else { -a }
        }
    };
    let fs = infer_and_round_trip("nested_branches", &code);
    let n = get(&fs, "nested");
    assert_eq!(
        strs(&n.requires),
        [
            "a > 0 ==> b > 0 ==> i32::MIN <= a + b && a + b <= i32::MAX",
            "a <= 0 ==> i32::MIN <= 0 - a && 0 - a <= i32::MAX"
        ]
    );
    assert!(n.ensures.is_empty());
    assert_eq!(
        n.returns.as_deref(),
        Some("(if a > 0 { if b > 0 { a + b } else { a as int } } else { 0 - a }) as i32")
    );
}

#[test]
fn callee_unique_result() {
    let code = verus_code! {
        use vstd::prelude::*;
        fn helper(a: u8) -> (r: u8)
            requires a < 100,
            ensures r == a + 1,
        { a + 1 }
        fn caller(a: u8, b: u8) -> u8 { let x = helper(a); if x > b { x } else { b } }
    };
    let fs = infer_and_round_trip("callee_unique_result", &code);
    assert_eq!(get(&fs, "helper").status, "skipped");
    let caller = get(&fs, "caller");
    assert_eq!(strs(&caller.requires), ["a < 100"]);
    // A fact from the callee's ensures that does not mention the return value stays in `ensures`.
    assert_eq!(strs(&caller.ensures), ["a + 1 <= u8::MAX"]);
    assert_eq!(caller.returns.as_deref(), Some("(if a + 1 > b { a + 1 } else { b as int }) as u8"));
    assert_eq!(caller.ret_name, None);
}

#[test]
fn callee_unique_result_vstd_spec() {
    let code = verus_code! {
        use vstd::prelude::*;
        fn unwrap_it(o: Option<u8>) -> u8 { o.unwrap() + 1 }
    };
    let fs = infer_and_round_trip("callee_unique_result_vstd_spec", &code);
    let u = get(&fs, "unwrap_it");
    assert_eq!(strs(&u.requires), ["o is Some", "o->Some_0 + 1 <= u8::MAX"]);
    assert!(u.ensures.is_empty());
    assert_eq!(u.returns.as_deref(), Some("(o->Some_0 + 1) as u8"));
}

#[test]
fn callee_non_unique_result() {
    let code = verus_code! {
        use vstd::prelude::*;
        fn opaque(a: u8) -> u8 { a }
        fn bounded(a: u8) -> (r: u8)
            ensures r <= a,
        { a / 2 }
        fn calls_opaque(a: u8) -> u8 { let r = opaque(a); r + 1 }
        fn calls_bounded(a: u8) -> u8 { let x = bounded(a); 255 - x }
        fn ignores_result(a: u8) -> u8 { let _x = opaque(a); a }
        fn returns_result(a: u8) -> u8 { bounded(a) }
    };
    let (fs, pasted_result) = round_trip("callee_non_unique_result", &code);
    let c = get(&fs, "calls_opaque");
    assert_eq!(strs(&c.requires), ["forall|r1: u8| r1 + 1 <= u8::MAX"]);
    // A quantified result is not a single expression, so it stays in `ensures`.
    assert_eq!(strs(&c.ensures), ["exists|r1: u8| ret == r1 + 1"]);
    assert_eq!(c.returns, None);
    assert_eq!(c.ret_name.as_deref(), Some("ret"));
    let b = get(&fs, "calls_bounded");
    assert_eq!(
        strs(&b.requires),
        ["forall|r1: u8| r1 <= a ==> 0 <= 255 - r1 && 255 - r1 <= u8::MAX"]
    );
    assert_eq!(strs(&b.ensures), ["exists|r1: u8| r1 <= a && ret == 255 - r1"]);
    // An unused result needs no quantifier.
    let i = get(&fs, "ignores_result");
    assert!(i.requires.is_empty());
    assert!(i.ensures.is_empty());
    assert_eq!(i.returns.as_deref(), Some("a"));
    // A result that is returned as it is, is written as the function's result.
    assert_eq!(strs(&get(&fs, "returns_result").ensures), ["ret <= a"]);

    assert_rejected_only_for_triggers(pasted_result);
}

#[test]
fn callee_non_unique_result_vstd_spec() {
    // vstd specifies `HashMap::capacity` with `ensures cap >= spec_hash_map_len(m)`.
    let code = verus_code! {
        use vstd::prelude::*;
        use std::collections::HashMap;
        fn capacity_plus_one(m: &HashMap<u32, u32>) -> usize { m.capacity() + 1 }
    };
    let (fs, pasted_result) = round_trip("callee_non_unique_result_vstd_spec", &code);
    let c = get(&fs, "capacity_plus_one");
    assert_eq!(
        strs(&c.requires),
        [
            "forall|r1: usize| r1 >= vstd::std_specs::hash::spec_hash_map_len(m) ==> r1 + 1 <= usize::MAX"
        ]
    );
    assert_eq!(
        strs(&c.ensures),
        ["exists|r1: usize| r1 >= vstd::std_specs::hash::spec_hash_map_len(m) && ret == r1 + 1"]
    );
    assert_rejected_only_for_triggers(pasted_result);
}

#[test]
fn callee_conditional_boolean_result() {
    let code = verus_code! {
        use vstd::prelude::*;
        pub open spec fn known(a: u8) -> bool { a > 3 }
        pub open spec fn small(a: u8) -> bool { a < 10 }
        fn check(a: u8) -> (r: bool)
            ensures known(a) ==> r == small(a),
        { a < 10 }
        fn returns_check(a: u8) -> bool { check(a) }
        fn branches_on_check(a: u8) -> u8 { if check(a) { a + 1 } else { 0 } }
    };
    let fs = infer_and_round_trip("callee_conditional_boolean_result", &code);
    // The callee gives its boolean result in one case only. A result that is returned is
    // written as `ret`.
    assert_eq!(
        strs(&get(&fs, "returns_check").ensures),
        ["crate::known(a) ==> ret == crate::small(a)"]
    );
    // Otherwise there is no quantifier over the result either: it is true or false. The
    // addition must be safe unless the result is known to be false, and where the result
    // is not known, either branch may have run.
    let b = get(&fs, "branches_on_check");
    assert_eq!(strs(&b.requires), ["(crate::known(a) ==> crate::small(a)) ==> a + 1 <= u8::MAX"]);
    assert_eq!(
        strs(&b.ensures),
        ["if crate::known(a) { ret == (if crate::small(a) { a + 1 } else { 0 }) } else { ret \
             == a + 1 || ret == 0 }"]
    );
}

#[test]
fn quantified_variable_naming() {
    let code = verus_code! {
        use vstd::prelude::*;
        fn bounded(a: u8) -> (r: u8)
            ensures r <= a,
        { a / 2 }
        fn calls_bounded(a: u8, r1: u8) -> u8 { let x = bounded(a); 255 - x + r1 }
    };
    let fs = infer("quantified_variable_naming", &code);
    // The quantified variable is named r2 instead of r1 because the function already has a
    // parameter r1.
    let b = get(&fs, "calls_bounded");
    assert_eq!(
        strs(&b.requires),
        [
            "forall|r2: u8| r2 <= a ==> 0 <= 255 - r2 && 255 - r2 <= u8::MAX && (0 <= 255 - r2 + r1 && 255 - r2 + r1 <= u8::MAX)"
        ]
    );
    assert_eq!(strs(&b.ensures), ["exists|r2: u8| r2 <= a && ret == 255 - r2 + r1"]);
}

#[test]
fn callee_quantifier_renamed() {
    let code = verus_code! {
        use vstd::prelude::*;
        pub open spec fn related(k: u8, a: u8, r: u8) -> bool { k <= a ==> k <= r }
        fn pick(a: u8) -> (r: u8)
            ensures forall|k: u8| related(k, a, r),
        { a }
        fn calls_pick(k: u8) -> u8 { pick(k) }
        fn pick_r1(a: u8) -> (r: u8)
            ensures forall|r1: u8| related(r1, a, r),
        { a }
        fn calls_pick_r1(a: u8) -> bool { pick_r1(a) == 0 }
    };
    let fs = infer("callee_quantifier_renamed", &code);
    // The callee's bound variable k is printed as k_1 because the caller's parameter k is
    // free in the quantifier's body.
    let c = get(&fs, "calls_pick");
    assert_eq!(strs(&c.ensures), ["forall|k_1: u8| crate::related(k_1, k, ret)"]);
    // Likewise when it has the name that the variable for the callee's result is given.
    let c = get(&fs, "calls_pick_r1");
    assert_eq!(
        strs(&c.ensures),
        ["exists|r1: u8| (forall|r1_1: u8| crate::related(r1_1, a, r1)) && ret == (r1 == 0)"]
    );
}

#[test]
fn callee_existential() {
    let code = verus_code! {
        use vstd::prelude::*;
        pub open spec fn related(k: u8, a: u8, r: u8) -> bool { k <= a && a <= r }
        fn pick(a: u8) -> (r: u8)
            ensures exists|k: u8| related(k, a, r),
        { assert(related(a, a, a)); a }
        fn calls_pick(a: u8) -> bool { pick(a) == 0 }
    };
    let fs = infer_and_round_trip("callee_existential", &code);
    // What the callee's postcondition says exists is one more variable of the caller's
    // quantifier, r1, next to the one for the callee's result, r2.
    assert_eq!(
        strs(&get(&fs, "calls_pick").ensures),
        ["exists|r1: u8, r2: u8| crate::related(r1, a, r2) && ret == (r2 == 0)"]
    );
}

#[test]
fn callee_quantifier_triggers() {
    let code = verus_code! {
        use vstd::prelude::*;
        #[verifier::external_body]
        fn all_positive(v: &Vec<u8>) -> (r: bool)
            ensures r == forall|i: int| #![trigger v@[i]] 0 <= i < v@.len() ==> v@[i] > 0,
        { unimplemented!() }
        fn calls_all_positive(v: &Vec<u8>) -> bool { all_positive(v) }
    };
    // A quantifier of the callee keeps the triggers it was written with.
    let fs = infer_and_round_trip("callee_quantifier_triggers", &code);
    assert_eq!(
        get(&fs, "calls_all_positive").returns.as_deref(),
        Some("forall|i: int| #![trigger v@[i]] 0 <= i && i < v@.len() ==> v@[i] > 0")
    );
}

#[test]
fn quantified_result_types() {
    let code = verus_code! {
        use vstd::prelude::*;
        use core::num::NonZeroU32;
        struct Point { x: u8 }
        pub uninterp spec fn seen<T>(t: T) -> bool;
        #[verifier::external_body]
        fn see<T>(t: T) -> (r: bool) ensures r == seen(t) { true }
        fn point(a: u8) -> (r: Point) ensures r.x <= a { Point { x: a } }
        fn pair(a: u8) -> (r: (u8, bool)) ensures r.0 <= a { (a, true) }
        fn array(a: u8) -> (r: [u8; 2]) ensures r[0] <= a { [a, a] }
        fn slice(v: &[u8]) -> (r: &[u8]) ensures r@.len() <= v@.len() { v }
        fn text(s: &str) -> (r: &str) ensures r@.len() <= s@.len() { s }
        fn nonzero(n: NonZeroU32) -> (r: NonZeroU32) ensures r@ <= n@ { n }
        fn vector(v: Vec<u8>) -> (r: Vec<u8>) ensures r@.len() <= v@.len() { v }
        fn calls_point(a: u8) -> bool { see(point(a)) }
        fn calls_pair(a: u8) -> bool { see(pair(a)) }
        fn calls_array(a: u8) -> bool { see(array(a)) }
        fn calls_slice(v: &[u8]) -> bool { see(slice(v)) }
        fn calls_text(s: &str) -> bool { see(text(s)) }
        fn calls_nonzero(n: NonZeroU32) -> bool { see(nonzero(n)) }
        fn calls_vector(v: Vec<u8>) -> bool { see(vector(v)) }
    };
    // Each result is passed on to `see`, whose specification does not say what it is, so
    // that it stays a quantified variable. Verus finds triggers for these quantifiers, so
    // the pasted source verifies.
    let fs = infer_and_round_trip("quantified_result_types", &code);
    for (function, typ) in [
        ("calls_point", "crate::Point"),
        ("calls_pair", "(u8, bool)"),
        ("calls_array", "[u8; 2]"),
        ("calls_slice", "&[u8]"),
        ("calls_text", "&str"),
        // `NonZero` is defined in the private module `core::num::nonzero`.
        ("calls_nonzero", "core::num::NonZero<u32>"),
        // Written without its path, and without the default allocator argument.
        ("calls_vector", "Vec<u8>"),
    ] {
        let ensures = &get(&fs, function).ensures;
        assert!(ensures[0].starts_with(&format!("exists|r1: {}| ", typ)), "{}", ensures[0]);
    }
}

#[test]
fn callee_result_known_by_its_view() {
    let code = verus_code! {
        use vstd::prelude::*;
        fn copy(v: &Vec<u8>) -> Vec<u8> { vstd::slice::slice_to_vec(v.as_slice()) }
        fn first_of_copy(v: &Vec<u8>) -> u8 {
            let w = vstd::slice::slice_to_vec(v.as_slice());
            w[0]
        }
        fn len_of_copy(v: &Vec<u8>) -> usize {
            let w = vstd::slice::slice_to_vec(v.as_slice());
            w.len()
        }
    };
    let fs = infer_and_round_trip("callee_result_known_by_its_view", &code);
    // vstd gives the slice and the copy by their views only: `r@ == v@`. A result that is
    // used only as its view is written as that view, so nothing is quantified.
    let copy = get(&fs, "copy");
    assert_eq!(strs(&copy.ensures), ["ret@ == v@"]);
    let first = get(&fs, "first_of_copy");
    assert_eq!(strs(&first.requires), ["0 < v@.len()"]);
    assert_eq!(first.returns.as_deref(), Some("v@[0]"));
    // The length of a vector is not written through its view, so here the copy stays a
    // quantified variable.
    assert_eq!(
        strs(&get(&fs, "len_of_copy").ensures),
        ["exists|r2: Vec<u8>| r2@ == v@ && ret == vstd::std_specs::vec::spec_vec_len(&r2)"]
    );
}

#[test]
fn callee_result_held_in_a_value() {
    let code = verus_code! {
        use vstd::prelude::*;
        struct Holder { items: Vec<u8>, n: u8 }
        fn vector(n: u8) -> (r: Vec<u8>) ensures r@.len() <= n { Vec::new() }
        fn holder(n: u8) -> Holder { Holder { items: vector(n), n } }
        fn maybe_holder(n: u8) -> Option<Holder> {
            if n > 0 { Some(Holder { items: vector(n), n }) } else { None }
        }
        fn bump(h: &mut Holder, c: bool)
            ensures
                *final(h) == (if c { Holder { items: final(h).items, n: 1 } }
                    else { Holder { items: final(h).items, n: 2 } }),
                final(h).items@ == old(h).items@.push(0),
        { h.items.push(0); if c { h.n = 1; } else { h.n = 2; } }
        fn bump_and_reset(h: &mut Holder, c: bool) -> u8 { bump(h, c); h.n = 0; h.items[0] }
    };
    let fs = infer_and_round_trip("callee_result_held_in_a_value", &code);
    // `vector` does not say which vector it returns. The function's result holds that
    // vector in a field, so it is written as that field of the result.
    assert_eq!(
        strs(&get(&fs, "holder").ensures),
        ["ret.items@.len() <= n", "ret == (crate::Holder { items: ret.items, n: n })"]
    );
    // Likewise where the result holds it in one case only, inside an enum variant.
    assert_eq!(
        strs(&get(&fs, "maybe_holder").ensures),
        ["if n > 0 { ret->Some_0.items@.len() <= n && ret == \
          Some::<crate::Holder>((crate::Holder { items: ret->Some_0.items, n: n })) } else { ret \
          == None::<crate::Holder> }"]
    );
    // `bump` gives the value it leaves in `h` but for the field `items`, of which it gives
    // the view. That value is not the final one here, so it has no name; it is written
    // out, and its field `items`, of which only the view is used, as that view.
    let b = get(&fs, "bump_and_reset");
    assert_eq!(strs(&b.requires), ["0 < h.items@.push(0u8).len()"]);
    assert_eq!(
        strs(&b.ensures),
        [
            "final(h).items@ == old(h).items@.push(0u8)",
            "*final(h) == (crate::Holder { items: final(h).items, n: 0 })"
        ]
    );
    assert_eq!(b.returns.as_deref(), Some("final(h).items@[0]"));
}

#[test]
fn callee_result_of_enum_type() {
    let code = verus_code! {
        use vstd::prelude::*;
        use core::num::NonZeroU32;
        struct Node { max: Option<u8>, pair: Option<Box<(u8, u16)>> }
        struct Generation(NonZeroU32);
        fn get_max(n: &Node) -> &u8 { n.max.as_ref().unwrap() }
        fn first(n: &Node) -> Option<&u8> {
            match n.pair.as_ref() { Some(p) => Some(&p.0), None => None }
        }
        fn generation(g: u32) -> Option<Generation> {
            match NonZeroU32::new(g) { Some(v) => Some(Generation(v)), None => None }
        }
    };
    let fs = infer_and_round_trip("callee_result_of_enum_type", &code);
    // vstd gives the result of `as_ref` by cases: `(r is Some) == (o is Some)` and
    // `r is Some ==> o->Some_0 == r->Some_0`. The result is `None` or `Some(x)`; taken one
    // at a time, the first is excluded by the precondition and the second gives `x`.
    let m = get(&fs, "get_max");
    assert_eq!(strs(&m.requires), ["n.max is Some"]);
    assert_eq!(m.returns.as_deref(), Some("&n.max->Some_0"));
    // Where both cases are possible, they are the branches of a conditional.
    assert_eq!(
        get(&fs, "first").returns.as_deref(),
        Some("if n.pair is Some { Some::<&u8>(&n.pair->Some_0.0) } else { None::<&u8> }")
    );
    // `NonZero::new` gives its `Some(x)` by the view of `x`. The function's result holds
    // `x`, so `x` is written as that part of the result.
    assert_eq!(
        strs(&get(&fs, "generation").ensures),
        ["if <u32 as vstd::std_specs::nonzero::ZeroablePrimitiveSpec>::is_zero(g) { ret == \
          None::<crate::Generation> } else { ret->Some_0.0@ == g && ret is Some }"]
    );
}

#[test]
fn callee_result_that_nothing_depends_on() {
    let code = verus_code! {
        use vstd::prelude::*;
        fn bounded(a: u8) -> (r: u8)
            ensures r <= a,
        { a / 2 }
        fn ignores_result(a: u8, b: u8) -> u8 { let _x = bounded(a); b + 1 }
        fn take(o: Option<u8>) -> u8 { let mut o = o; o.take().unwrap() }
    };
    let fs = infer_and_round_trip("callee_result_that_nothing_depends_on", &code);
    // What is required after the call does not depend on the call's result, so it is
    // required whatever the callee says of that result.
    let i = get(&fs, "ignores_result");
    assert_eq!(strs(&i.requires), ["b + 1 <= u8::MAX"]);
    assert_eq!(i.returns.as_deref(), Some("(b + 1) as u8"));
    // `take` leaves `None` in the local `o`, which the function's result and the final
    // values of its parameters do not depend on: the postcondition does not mention it.
    let t = get(&fs, "take");
    assert_eq!(strs(&t.requires), ["o is Some"]);
    assert!(t.ensures.is_empty());
    assert_eq!(t.returns.as_deref(), Some("o->Some_0"));
}

#[test]
fn constructors() {
    let code = verus_code! {
        use vstd::prelude::*;
        struct Point { x: u8, y: u8 }
        struct Wrapper(u8);
        enum Shape { Empty, Dot(u8) }
        fn make_struct(a: u8) -> Point { Point { x: a + 1, y: 0 } }
        fn make_tuple_struct(a: u8) -> Wrapper { Wrapper(a) }
        fn make_enum(a: u8) -> Shape { if a == 0 { Shape::Empty } else { Shape::Dot(a) } }
        fn make_array(a: u8) -> [u8; 2] { [a, 0] }
        fn make_bytes() -> &'static [u8; 2] { b"\x00\xff" }
        fn make_empty_array() -> [u8; 0] { [] }
        fn make_str() -> &'static str { "a\"b" }
    };
    let fs = infer_and_round_trip("constructors", &code);
    let returns = |name: &str| get(&fs, name).returns.clone().unwrap();
    // A struct literal is parenthesized: `returns Point { .. } {` would not parse.
    assert_eq!(returns("make_struct"), "(crate::Point { x: (a + 1) as u8, y: 0 })");
    assert_eq!(returns("make_tuple_struct"), "crate::Wrapper(a)");
    assert_eq!(
        returns("make_enum"),
        "if a == 0 { crate::Shape::Empty } else { crate::Shape::Dot(a) }"
    );
    assert_eq!(returns("make_array"), "[a, 0]");
    assert_eq!(returns("make_bytes"), "b\"\\x00\\xff\"");
    // Nothing in `[]` gives the type of its elements, so it is written with its type.
    assert_eq!(returns("make_empty_array"), "({ let empty: [u8; 0] = []; empty })");
    assert_eq!(returns("make_str"), "\"a\\\"b\"");
}

#[test]
fn match_binding() {
    let code = verus_code! {
        use vstd::prelude::*;
        enum Shape { Empty, Dot(u8), Rect { w: u8, h: u8 } }
        struct Point { x: u8, y: u8 }
        fn width(s: &Shape) -> u8 {
            match s { Shape::Empty => 0, Shape::Dot(d) => *d, Shape::Rect { w, h } => *w }
        }
        fn or_zero(o: Option<u8>) -> u8 {
            match o { Some(v) => v, None => 0 }
        }
        fn value_or_code(r: Result<u8, u8>) -> u8 {
            match r { Ok(v) => v, Err(e) => e }
        }
        fn first_or_second(p: (Option<u8>, u8)) -> u8 {
            match p { (Some(v), _) => v, (None, d) => d }
        }
        fn x_of(p: Point) -> u8 {
            match p { Point { x, y } => x }
        }
    };
    let fs = infer_and_round_trip("match_binding", &code);
    let returns = |name: &str| get(&fs, name).returns.clone().unwrap();
    // A variable bound by a pattern is replaced by the field it stands for.
    assert_eq!(
        returns("width"),
        "if s is Empty { 0 } else { if s is Dot { s->Dot_0 } else { s->Rect_w } }"
    );
    assert_eq!(returns("or_zero"), "if o is Some { o->Some_0 } else { 0 }");
    assert_eq!(returns("value_or_code"), "if r is Ok { r->Ok_0 } else { r->Err_0 }");
    // A tuple or struct pattern always matches, so it adds no condition.
    assert_eq!(returns("first_or_second"), "if p.0 is Some { p.0->Some_0 } else { p.1 }");
    assert_eq!(returns("x_of"), "p.x");
}

#[test]
fn match_on_enum_behind_pointer() {
    let code = verus_code! {
        use vstd::prelude::*;
        use std::rc::Rc;
        use core::ops::Bound;
        enum Shape { Empty, Dot(u8) }
        fn dot(s: &Rc<Shape>) -> u8 {
            match &**s { Shape::Dot(d) => *d, Shape::Empty => 0 }
        }
        fn included(b: &Box<Bound<u8>>) -> u8 {
            match &**b { Bound::Included(x) => *x, _ => 0 }
        }
    };
    let fs = infer_and_round_trip("match_on_enum_behind_pointer", &code);
    // `is` and `->` look through a reference to an enum, but not through a `Box` or `Rc`.
    assert_eq!(
        get(&fs, "dot").returns.as_deref(),
        Some("if (**s) is Dot { (**s)->Dot_0 } else { 0 }")
    );
    // `->` exists for the enums of the crate, `Option` and `Result`. A field of another
    // enum is read by name.
    assert_eq!(
        get(&fs, "included").returns.as_deref(),
        Some(
            "if (**b) is Included { vstd::prelude::get_variant_field::<_, u8>(**b, \"Included\", \"0\") } else { 0 }"
        )
    );
}

#[test]
fn match_on_callee_result() {
    let code = verus_code! {
        use vstd::prelude::*;
        fn increment_or_zero(a: u8) -> u8 {
            match a.checked_add(1) { Some(b) => b, None => 0 }
        }
    };
    let fs = infer_and_round_trip("match_on_callee_result", &code);
    // `checked_add` returns `if a + 1 > u8::MAX { None } else { Some((a + 1) as u8) }`.
    // Matching on that reduces to its condition, and `b` to the value inside `Some`.
    assert_eq!(
        get(&fs, "increment_or_zero").returns.as_deref(),
        Some("if a + 1 <= 255 { (a + 1) as u8 } else { 0 }")
    );
}

#[test]
fn excluded_branch() {
    let code = verus_code! {
        use vstd::prelude::*;
        fn find(v: u8) -> (r: Option<u8>)
            ensures r == (if v < 10 { if v > 2 { Some(v) } else { None::<u8> } } else { None::<u8> }),
        { if v < 10 { if v > 2 { Some(v) } else { None } } else { None } }
        fn found(v: u8) -> u8 { find(v).unwrap() }
        fn only_some(o: Option<u8>) -> u8 {
            match o { Some(x) => x, None => { assert(false); 0 } }
        }
    };
    let fs = infer_and_round_trip("excluded_branch", &code);
    // The precondition leaves one case of the callee's result, and the result is read in
    // that case only.
    let found = get(&fs, "found");
    assert_eq!(strs(&found.requires), ["v < 10", "v > 2"]);
    assert_eq!(found.returns.as_deref(), Some("v"));
    // Nothing is said of a branch that cannot be taken.
    let only_some = get(&fs, "only_some");
    assert_eq!(strs(&only_some.requires), ["o is Some"]);
    assert_eq!(only_some.returns.as_deref(), Some("o->Some_0"));
}

#[test]
fn usize_bound() {
    let code = verus_code! {
        use vstd::prelude::*;
        fn quadruple(a: usize) -> Option<usize> { a.checked_mul(4) }
    };
    let fs = infer_and_round_trip("usize_bound", &code);
    // `usize::MAX` comes from vstd's specification of `checked_mul`. Its value depends on the
    // architecture, so Verus keeps it by name, where it replaces `u8::MAX` by 255.
    assert_eq!(
        get(&fs, "quadruple").returns.as_deref(),
        Some("if a * 4 > usize::MAX { None::<usize> } else { Some::<usize>((a * 4) as usize) }")
    );
}

#[test]
fn literal_branches() {
    let code = verus_code! {
        use vstd::prelude::*;
        fn flag(a: u8) -> u8 { if a > 3 { 1 } else { 0 } }
    };
    let fs = infer_and_round_trip("literal_branches", &code);
    // The suffix gives the conditional a type, which two bare literals would leave open.
    assert_eq!(get(&fs, "flag").returns.as_deref(), Some("if a > 3 { 1u8 } else { 0 }"));
}

#[test]
fn array_index() {
    let code = verus_code! {
        use vstd::prelude::*;
        fn get(a: &[u8; 4], i: usize) -> u8 { a[i] }
    };
    let fs = infer_and_round_trip("array_index", &code);
    let g = get(&fs, "get");
    assert_eq!(strs(&g.requires), ["i < a@.len()"]);
    assert_eq!(g.returns.as_deref(), Some("a[i as int]"));
}

#[test]
fn bitwise_operators() {
    let code = verus_code! {
        use vstd::prelude::*;
        fn bits(a: u16, b: u16, n: u32) -> u16 { (a ^ b) & (a >> n) | !b }
        fn widen(a: u8, b: u64) -> u64 { (a as u64) << 8 | b }
    };
    let fs = infer_and_round_trip("bitwise_operators", &code);
    let bits = get(&fs, "bits");
    assert_eq!(strs(&bits.requires), ["n < 16"]);
    assert_eq!(bits.returns.as_deref(), Some("(a ^ b) & a >> n | !b"));
    // The operand is cast to the result's type, and the cast is parenthesized:
    // `a as u64 << 8` would parse `<<` as the start of generic arguments.
    assert_eq!(get(&fs, "widen").returns.as_deref(), Some("(a as u64) << 8 | b"));
}

#[test]
fn cast_before_less_than() {
    let code = verus_code! {
        use vstd::prelude::*;
        fn truncated_less(x: u16, y: u8) -> bool { (x as u8) < y }
    };
    let fs = infer_and_round_trip("cast_before_less_than", &code);
    // `x as u8 < y` would parse `<` as the start of generic arguments.
    assert_eq!(get(&fs, "truncated_less").returns.as_deref(), Some("(x as u8) < y"));
}

#[test]
fn moved_parameter() {
    let code = verus_code! {
        use vstd::prelude::*;
        struct Owner { n: u8, v: Vec<u8> }
        fn consume(o: Owner) -> u8 { o.n }
    };
    // Verus assumes `has_resolved(o)` when `o` goes out of scope; that is not part of the
    // specification.
    let fs = infer_and_round_trip("moved_parameter", &code);
    let c = get(&fs, "consume");
    assert!(c.requires.is_empty() && c.ensures.is_empty());
    assert_eq!(c.returns.as_deref(), Some("o.n"));
}

#[test]
fn reference_argument() {
    let code = verus_code! {
        use vstd::prelude::*;
        struct Owner { v: Vec<u8> }
        pub open spec fn total(v: &Vec<u8>) -> int { v@.len() as int }
        fn count(v: &Vec<u8>) -> (r: usize)
            ensures r == total(v),
        { v.len() }
        fn count_field(o: &Owner) -> usize { count(&o.v) }
    };
    let fs = infer_and_round_trip("reference_argument", &code);
    // The field is borrowed again where `total` takes a reference.
    assert_eq!(get(&fs, "count_field").returns.as_deref(), Some("crate::total(&o.v) as usize"));
}

#[test]
fn values_behind_pointers() {
    let code = verus_code! {
        use vstd::prelude::*;
        use std::rc::Rc;
        struct Leaf { key: u8 }
        struct Node { leaf: Option<Box<Leaf>>, shared: Rc<u8> }
        fn make(key: u8, shared: u8) -> Node {
            Node { leaf: Some(Box::new(Leaf { key })), shared: Rc::new(shared) }
        }
        fn unbox(leaf: Box<Leaf>) -> Leaf { *leaf }
        fn push_copy(v: &mut Vec<u8>, x: &u8) { v.push(*x); }
        fn pick(b: bool, x: Box<u8>, y: &u8) -> Box<u8> { if b { x } else { Box::new(*y) } }
        fn some_key() -> (r: u8) ensures r > 0 { 1 }
        fn boxed_leaf() -> Box<Leaf> { Box::new(Leaf { key: some_key() }) }
    };
    // Verus sees through `&`, `Box` and `Rc`, so its expressions do not say where a value
    // is put behind one or taken out. The source has to, wherever the types differ.
    let fs = infer_and_round_trip("values_behind_pointers", &code);
    assert_eq!(
        get(&fs, "make").returns.as_deref(),
        Some(
            "(crate::Node { leaf: Some::<Box<crate::Leaf>>(Box::new((crate::Leaf { key: key }))), shared: std::rc::Rc::new(shared) })"
        )
    );
    assert_eq!(get(&fs, "unbox").returns.as_deref(), Some("*leaf"));
    assert_eq!(strs(&get(&fs, "push_copy").ensures), ["final(v)@ == old(v)@.push(*x)"]);
    // Each branch is brought to the result's type on its own.
    assert_eq!(get(&fs, "pick").returns.as_deref(), Some("if b { x } else { Box::new(*y) }"));
    // The two sides of an equation are behind the same pointers.
    assert_eq!(
        strs(&get(&fs, "boxed_leaf").ensures),
        ["ret.key > 0", "ret == Box::new((crate::Leaf { key: ret.key }))"]
    );
}

#[test]
fn spec_function_without_parameters() {
    let code = verus_code! {
        use vstd::prelude::*;
        pub open spec fn limit() -> u8 { 10 }
        fn get_limit() -> (r: u8)
            ensures r == limit(),
        { 10 }
        fn calls_get_limit() -> u8 { get_limit() }
    };
    let fs = infer_and_round_trip("spec_function_without_parameters", &code);
    assert_eq!(get(&fs, "calls_get_limit").returns.as_deref(), Some("crate::limit()"));
}

#[test]
fn exec_function_in_callee_spec() {
    let code = verus_code! {
        use vstd::prelude::*;
        // `v.len()` is the exec `len` of a slice, allowed here because vstd gives it a
        // `returns` clause.
        fn first(v: &[u8]) -> (r: u8)
            requires v.len() > 0,
            ensures r == v[0],
        { v[0] }
        fn calls_first(v: &[u8]) -> u8 { first(v) }
    };
    let fs = infer_and_round_trip("exec_function_in_callee_spec", &code);
    assert_eq!(strs(&get(&fs, "calls_first").requires), ["v.len() > 0"]);
}

#[test]
fn trait_spec_functions() {
    let code = verus_code! {
        use vstd::prelude::*;
        pub trait Bound {
            spec fn bound() -> u8;
            spec fn within(&self) -> bool;
        }
        impl Bound for u8 {
            open spec fn bound() -> u8 { 10 }
            open spec fn within(&self) -> bool { *self < 10 }
        }
        pub trait Matches<T> {
            spec fn matches(&self, other: &T) -> bool;
        }
        impl<T> Matches<T> for T {
            open spec fn matches(&self, other: &T) -> bool { true }
        }
        fn get_bound() -> (r: u8)
            ensures r == <u8 as Bound>::bound(),
        { 10 }
        fn is_within(x: u8) -> (r: bool)
            ensures r == x.within(),
        { x < 10 }
        fn is_match(a: &u8, b: &u8) -> (r: bool)
            ensures r == <&u8 as Matches<&u8>>::matches(&a, &b),
        { true }
        fn calls_get_bound() -> u8 { get_bound() }
        fn calls_is_within() -> bool { is_within(3) }
        fn calls_is_match(a: &u8, b: &u8) -> bool { is_match(a, b) }
    };
    let fs = infer_and_round_trip("trait_spec_functions", &code);
    let returns = |name: &str| get(&fs, name).returns.clone().unwrap();
    // A trait function is called as `<Type as Trait>::f(..)`: the trait need not be in scope,
    // and the implementation is named even where the arguments would not determine it.
    assert_eq!(returns("calls_get_bound"), "<u8 as crate::Bound>::bound()");
    // The receiver is borrowed, as method syntax would do; the literal has its type as suffix.
    assert_eq!(returns("calls_is_within"), "<u8 as crate::Bound>::within(&3u8)");
    // The trait's type arguments are written. With `&u8` for `Self` and for `T`, the
    // parameters `&self` and `other: &T` each take a reference to a reference.
    assert_eq!(returns("calls_is_match"), "<&u8 as crate::Matches<&u8>>::matches(&a, &b)");
}

#[test]
fn trait_default_method() {
    let code = verus_code! {
        use vstd::prelude::*;
        pub trait Shape {
            spec fn spec_side(&self) -> u8;
            fn side(&self) -> (r: u8)
                ensures r == self.spec_side();
            fn half_side(&self) -> u8 { self.side() / 2 }
            fn side_part(&self, parts: u8) -> u8 { self.side() / parts }
        }
        fn third<S: Shape>(s: &S) -> u8 { s.side_part(3) }
    };
    // The body of a method in a trait holds for the implementations that do not replace
    // it, so its postcondition is not a `returns` clause: the outer tool writes it as
    // `default_ensures`. `Self` is the implementing type.
    let fs = infer("trait_default_method", &code);
    let f = get(&fs, "half_side");
    assert_eq!(strs(&f.ensures), ["ret == (<Self as crate::Shape>::spec_side(self) / 2) as u8"]);
    assert_eq!(f.returns, None);
    // What the body requires is a precondition of the trait's method.
    assert_eq!(strs(&get(&fs, "side_part").requires), ["parts != 0"]);
    // So a caller waits for it, also where the implementation that runs is not known.
    assert_eq!(get(&fs, "third").callees[0].name, "crate::Shape::side_part");
}

#[test]
fn generic_functions() {
    let code = verus_code! {
        use vstd::prelude::*;
        struct Pair<A, B> { a: A, b: B }
        enum Tree<T> { Leaf, Node(T) }
        struct Buffer<T, const N: usize> { items: [T; N] }
        fn pick<T>(a: T, b: T, first: bool) -> T { if first { a } else { b } }
        impl<A, B> Pair<A, B> {
            fn swap(self) -> Pair<B, A> { Pair { a: self.b, b: self.a } }
            fn first(&self) -> &A { &self.a }
        }
        impl<T> Tree<T> {
            fn value(&self) -> Option<&T> {
                match self { Tree::Leaf => None, Tree::Node(t) => Some(t) }
            }
        }
        impl<T, const N: usize> Buffer<T, N> {
            fn capacity(&self) -> usize { N }
        }
    };
    let fs = infer_and_round_trip("generic_functions", &code);
    let returns = |name: &str| get(&fs, name).returns.clone().unwrap();
    assert_eq!(returns("pick"), "if first { a } else { b }");
    // A constructor of a generic type is written with its type arguments.
    assert_eq!(returns("swap"), "(crate::Pair::<B, A> { a: self.b, b: self.a })");
    // The field is borrowed where the function returns a reference.
    assert_eq!(returns("first"), "&self.a");
    assert_eq!(
        returns("value"),
        "if self is Leaf { None::<&T> } else { Some::<&T>(&self->Node_0) }"
    );
    // A const parameter used as a value.
    assert_eq!(returns("capacity"), "N");
}

#[test]
fn generic_result_types() {
    let code = verus_code! {
        extern crate alloc;
        use vstd::prelude::*;
        use alloc::rc::Rc;
        struct Point { x: u8 }
        pub open spec fn allowed<T>(t: T) -> bool { true }
        pub uninterp spec fn seen<T>(t: T) -> bool;
        #[verifier::external_body]
        fn see<T>(t: T) -> (r: bool) ensures r == seen(t) { true }
        fn any<T>(a: T) -> (r: T) ensures allowed(r) { a }
        fn any_item<I: Iterator>(x: I::Item) -> (r: I::Item) ensures allowed(r) { x }
        fn boxed(a: u8) -> (r: Box<Point>) ensures r.x <= a { Box::new(Point { x: a }) }
        fn shared(a: u8) -> (r: Rc<Point>) ensures r.x <= a { Rc::new(Point { x: a }) }
        fn calls_any<T>(a: T) -> bool { see(any(a)) }
        fn calls_any_item<I: Iterator>(x: I::Item) -> bool { see(any_item::<I>(x)) }
        fn calls_boxed(a: u8) -> bool { see(boxed(a)) }
        fn calls_shared(a: u8) -> bool { see(shared(a)) }
    };
    // As in `quantified_result_types`, each result stays a quantified variable.
    let fs = infer_and_round_trip("generic_result_types", &code);
    for (function, typ) in [
        ("calls_any", "T"),
        // An associated type names the trait, by its public path.
        ("calls_any_item", "<I as core::iter::Iterator>::Item"),
        ("calls_boxed", "Box<crate::Point>"),
        ("calls_shared", "alloc::rc::Rc<crate::Point>"),
    ] {
        let ensures = &get(&fs, function).ensures;
        assert!(ensures[0].starts_with(&format!("exists|r1: {}| ", typ)), "{}", ensures[0]);
    }
}

#[test]
fn tuple_elements() {
    let code = verus_code! {
        use vstd::prelude::*;
        struct Counter { len: u32 }
        fn bounds(c: &Counter) -> (usize, Option<usize>) {
            (c.len as usize, Some(c.len as usize))
        }
    };
    let fs = infer_and_round_trip("tuple_elements", &code);
    // Each element is cast to its type in the tuple, as is the argument of `Some`.
    assert_eq!(
        get(&fs, "bounds").returns.as_deref(),
        Some("(c.len as usize, Some::<usize>(c.len as usize))")
    );
}

#[test]
fn function_values() {
    let code = verus_code! {
        use vstd::prelude::*;
        fn apply<F: FnOnce() -> u8>(f: F) -> u8 { f() }
    };
    let fs = infer_and_round_trip("function_values", &code);
    // Calling a function value is specified by the value's own precondition and postcondition.
    let apply = get(&fs, "apply");
    assert_eq!(strs(&apply.requires), ["call_requires(f, ())"]);
    assert_eq!(strs(&apply.ensures), ["call_ensures(f, (), ret)"]);
}

#[test]
fn named_function_value() {
    let code = verus_code! {
        use vstd::prelude::*;
        fn twice(x: u8) -> (ret: u8)
            requires x < 100,
            ensures ret == 2 * x,
        { x + x }
        fn apply<F: Fn(u8) -> u8>(f: F, x: u8) -> (ret: u8)
            requires call_requires(f, (x,)),
            ensures call_ensures(f, (x,), ret),
        { f(x) }
        fn apply_twice(x: u8) -> u8 { apply(twice, x) }
    };
    let fs = infer_and_round_trip("named_function_value", &code);
    // Where the function value is a named function, `call_requires` and `call_ensures` are
    // that function's precondition and postcondition.
    let apply_twice = get(&fs, "apply_twice");
    assert_eq!(strs(&apply_twice.requires), ["x < 100"]);
    assert_eq!(strs(&apply_twice.ensures), ["2 * x <= u8::MAX"]);
    assert_eq!(apply_twice.returns.as_deref(), Some("(2 * x) as u8"));
    // The function is a callee, so that a specification it still lacks is inferred first.
    let callees: Vec<&str> = apply_twice.callees.iter().map(|c| c.name.as_str()).collect();
    assert_eq!(callees, ["crate::apply", "crate::twice"]);
}

#[test]
fn trait_method_function_value() {
    let code = verus_code! {
        use vstd::prelude::*;
        fn element<T>(v: &[T], i: usize) -> Option<&T> { v.get(i) }
        fn convert<T>(t: [T; 2]) -> [T; 2] { t.into() }
    };
    let fs = infer_and_round_trip("trait_method_function_value", &code);
    // vstd specifies `get` on a slice as `call_ensures(<I as SliceIndex<[T]>>::get, ..)`.
    // For the index type `usize` that trait method has one implementation, whatever `T` is,
    // and the specification is the one that the trait and that implementation give `get`.
    assert_eq!(
        strs(&get(&fs, "element").ensures),
        ["if ret is None { !<usize as vstd::slice::SliceIndexSpec<[T]>>::in_bounds(&i, v) } \
          else { <usize as vstd::slice::SliceIndexSpec<[T]>>::in_bounds(&i, v) && \
          <usize as vstd::slice::SliceIndexSpec<[T]>>::index_postcondition(&i, v, \
          ret->Some_0) }"]
    );
    // vstd specifies `into` with `call_ensures(<U as From<T>>::from, ..)` too. Verus has no
    // declaration of `from` for these types, so that says nothing and is left out.
    assert_eq!(
        get(&fs, "convert").returns.as_deref(),
        Some("<[T; 2] as vstd::std_specs::convert::IntoSpec<[T; 2]>>::into_spec(t)")
    );
}

#[test]
fn function_value_with_mut_ref_parameter() {
    let code = verus_code! {
        use vstd::prelude::*;
        fn fill(output: &mut [u8], input: &[u8]) { output[..2].copy_from_slice(input) }
    };
    let fs = infer_and_round_trip("function_value_with_mut_ref_parameter", &code);
    // vstd specifies `output[..2]` as `call_ensures(<I as SliceIndex<[T]>>::index_mut, ..)`,
    // whose arguments and result are mutable references. The trait's specification of
    // `index_mut` relates what they point to at first and in the end.
    // Quantifiers directly inside one another are written as one quantifier, and what does
    // not depend on the quantified variables is written outside it.
    let fill = get(&fs, "fill");
    assert_eq!(
        strs(&fill.requires),
        [
            "<[u8] as vstd::std_specs::core::IndexSpec<core::ops::RangeTo<usize>>>::index_req(\
             &*output, &(core::ops::RangeTo::<usize> { end: 2 }))",
            "forall|r1: &[u8], r2: &[u8], r3: &[u8]| <core::ops::RangeTo<usize> as \
             vstd::slice::SliceIndexSpec<[u8]>>::index_mut_postcondition(\
             &(core::ops::RangeTo::<usize> { end: 2 }), &*output, r1, r2, r3) ==> r2@.len() == \
             input@.len()"
        ]
    );
    assert_eq!(
        strs(&fill.ensures),
        ["exists|r2: &[u8], r3: &[u8]| <core::ops::RangeTo<usize> as \
          vstd::slice::SliceIndexSpec<[u8]>>::index_mut_postcondition(\
          &(core::ops::RangeTo::<usize> { end: 2 }), &*old(output), &*final(output), r2, r3) \
          && r3@ == input@"]
    );
}

#[test]
fn trait_bound_call() {
    let code = verus_code! {
        use vstd::prelude::*;
        fn smaller<T: Ord>(a: T, b: T) -> bool { a < b }
    };
    // vstd specifies `<` on a type parameter through the trait's spec functions, and only
    // for types whose comparison follows them. Its `default_ensures` is not used: the type
    // may have its own `lt`.
    let fs = infer_and_round_trip("trait_bound_call", &code);
    assert_eq!(
        strs(&get(&fs, "smaller").ensures),
        ["<T as vstd::std_specs::cmp::PartialOrdSpec<T>>::obeys_partial_cmp_spec() ==> ret == \
             (<T as vstd::std_specs::cmp::PartialOrdSpec<T>>::partial_cmp_spec(&a, &b) == \
             Some::<core::cmp::Ordering>(core::cmp::Ordering::Less))"]
    );
}

#[test]
fn trait_method_implementation() {
    let code = verus_code! {
        use vstd::prelude::*;
        pub trait Shape { fn area(&self) -> u32; }
        pub struct Square { pub side: u8 }
        impl Shape for Square {
            fn area(&self) -> (ret: u32)
                ensures ret == self.side * self.side,
            { (self.side as u32) * (self.side as u32) }
        }
        pub struct Unit;
        impl Shape for Unit {
            fn area(&self) -> u32 { 1 }
        }
        fn square_area(s: Square) -> u32 { s.area() }
        fn unit_area(s: Unit) -> u32 { s.area() }
        fn any_area<T: Shape>(s: T) -> u32 { s.area() }
    };
    // Not pasted: the test's `paste` would take the trait's declaration of `area` for the
    // function to specify.
    let fs = infer("trait_method_implementation", &code);
    let callees = |name: &str| -> Vec<(&str, bool)> {
        get(&fs, name).callees.iter().map(|c| (c.name.as_str(), c.has_ensures)).collect()
    };
    // A call to a trait method on a type whose implementation is known has the
    // specification of that implementation, which is the callee.
    assert_eq!(get(&fs, "square_area").returns.as_deref(), Some("(s.side * s.side) as u32"));
    assert_eq!(callees("square_area"), [("test_crate::Square::area", true)]);
    // An implementation with no specification is a callee that can still get one.
    assert_eq!(callees("unit_area"), [("test_crate::Unit::area", false)]);
    // For a type parameter no function is the callee: see `trait_method_of_type_parameter`.
    assert_eq!(callees("any_area"), []);
}

#[test]
fn trait_method_of_type_parameter() {
    let code = verus_code! {
        use vstd::prelude::*;
        pub trait Shape {
            fn area(&self) -> u8;
            fn scale(&self, by: &mut u8);
            fn side(&mut self) -> &mut u8;
        }
        fn area_of<T: Shape>(s: &T) -> u8 { s.area() }
        fn half_area<T: Shape>(s: &T) -> u8 { s.area() / 2 }
        fn scaled<T: Shape>(s: &T, by: &mut u8) { s.scale(by); *by = *by / 2; }
        fn side_of<T: Shape>(s: &mut T) -> &mut u8 { s.side() }
    };
    let fs = infer_and_round_trip("trait_method_of_type_parameter", &code);
    // The trait says nothing about `area`, and which implementation runs is not known. The
    // result is what that implementation's postcondition allows, written `call_ensures`.
    // The caller does not wait for a specification of the trait's method.
    let f = get(&fs, "area_of");
    assert_eq!(strs(&f.ensures), ["call_ensures(<T as crate::Shape>::area, (s,), ret)"]);
    assert!(f.callees.is_empty());
    assert_eq!(
        strs(&get(&fs, "half_area").ensures),
        [
            "exists|r1: u8| call_ensures(<T as crate::Shape>::area, (s,), r1) && ret == (r1 / 2) as u8"
        ]
    );
    // A mutable reference that is passed on is a reference of its own, r2, of which only
    // the values it points to are known.
    assert_eq!(
        strs(&get(&fs, "scaled").ensures),
        ["exists|r2: &mut u8| call_ensures(<T as crate::Shape>::scale, (s, r2), ()) && \
          *r2 == *old(by) && *final(by) == (*final(r2) / 2) as u8"]
    );
    // Likewise one that is returned, r3.
    assert_eq!(
        strs(&get(&fs, "side_of").ensures),
        ["exists|r2: &mut T, r3: &mut u8| *final(s) == *final(r2) && \
          call_ensures(<T as crate::Shape>::side, (r2,), r3) && *r2 == *old(s) && \
          *ret == *r3 && *final(r3) == *final(ret)"]
    );
}

#[test]
fn trait_method_precondition() {
    let code = verus_code! {
        use vstd::prelude::*;
        // As the tool writes a trait: each method requires what its implementation states
        // in a spec function, which is `true` unless the implementation says otherwise.
        pub trait Shape: Sized {
            open spec fn area_requires(&self, scale: u8) -> bool { true }
            fn area(&self, scale: u8) -> u8
                requires Self::area_requires(self, scale);
            open spec fn unit_requires(&self) -> bool { true }
            fn unit(self) -> u8
                requires Self::unit_requires(&self);
        }
        pub struct Square { pub side: u8 }
        impl Shape for Square {
            fn area(&self, scale: u8) -> u8 { self.side * scale }
            fn unit(self) -> u8 { self.side + 1 }
        }
        pub struct Dot;
        impl Shape for Dot {
            open spec fn area_requires(&self, scale: u8) -> bool { scale < 10 }
            fn area(&self, scale: u8) -> u8 { scale + 1 }
            fn unit(self) -> u8 { 1 }
        }
        pub struct Line;
        impl Shape for Line {
            open spec fn area_requires(&self, scale: u8) -> bool { false }
            fn area(&self, scale: u8) -> u8 { scale }
            fn unit(self) -> u8 { 1 }
        }
        fn any_area<T: Shape>(s: &T) -> u8 { s.area(2) }
        fn square_area(s: &Square) -> u8 { s.area(2) }
        fn dot_area(s: &Dot, scale: u8) -> u8 { s.area(scale) }
        fn line_area(s: &Line) -> u8 { s.area(2) }
    };
    let fs = infer("trait_method_precondition", &code);
    // What an implementation's method requires is reported as the body of that function.
    let f = get(&fs, "Square::area");
    assert_eq!(f.requires_fn.as_deref(), Some("area_requires"));
    assert_eq!(strs(&f.requires), ["self.side * scale <= u8::MAX"]);
    // The function takes `self` by reference where the method takes it by value.
    assert_eq!(strs(&get(&fs, "Square::unit").requires), ["(*self).side + 1 <= u8::MAX"]);
    // A method that requires nothing leaves the function as the trait has it.
    assert_eq!(get(&fs, "Dot::unit").requires_fn, None);
    // An implementation that states a precondition is specified.
    assert_eq!(get(&fs, "Dot::area").status, "skipped");
    // A caller requires what the implementation that runs states, or else the trait:
    // `true` for `Square`, which states nothing yet.
    assert_eq!(strs(&get(&fs, "any_area").requires), ["<T as crate::Shape>::area_requires(s, 2)"]);
    assert!(get(&fs, "square_area").requires.is_empty());
    let f = get(&fs, "dot_area");
    assert_eq!(strs(&f.requires), ["scale < 10"]);
    assert!(f.callees[0].has_requires);
    // `false` is what the tool writes for a method whose precondition it could not infer.
    // The method is still unspecified, also for its callers, which keep the call.
    let f = get(&fs, "Line::area");
    assert_eq!(
        (f.status.as_str(), f.trait_requires_fn.as_deref()),
        ("inferred", Some("area_requires"))
    );
    let f = get(&fs, "line_area");
    assert_eq!(strs(&f.requires), ["<crate::Line as crate::Shape>::area_requires(s, 2)"]);
    assert!(!f.callees[0].has_requires);
}

#[test]
fn quantified_reference_of_callee() {
    let code = verus_code! {
        use vstd::prelude::*;
        pub trait Shape { fn scale(&self, by: &mut u8); }
        pub struct Square { pub side: u8 }
        impl Shape for Square {
            fn scale(&self, by: &mut u8)
                ensures *final(by) == self.side,
            { *by = self.side }
        }
        fn scaled<T: Shape>(s: &T, by: &mut u8)
            ensures exists|r: &mut u8| call_ensures(T::scale, (s, r), ())
                && *r == *old(by) && *final(by) == *final(r) / 2,
        { s.scale(by); *by = *by / 2; }
        fn square(q: &Square) -> u8 { let mut by = 0; scaled(q, &mut by); by }
    };
    let fs = infer_and_round_trip("quantified_reference_of_callee", &code);
    // For a known type, `call_ensures` is the implementation's postcondition. The reference
    // r is then only read for the values it points to, which the postcondition gives.
    assert_eq!(get(&fs, "square").returns.as_deref(), Some("(q.side / 2) as u8"));
}

#[test]
fn trait_method_implementation_in_vstd() {
    let code = verus_code! {
        use vstd::prelude::*;
        fn copy(v: &Vec<u8>) -> Vec<u8> { v.clone() }
    };
    let fs = infer_and_round_trip("trait_method_implementation_in_vstd", &code);
    // vstd has no specification for `Clone::clone`, and one for its implementation for
    // `Vec`. That one takes its argument by value where `v` is a reference, and uses `=~=`.
    let copy = get(&fs, "copy");
    assert_eq!(
        strs(&copy.ensures),
        [
            "vstd::std_specs::vec::spec_vec_len(&ret) == vstd::std_specs::vec::spec_vec_len(v)",
            "forall|i: int| 0 <= i && i < vstd::std_specs::vec::spec_vec_len(v) ==> \
             vstd::pervasive::cloned(v@[i], ret@[i])",
            "vstd::std_specs::vec::vec_clone_trigger(*v, ret)",
            "v@ =~= ret@ ==> v@ == ret@"
        ]
    );
    // The implementation is specified, though the trait's method is not.
    assert!(copy.callees.iter().all(|c| c.has_ensures));
}

#[test]
fn trait_spec_function_of_concrete_types() {
    let code = verus_code! {
        use vstd::prelude::*;
        fn is_bom(input: &[u8]) -> bool { input == b"\xef\xbb\xbf" }
    };
    // vstd gives the result of `==` under the condition `obeys_eq_spec()`. For these types
    // that is `true`, by the bodies of the implementations for references, for a slice and
    // an array, and for `u8`; so the result is one expression.
    let fs = infer_and_round_trip("trait_spec_function_of_concrete_types", &code);
    assert_eq!(
        get(&fs, "is_bom").returns.as_deref(),
        Some(
            "<&[u8] as vstd::std_specs::cmp::PartialEqSpec<&[u8; 3]>>::eq_spec(&input, \
             &b\"\\xef\\xbb\\xbf\")"
        )
    );
}

#[test]
fn int_cast() {
    let code = verus_code! {
        use vstd::prelude::*;
        fn tail(v: &[u8], n: usize) -> &[u8] { v.split_at(n).1 }
    };
    let fs = infer("int_cast", &code);
    // vstd's specification of `split_at` casts its argument to `int`.
    let ensures = &get(&fs, "tail").ensures[0];
    assert!(ensures.contains("v@.subrange(n as int, v@.len() as int)"), "{}", ensures);
}

/// The spec functions that `f`'s specification asks for: (type, variant, field, name).
fn helpers(f: &F) -> Vec<(&str, Option<&str>, Option<&str>, &str)> {
    f.helpers
        .iter()
        .map(|h| (h.typ.as_str(), h.variant.as_deref(), h.field.as_deref(), h.name.as_str()))
        .collect()
}

#[test]
fn private_fields() {
    let code = verus_code! {
        use vstd::prelude::*;
        pub mod m {
            use vstd::prelude::*;
            pub struct Reader { line: u64 }
            impl Reader {
                pub fn new() -> Self { Reader { line: 1 } }
                pub fn line(&self) -> u64 { self.line }
                fn private_line(&self) -> u64 { self.line }
            }
        }
    };
    // The pasted source would not verify: the spec functions do not exist yet.
    let fs = infer("private_fields", &code);
    // Verus does not let the specification of a public function name a private field. It
    // calls a spec function instead, and asks for that function to be added to the type.
    let line = get(&fs, "line");
    assert_eq!(line.returns.as_deref(), Some("self.spec_line()"));
    assert_eq!(helpers(line), [("crate::m::Reader", None, Some("line"), "spec_line")]);
    // The same for constructing a value of a type that has private fields.
    let new = get(&fs, "new");
    assert_eq!(new.returns.as_deref(), Some("crate::m::Reader::spec_new(1)"));
    assert_eq!(helpers(new), [("crate::m::Reader", None, None, "spec_new")]);
    // A function that is itself private names the field.
    let private_line = get(&fs, "private_line");
    assert_eq!(private_line.returns.as_deref(), Some("self.line"));
    assert!(private_line.helpers.is_empty());
}

#[test]
fn private_enum() {
    let code = verus_code! {
        use vstd::prelude::*;
        pub mod m {
            use vstd::prelude::*;
            enum Slot { Empty, Full(u8) }
            pub struct Arena { slot: Slot }
            impl Arena {
                pub fn empty() -> Self { Arena { slot: Slot::Empty } }
                pub fn get(&self) -> u8 {
                    match &self.slot { Slot::Full(v) => *v, Slot::Empty => 0 }
                }
            }
        }
    };
    let fs = infer("private_enum", &code);
    // An enum's spec functions are per variant. Testing for a variant with `is` is allowed.
    let empty = get(&fs, "empty");
    assert_eq!(
        empty.returns.as_deref(),
        Some("crate::m::Arena::spec_new(crate::m::Slot::spec_empty())")
    );
    assert_eq!(
        helpers(empty),
        [
            ("crate::m::Slot", Some("Empty"), None, "spec_empty"),
            ("crate::m::Arena", None, None, "spec_new")
        ]
    );
    let g = get(&fs, "get");
    assert_eq!(
        g.returns.as_deref(),
        Some("if self.spec_slot() is Full { self.spec_slot().spec_full_0() } else { 0 }")
    );
    assert_eq!(
        helpers(g),
        [
            ("crate::m::Arena", None, Some("slot"), "spec_slot"),
            ("crate::m::Slot", Some("Full"), Some("0"), "spec_full_0")
        ]
    );
}

#[test]
fn existing_spec_functions_for_private_fields() {
    let code = verus_code! {
        use vstd::prelude::*;
        pub mod m {
            use vstd::prelude::*;
            pub struct Reader { line: u64, buffer: Box<u8> }
            impl Reader {
                pub closed spec fn line_view(&self) -> u64 { self.line }
                pub closed spec fn make(line: u64, buffer: Box<u8>) -> Self { Reader { line, buffer } }
                pub closed spec fn first_byte(&self) -> u8 { *self.buffer }
                pub fn new(buffer: Box<u8>) -> (r: Self)
                    ensures r == Self::make(1, buffer),
                { Reader { line: 1, buffer } }
                pub fn line(&self) -> (r: u64)
                    ensures r == self.line_view(),
                { self.line }
                pub fn next_line(&self) -> u64 { if self.line < 100 { self.line + 1 } else { 0 } }
                pub fn first_line(buffer: Box<u8>) -> u64 { Reader::new(buffer).line() }
                pub fn buffer(&self) -> &Box<u8> { &self.buffer }
            }
        }
        fn outside(buffer: Box<u8>) -> u64 { m::Reader::new(buffer).line() }
    };
    let fs = infer("existing_spec_functions_for_private_fields", &code);
    // A spec function that reads the field, whatever its name, is used and none is asked for.
    let next_line = get(&fs, "next_line");
    assert_eq!(
        next_line.returns.as_deref(),
        Some("(if self.line_view() < 100 { self.line_view() + 1 } else { 0 }) as u64")
    );
    assert!(next_line.helpers.is_empty());
    // Inside the module, where Verus sees the bodies of `make` and `line_view`, so does the
    // analysis: the line of `make(1, buffer)` is 1.
    assert_eq!(get(&fs, "first_line").returns.as_deref(), Some("1u64"));
    // Outside the module they stay as calls. `make` is called through its type.
    assert_eq!(
        get(&fs, "outside").returns.as_deref(),
        Some("crate::m::Reader::make(1, buffer).line_view()")
    );
    // `first_byte` reads `buffer` but returns `u8`, not the field's type `Box<u8>`, so it does
    // not stand for the field.
    let buffer = get(&fs, "buffer");
    assert_eq!(buffer.returns.as_deref(), Some("&self.spec_buffer()"));
    assert_eq!(helpers(buffer), [("crate::m::Reader", None, Some("buffer"), "spec_buffer")]);
}

#[test]
fn existing_spec_function_for_enum_field() {
    let code = verus_code! {
        use vstd::prelude::*;
        pub mod m {
            use vstd::prelude::*;
            pub(crate) enum Table { Fixed(u8), Other(u16) }
            impl Table {
                pub open(crate) spec fn fixed(&self) -> u8 { self->Fixed_0 }
                pub fn get(&self) -> u8 { match self { Table::Fixed(a) => *a, _ => 0 } }
            }
        }
    };
    let fs = infer("existing_spec_function_for_enum_field", &code);
    // Verus gives an enum a spec function for each field, visible where the enum is. The
    // specification of a public function cannot call that one; it can call `fixed`.
    let g = get(&fs, "get");
    assert_eq!(g.returns.as_deref(), Some("if self is Fixed { self.fixed() } else { 0 }"));
    assert!(g.helpers.is_empty());
}

#[test]
fn private_type_of_field() {
    let code = verus_code! {
        use vstd::prelude::*;
        pub mod m {
            #[derive(Clone, Copy)]
            enum Kind { A, B }
            pub struct S { kind: Kind, n: u8 }
            impl S {
                pub fn with(&self, n: u8) -> S { S { kind: self.kind, n } }
                pub fn reset(&self) -> S { S { kind: self.kind, n: 0 } }
            }
        }
        fn outside(s: &m::S) -> m::S { s.with(3) }
    };
    let fs = infer("private_type_of_field", &code);
    // A spec function for the field `kind` has the private type `Kind` in its signature.
    // Verus cannot process a module that reads such a specification and cannot see the type.
    // That is `outside` for `with`; `reset` has no caller outside `m`.
    assert_eq!(
        get(&fs, "with").reason.as_deref(),
        Some("cannot name the type test_crate::m::Kind in every caller")
    );
    assert_eq!(
        get(&fs, "reset").returns.as_deref(),
        Some("crate::m::S::spec_new(self.spec_kind(), 0)")
    );
}

#[test]
fn helper_body_visibility() {
    let code = verus_code! {
        use vstd::prelude::*;
        pub mod m {
            pub struct Hidden { x: u8 }
            pub struct Shared { pub(crate) x: u8 }
            pub fn hidden_x(v: &Hidden) -> u8 { v.x }
            pub fn shared_x(v: &Shared) -> u8 { v.x }
            pub mod inner {
                pub struct Near { pub(super) x: u8 }
                pub fn near_x(v: &Near) -> u8 { v.x }
            }
        }
    };
    let fs = infer("helper_body_visibility", &code);
    // The body of a spec function for a field is visible wherever the type's fields are:
    // only in the type's module (a `closed` function), or in the scope given for `open(..)`.
    let open = |name: &str| get(&fs, name).helpers[0].open.clone();
    assert_eq!(open("hidden_x"), None);
    assert_eq!(open("shared_x").as_deref(), Some("crate"));
    assert_eq!(open("near_x").as_deref(), Some("in crate::m"));
}

#[test]
fn constant_in_specification() {
    let code = verus_code! {
        use vstd::prelude::*;
        const LIMIT: u8 = 10;
        fn below_limit(a: u8) -> bool { a < LIMIT }
    };
    let fs = infer_and_round_trip("constant_in_specification", &code);
    assert_eq!(get(&fs, "below_limit").returns.as_deref(), Some("a < crate::LIMIT"));
}

#[test]
fn exec_constant() {
    let code = verus_code! {
        use vstd::prelude::*;
        struct Symbol(u8);
        exec const PAD: Symbol = Symbol(61);
    };
    // A constant's specification names its value as the constant, and is an `ensures`
    // clause: `exec const PAD: Symbol ensures PAD == .. { .. }`.
    let fs = infer("exec_constant", &code);
    let pad = get(&fs, "PAD");
    assert_eq!(strs(&pad.ensures), ["PAD == crate::Symbol(61)"]);
    assert_eq!(pad.ret_name.as_deref(), Some("PAD"));
    assert_eq!(pad.returns, None);
}

#[test]
fn type_exported_from_private_module() {
    let code = verus_code! {
        use vstd::prelude::*;
        pub mod shapes {
            mod square {
                pub struct Square { pub side: u8 }
                pub fn make(side: u8) -> Square { Square { side } }
            }
            pub use square::Square;
        }
        pub fn unit() -> shapes::Square { shapes::Square { side: 1 } }
    };
    let fs = infer_and_round_trip("type_exported_from_private_module", &code);
    // A type is named by the path of its definition where that path can be used.
    assert_eq!(
        get(&fs, "make").returns.as_deref(),
        Some("(crate::shapes::square::Square { side: side })")
    );
    // Elsewhere `square` is private, and the type is named by the path that exports it.
    assert_eq!(get(&fs, "unit").returns.as_deref(), Some("(crate::shapes::Square { side: 1 })"));
}

#[test]
fn standard_types_without_prelude() {
    let code = "
        #![no_std]
        extern crate alloc;
        use vstd::prelude::*;
        verus! {
            pub fn none() -> Option<alloc::vec::Vec<u8>> { None }
            pub fn boxed(x: u8) -> alloc::boxed::Box<u8> { alloc::boxed::Box::new(x) }
        }
    ";
    // A `no_std` crate has no `Vec` or `Box` in scope: they are written by their paths.
    let options = ["observer=spec-infer", "no-auto-import-verus_builtin"];
    let result = verify_one_file("standard_types_without_prelude", code.to_string(), &options);
    let fs = parse(match &result {
        Ok(err) | Err(err) => err,
    });
    assert_eq!(get(&fs, "none").returns.as_deref(), Some("None::<alloc::vec::Vec<u8>>"));
    assert_eq!(get(&fs, "boxed").returns.as_deref(), Some("alloc::boxed::Box::new(x)"));
    let pasted = paste(code, &fs);
    let result = verify_one_file("standard_types_without_prelude_pasted", pasted, &options[1..]);
    assert!(result.is_ok(), "pasted source does not verify");
}

#[test]
fn mut_ref_parameter() {
    let code = verus_code! {
        use vstd::prelude::*;
        struct Pair { a: u8, b: u8 }
        fn increment(x: &mut u8) { *x = *x + 1; }
        fn read(p: &mut Pair) -> u8 { p.a }
        fn replace(x: &mut u8) -> u8 { let before = *x; *x = 5; before }
    };
    let fs = infer_and_round_trip("mut_ref_parameter", &code);
    // In `requires`, `*x` is the value at entry. In `ensures` that is `*old(x)`, and
    // `*final(x)` is the value the function leaves.
    let increment = get(&fs, "increment");
    assert_eq!(strs(&increment.requires), ["*x + 1 <= u8::MAX"]);
    assert_eq!(strs(&increment.ensures), ["*final(x) == *old(x) + 1"]);
    // A parameter that is only read is stated to be unchanged.
    let read = get(&fs, "read");
    assert_eq!(strs(&read.ensures), ["*final(p) == *old(p)"]);
    assert_eq!(read.returns.as_deref(), Some("old(p).a"));
    // A value read before a write is the value at entry.
    let replace = get(&fs, "replace");
    assert_eq!(strs(&replace.ensures), ["*final(x) == 5"]);
    assert_eq!(replace.returns.as_deref(), Some("*old(x)"));
}

#[test]
fn mut_ref_field_assignment() {
    let code = verus_code! {
        use vstd::prelude::*;
        struct Pair { a: u8, b: u8 }
        enum Slot { Empty, Full(u8) }
        fn set_a(p: &mut Pair, a: u8) { p.a = a; }
        fn local(a: u8) -> Pair { let mut p = Pair { a: 0, b: 0 }; p.a = a; p }
        fn fill(s: &mut Slot, x: u8) {
            match s { Slot::Full(v) => { *v = x; } Slot::Empty => {} }
        }
    };
    let fs = infer_and_round_trip("mut_ref_field_assignment", &code);
    // The new value is the whole struct, with the other fields as they were.
    assert_eq!(
        strs(&get(&fs, "set_a").ensures),
        ["*final(p) == (crate::Pair { a: a, b: old(p).b })"]
    );
    assert_eq!(get(&fs, "local").returns.as_deref(), Some("(crate::Pair { a: a, b: 0 })"));
    // A write to a field of an enum variant happens where the value is that variant.
    assert_eq!(
        strs(&get(&fs, "fill").ensures),
        ["*final(s) == (if (*old(s)) is Full { crate::Slot::Full(x) } else { *old(s) })"]
    );
}

#[test]
fn mut_ref_branches() {
    let code = verus_code! {
        use vstd::prelude::*;
        fn bump(x: &mut u8, big: bool) -> bool {
            if big { *x = *x + 10; true } else { *x = *x + 1; false }
        }
    };
    let fs = infer_and_round_trip("mut_ref_branches", &code);
    // The result and the final value are merged separately over the two branches, each into
    // one conditional value.
    let bump = get(&fs, "bump");
    assert_eq!(
        strs(&bump.ensures),
        ["*final(x) == (if big { *old(x) + 10 } else { *old(x) + 1 })"]
    );
    assert_eq!(bump.returns.as_deref(), Some("big"));
}

#[test]
fn mut_ref_passed_to_callee() {
    let code = verus_code! {
        use vstd::prelude::*;
        struct Holder { count: u8, other: u8 }
        fn increment(x: &mut u8)
            requires *x < 255,
            ensures *final(x) == *old(x) + 1,
        { *x = *x + 1; }
        fn of_local(a: u8) -> u8 { let mut v = a; increment(&mut v); v }
        fn of_parameter_twice(x: &mut u8) { increment(x); increment(x); }
        fn of_field(h: &mut Holder) { increment(&mut h.count); }
        fn local_reference(a: u8) -> u8 { let mut v = a; let r = &mut v; *r = 5; v }
    };
    let fs = infer_and_round_trip("mut_ref_passed_to_callee", &code);
    // The callee's `*final(x) == ..` gives the new value of what was borrowed.
    let of_local = get(&fs, "of_local");
    assert_eq!(strs(&of_local.requires), ["a < 255"]);
    assert_eq!(of_local.returns.as_deref(), Some("(a + 1) as u8"));
    let twice = get(&fs, "of_parameter_twice");
    assert_eq!(strs(&twice.requires), ["*x < 255", "*x + 1 < 255"]);
    assert_eq!(strs(&twice.ensures), ["*final(x) == *old(x) + 1 + 1"]);
    let of_field = get(&fs, "of_field");
    assert_eq!(strs(&of_field.requires), ["h.count < 255"]);
    assert_eq!(
        strs(&of_field.ensures),
        ["*final(h) == (crate::Holder { count: (old(h).count + 1) as u8, other: old(h).other })"]
    );
    // A write through a reference to a local changes the local.
    assert_eq!(get(&fs, "local_reference").returns.as_deref(), Some("5u8"));
}

#[test]
fn mut_ref_callee_without_final_value() {
    let code = verus_code! {
        use vstd::prelude::*;
        struct Holder { items: Vec<u8>, count: u8 }
        fn push_to_parameter(v: &mut Vec<u8>, x: u8) { v.push(x); }
        fn push_to_field(h: &mut Holder, x: u8) { h.items.push(x); }
    };
    // vstd's specification of `push` describes the view of the final vector,
    // `final(vec)@ == old(vec)@.push(value)`, not the vector itself.
    let (fs, pasted_result) = round_trip("mut_ref_callee_without_final_value", &code);
    // Where the vector is the parameter, the same can be said of the parameter.
    assert_eq!(strs(&get(&fs, "push_to_parameter").ensures), ["final(v)@ == old(v)@.push(x)"]);
    // Where it is a field, the same is said of that field of the final value; the other
    // fields are unchanged.
    assert_eq!(
        strs(&get(&fs, "push_to_field").ensures),
        [
            "*final(h) == (crate::Holder { items: final(h).items, count: old(h).count })",
            "final(h).items@ == old(h).items@.push(x)"
        ]
    );
    assert!(pasted_result.is_ok());
}

#[test]
fn mut_ref_callee_with_undetermined_field() {
    let code = verus_code! {
        use vstd::prelude::*;
        struct Holder { items: Vec<u8>, count: u8 }
        fn add(h: &mut Holder, x: u8)
            ensures
                *final(h) == (Holder { items: final(h).items, count: old(h).count }),
                final(h).items@ == old(h).items@.push(x),
        { h.items.push(x); }
        fn add_then_count(h: &mut Holder, x: u8) -> u8 { add(h, x); h.count + 1 }
    };
    let fs = infer_and_round_trip("mut_ref_callee_with_undetermined_field", &code);
    // `add` gives the final value as a struct whose `items` refers back to the final value.
    // The other field is known after the call: `count` is still what it was at entry.
    let f = get(&fs, "add_then_count");
    assert_eq!(strs(&f.requires), ["h.count + 1 <= u8::MAX"]);
    assert_eq!(f.returns.as_deref(), Some("(old(h).count + 1) as u8"));
    // What `add` says about `items` is said of the caller's final value.
    assert_eq!(
        strs(&f.ensures),
        [
            "*final(h) == (crate::Holder { items: final(h).items, count: old(h).count })",
            "final(h).items@ == old(h).items@.push(x)"
        ]
    );
}

#[test]
fn mut_ref_result() {
    let code = verus_code! {
        use vstd::prelude::*;
        struct Pair { a: u8, b: u8 }
        fn same(x: &mut u8) -> &mut u8 { x }
        fn set_a(p: &mut Pair, a: u8) -> &mut Pair { p.a = a; p }
        fn b_of(p: &mut Pair) -> &mut u8 { &mut p.b }
        fn either<'a>(x: &'a mut u8, y: &'a mut u8, first: bool) -> &'a mut u8 {
            if first { x } else { y }
        }
    };
    let fs = infer_and_round_trip("mut_ref_result", &code);
    // `*ret` is what the returned reference points to when the function returns, and
    // `*final(ret)` what the caller leaves there, which is where the parameter ends up.
    assert_eq!(strs(&get(&fs, "same").ensures), ["*ret == *old(x)", "*final(x) == *final(ret)"]);
    assert_eq!(
        strs(&get(&fs, "set_a").ensures),
        ["*ret == (crate::Pair { a: a, b: old(p).b })", "*final(p) == *final(ret)"]
    );
    // A reference to a field: the rest of the struct stays as it was.
    assert_eq!(
        strs(&get(&fs, "b_of").ensures),
        ["*final(p) == (crate::Pair { a: old(p).a, b: *final(ret) })", "*ret == old(p).b"]
    );
    // The parameter that is not returned is unchanged.
    assert_eq!(
        strs(&get(&fs, "either").ensures),
        [
            "*final(y) == (if first { *old(y) } else { *final(ret) })",
            "*ret == (if first { *old(x) } else { *old(y) })",
            "*final(x) == (if first { *final(ret) } else { *old(x) })"
        ]
    );
}

#[test]
fn mut_ref_result_of_callee() {
    let code = verus_code! {
        use vstd::prelude::*;
        struct Pair { a: u8, b: u8 }
        fn set_a(p: &mut Pair, a: u8) -> (ret: &mut Pair)
            ensures
                *ret == (Pair { a: a, b: old(p).b }),
                *final(p) == *final(ret),
        { p.a = a; p }
        fn of_local(a: u8) -> Pair {
            let mut p = Pair { a: 0, b: 0 };
            let r = set_a(&mut p, a);
            r.b = 7;
            p
        }
        fn of_parameter(p: &mut Pair, a: u8) { let r = set_a(p, a); r.b = 7; }
    };
    let fs = infer_and_round_trip("mut_ref_result_of_callee", &code);
    // What is written through the returned reference is what the callee's argument ends as.
    assert_eq!(get(&fs, "of_local").returns.as_deref(), Some("(crate::Pair { a: a, b: 7 })"));
    assert_eq!(
        strs(&get(&fs, "of_parameter").ensures),
        ["*final(p) == (crate::Pair { a: a, b: 7 })"]
    );
}

#[test]
fn mut_ref_to_slice() {
    let code = verus_code! {
        use vstd::prelude::*;
        fn head(s: &mut [u8]) -> (r: &mut [u8])
            ensures
                r@.len() <= old(s)@.len(),
                final(s)@ == final(r)@,
        { s }
        fn calls_head(s: &mut [u8]) -> usize { head(s).len() }
        fn copy_if(input: &[u8], output: &mut [u8], b: bool) {
            if b { output.copy_from_slice(input); }
        }
    };
    let fs = infer_and_round_trip("mut_ref_to_slice", &code);
    // A slice has no size, so a quantifier binds a reference to one.
    assert_eq!(
        strs(&get(&fs, "calls_head").ensures),
        ["exists|r2: &[u8]| r2@.len() <= old(s)@.len() && final(s)@ == r2@ && ret == \
             vstd::slice::spec_slice_len(r2)"]
    );
    // For the same reason, two slices are compared by reference.
    assert_eq!(
        strs(&get(&fs, "copy_if").ensures),
        ["if b { final(output)@ == input@ } else { &*final(output) == &*old(output) }"]
    );
}

#[test]
fn vec_element_assignment() {
    let code = verus_code! {
        use vstd::prelude::*;
        fn set(v: &mut Vec<u8>, i: usize, x: u8) { v[i] = x; }
        fn element(v: &mut Vec<u8>, i: usize) -> &mut u8 { &mut v[i] }
    };
    // `v[i] = x` is a call to vstd's `vec_index_mut`, which returns a reference to the
    // element, and a write through it. vstd describes the vector by its view.
    let fs = infer_and_round_trip("vec_element_assignment", &code);
    let set = get(&fs, "set");
    assert_eq!(strs(&set.requires), ["i < v@.len()"]);
    assert_eq!(
        strs(&set.ensures),
        ["final(v)@ == old(v)@.update(i as int, x)", "x == final(v)@[i as int]"]
    );
    assert_eq!(
        strs(&get(&fs, "element").ensures),
        [
            "final(v)@ == old(v)@.update(i as int, *final(ret))",
            "*final(ret) == final(v)@[i as int]",
            "*ret == old(v)@[i as int]"
        ]
    );
}

#[test]
fn vec_element_assignments_in_sequence() {
    let code = verus_code! {
        use vstd::prelude::*;
        fn set_two(v: &mut Vec<u8>, i: usize, j: usize) { v[i] = 0; v[j] = 1; }
    };
    // The second index must be within the vector that the first assignment leaves, which is
    // known by then: the element written is the value assigned.
    let fs = infer_and_round_trip("vec_element_assignments_in_sequence", &code);
    let set_two = get(&fs, "set_two");
    assert_eq!(
        strs(&set_two.requires),
        [
            "i < v@.len()",
            "0 == v@.update(i as int, 0u8)[i as int] ==> j < v@.update(i as int, 0u8).len()"
        ]
    );
    assert_eq!(
        strs(&set_two.ensures),
        [
            "0 == old(v)@.update(i as int, 0u8)[i as int]",
            "final(v)@ == old(v)@.update(i as int, 0u8).update(j as int, 1u8)",
            "1 == final(v)@[j as int]"
        ]
    );
}

#[test]
fn array_element_assignment() {
    let code = verus_code! {
        use vstd::prelude::*;
        struct Table { cells: [u8; 4] }
        fn set(t: &mut Table, i: usize, x: u8) { t.cells[i] = x; }
        fn set_slice(s: &mut [u8], i: usize, x: u8) { s[i] = x; }
        fn set_two(a: &mut [u8; 4], x: u8, y: u8) -> u8 { a[0] = x; a[1] = y; a[0] }
    };
    // vstd has a function for an array, and one for a slice, with one element replaced.
    let fs = infer_and_round_trip("array_element_assignment", &code);
    let set = get(&fs, "set");
    assert_eq!(strs(&set.requires), ["i < t.cells@.len()"]);
    assert_eq!(
        strs(&set.ensures),
        [
            "*final(t) == (crate::Table { cells: vstd::array::spec_array_update(old(t).cells, i as int, x) })"
        ]
    );
    assert_eq!(
        strs(&get(&fs, "set_slice").ensures),
        ["&*final(s) == vstd::slice::spec_slice_update(&*old(s), i as int, x)"]
    );
    // A later assignment, and a read, are of the array that the earlier assignments left.
    let set_two = get(&fs, "set_two");
    assert_eq!(
        strs(&set_two.requires),
        [
            "0 < a@.len()",
            "1 < vstd::array::spec_array_update(*a, 0, x)@.len()",
            "0 < vstd::array::spec_array_update(vstd::array::spec_array_update(*a, 0, x), 1, y)@.len()"
        ]
    );
    assert_eq!(
        strs(&set_two.ensures),
        [
            "*final(a) == vstd::array::spec_array_update(vstd::array::spec_array_update(*old(a), 0, x), 1, y)"
        ]
    );
    assert_eq!(
        set_two.returns.as_deref(),
        Some(
            "vstd::array::spec_array_update(vstd::array::spec_array_update(*old(a), 0, x), 1, y)[0]"
        )
    );
}

#[test]
fn mut_ref_local_reassigned() {
    let code = verus_code! {
        use vstd::prelude::*;
        fn pick(x: &mut u8, y: &mut u8, second: bool) {
            let mut r = x;
            if second { r = y; }
            *r = 1;
        }
    };
    // The write goes to whichever parameter the local reference holds.
    let fs = infer_and_round_trip("mut_ref_local_reassigned", &code);
    assert_eq!(
        strs(&get(&fs, "pick").ensures),
        [
            "*final(x) == (if second { *old(x) } else { 1 })",
            "*final(y) == (if second { 1 } else { *old(y) })"
        ]
    );
}

#[test]
fn mut_ref_in_struct() {
    let code = verus_code! {
        use vstd::prelude::*;
        struct Slab { n: u8, m: u8 }
        struct Entry<'a> { slab: &'a mut Slab, key: u8 }
        fn entry(s: &mut Slab) -> Entry<'_> { Entry { key: s.n, slab: s } }
        fn set(e: Entry<'_>, x: u8) { e.slab.n = x; }
        fn set_behind(e: &mut Entry<'_>, x: u8) { e.slab.n = x; }
        fn read(e: &Entry<'_>) -> u8 { e.slab.n }
        fn into_n(e: Entry<'_>) -> &mut u8 { &mut e.slab.n }
    };
    let fs = infer_and_round_trip("mut_ref_in_struct", &code);
    // A struct that holds a reference is described field by field: what the reference
    // points to at return, and how the borrowed value ends up as what it finally points to.
    assert_eq!(
        strs(&get(&fs, "entry").ensures),
        ["ret.key == old(s).n", "*ret.slab == *old(s)", "*final(s) == *final(ret.slab)"]
    );
    // A reference in a parameter passed by value: `old` for what it points to at entry.
    assert_eq!(
        strs(&get(&fs, "set").ensures),
        ["*final(e.slab) == (crate::Slab { n: x, m: old(e.slab).m })"]
    );
    // Behind `&mut`: the struct at the end holds the same reference, pointing to the new
    // value.
    assert_eq!(
        strs(&get(&fs, "set_behind").ensures),
        [
            "*final(e).slab == (crate::Slab { n: x, m: old(e).slab.m })",
            "*final(final(e).slab) == *final(old(e).slab)",
            "final(e).key == old(e).key"
        ]
    );
    assert_eq!(get(&fs, "read").returns.as_deref(), Some("old(e.slab).n"));
    assert_eq!(
        strs(&get(&fs, "into_n").ensures),
        [
            "*final(e.slab) == (crate::Slab { n: *final(ret), m: old(e.slab).m })",
            "*ret == old(e.slab).n"
        ]
    );
}

#[test]
fn mut_ref_in_option_or_tuple() {
    let code = verus_code! {
        use vstd::prelude::*;
        struct Slab { n: u8, m: u8 }
        fn get(s: &mut Slab, b: bool) -> Option<&mut u8> {
            if b { Some(&mut s.n) } else { None }
        }
        fn set_some(o: Option<&mut u8>) {
            match o { Some(r) => { *r = 3; } None => {} }
        }
        fn pair(s: &mut Slab) -> (&mut u8, u8) { let m = s.m; (&mut s.n, m) }
    };
    let fs = infer_and_round_trip("mut_ref_in_option_or_tuple", &code);
    // The result is given by cases, with the reference named through the variant's field.
    assert_eq!(
        strs(&get(&fs, "get").ensures),
        [
            "*final(s) == (if b { (crate::Slab { n: *final(ret->Some_0), m: old(s).m }) } else { \
             *old(s) })",
            "if b { ret is Some && *ret->Some_0 == old(s).n } else { ret is None }"
        ]
    );
    assert_eq!(strs(&get(&fs, "set_some").ensures), ["o is Some ==> *final(o->Some_0) == 3"]);
    assert_eq!(
        strs(&get(&fs, "pair").ensures),
        [
            "*final(s) == (crate::Slab { n: *final(ret.0), m: old(s).m })",
            "*ret.0 == old(s).n",
            "ret.1 == old(s).m"
        ]
    );
}

#[test]
fn mut_ref_in_callee_result() {
    let code = verus_code! {
        use vstd::prelude::*;
        struct Slab { n: u8, m: u8 }
        fn get(s: &mut Slab, b: bool) -> (r: Option<&mut u8>)
            ensures
                b ==> r is Some && *r->Some_0 == old(s).n
                    && *final(s) == (Slab { n: *final(r->Some_0), m: old(s).m }),
                !b ==> r is None && *final(s) == *old(s),
        { if b { Some(&mut s.n) } else { None } }
        fn write_through(s: &mut Slab, b: bool) {
            match get(s, b) { Some(r) => { *r = 3; } None => {} }
        }
        fn pass_on(s: &mut Slab, b: bool) -> Option<&mut u8> { get(s, b) }
        fn unwrapped(s: &mut Slab) -> &mut u8 { get(s, true).unwrap() }
    };
    let fs = infer_and_round_trip("mut_ref_in_callee_result", &code);
    // What the callee says of its result by cases determines each part of the result, so
    // nothing is quantified.
    assert_eq!(
        strs(&get(&fs, "write_through").ensures),
        ["*final(s) == (if b { (crate::Slab { n: 3, m: old(s).m }) } else { *old(s) })"]
    );
    assert_eq!(
        strs(&get(&fs, "pass_on").ensures),
        [
            "*final(s) == (if b { (crate::Slab { n: *final(ret->Some_0), m: old(s).m }) } else { \
             *old(s) })",
            "if !b { ret is None } else { ret is Some && *ret->Some_0 == old(s).n }"
        ]
    );
    // vstd's `unwrap` says that its result is the reference in the option: two references
    // are equal when they point to the same values now and at the end.
    assert_eq!(
        strs(&get(&fs, "unwrapped").ensures),
        ["*final(s) == (crate::Slab { n: *final(ret), m: old(s).m })", "*ret == old(s).n"]
    );
}

#[test]
fn mut_ref_in_callee_result_by_nested_cases() {
    let code = verus_code! {
        use vstd::prelude::*;
        struct Slab { n: u8, m: u8 }
        fn get(s: &mut Slab, a: bool, b: bool) -> (r: Option<&mut u8>)
            ensures
                if a {
                    if b {
                        r is Some && *r->Some_0 == old(s).n
                            && *final(s) == (Slab { n: *final(r->Some_0), m: old(s).m })
                    } else { r is None && *final(s) == *old(s) }
                } else { r is None && *final(s) == *old(s) },
        { if a { if b { Some(&mut s.n) } else { None } } else { None } }
        fn pass_on(s: &mut Slab, a: bool, b: bool) -> Option<&mut u8> { get(s, a, b) }
    };
    let fs = infer_and_round_trip("mut_ref_in_callee_result_by_nested_cases", &code);
    // The callee says what the reference points to only where both `a` and `b` hold. The
    // result is `Some` only there too, so what it points to elsewhere is not asked for,
    // and nothing is quantified.
    assert_eq!(
        strs(&get(&fs, "pass_on").ensures),
        [
            "*final(s) == (if a { if b { (crate::Slab { n: *final(ret->Some_0), m: old(s).m }) } \
             else { *old(s) } } else { *old(s) })",
            "if if a { !b } else { true } { ret is None } else { ret is Some && *ret->Some_0 == \
             old(s).n }"
        ]
    );
}

#[test]
fn mut_ref_private_reference_field() {
    let code = verus_code! {
        use vstd::prelude::*;
        pub mod m {
            use vstd::prelude::*;
            pub struct Cursor<'a> { target: &'a mut u8 }
            impl<'a> Cursor<'a> {
                pub fn new(target: &'a mut u8) -> Cursor<'a> { Cursor { target } }
                pub fn set(&mut self, x: u8) { *self.target = x; }
            }
        }
    };
    let fs = infer("mut_ref_private_reference_field", &code);
    // A private field that is a reference is read through two spec functions: one for
    // what it points to, and one for what it points to when its borrow ends.
    let new = get(&fs, "new");
    assert_eq!(
        strs(&new.ensures),
        ["ret.spec_target() == *old(target)", "*final(target) == ret.spec_target_final()"]
    );
    let reference = |h: &Helper| (h.name.clone(), h.reference.clone().unwrap());
    assert_eq!(
        new.helpers.iter().map(reference).collect::<Vec<_>>(),
        [
            ("spec_target".to_string(), "current".to_string()),
            ("spec_target_final".to_string(), "final".to_string())
        ]
    );
    assert_eq!(
        strs(&get(&fs, "set").ensures),
        [
            "final(self).spec_target() == x",
            "final(self).spec_target_final() == old(self).spec_target_final()"
        ]
    );
}

#[test]
fn mut_ref_private_fields() {
    let code = verus_code! {
        use vstd::prelude::*;
        pub mod m {
            use vstd::prelude::*;
            pub struct Counter { count: u8 }
            impl Counter {
                pub fn increment(&mut self) -> u8 { self.count = self.count + 1; self.count }
            }
        }
    };
    let fs = infer("mut_ref_private_fields", &code);
    // The spec functions for private fields apply to the values at entry and at the end.
    let increment = get(&fs, "increment");
    assert_eq!(strs(&increment.requires), ["self.spec_count() + 1 <= u8::MAX"]);
    assert_eq!(
        strs(&increment.ensures),
        ["*final(self) == crate::m::Counter::spec_new((old(self).spec_count() + 1) as u8)"]
    );
    assert_eq!(increment.returns.as_deref(), Some("(old(self).spec_count() + 1) as u8"));
}

#[test]
fn unsupported_functions() {
    let code = verus_code! {
        use vstd::prelude::*;
        fn looped(n: u8) -> u8 {
            let mut i = 0;
            while i < n invariant i <= n decreases n - i { i = i + 1; }
            i
        }
        pub trait Shape {
            fn area(&self) -> u8;
        }
        struct Square { side: u8 }
        impl Shape for Square {
            fn area(&self) -> u8 { self.side * self.side }
        }
        const fn half(x: u8) -> (r: u8)
            requires x % 2 == 0,
        { x / 2 }
        exec const ODD_HALF: u8 = half(3);
        fn references_in_collection(v: Vec<&mut u8>) { }
    };
    let fs = infer("unsupported_functions", &code);
    let reason = |name: &str| {
        let f = get(&fs, name);
        assert_eq!(f.status, "unsupported", "{}", name);
        f.reason.clone().unwrap()
    };
    assert_eq!(reason("looped"), "loop");
    // `area` needs `self.side * self.side <= u8::MAX`, and Verus takes the preconditions of a
    // trait method's implementation from the trait declaration only.
    assert_eq!(reason("area"), "trait method implementation needs a precondition");
    // A constant has no `requires`, and the call that gives this one its value needs
    // `3 % 2 == 0`.
    assert_eq!(reason("ODD_HALF"), "constant needs a precondition");
    // The analysis follows a reference into a struct, enum or tuple, but not into a `Vec`.
    assert_eq!(
        reason("references_in_collection"),
        "mutable reference in a collection or type parameter"
    );
}
