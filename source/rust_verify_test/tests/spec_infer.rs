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
struct F {
    name: String,
    line: Option<u32>,
    status: String,
    reason: Option<String>,
    requires: Vec<String>,
    ensures: Vec<String>,
    returns: Option<String>,
    ret_name: Option<String>,
    callees: Vec<Callee>,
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
/// only signatures of the form `fn name(...) -> T {` with no `{` before the body.
fn paste(code: &str, functions: &[F]) -> String {
    let mut out = code.to_string();
    for f in functions.iter().filter(|f| f.status == "inferred") {
        let short = f.name.rsplit("::").next().unwrap();
        let start = out.find(&format!("fn {}(", short)).expect("function in source");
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
fn unsupported_functions() {
    let code = verus_code! {
        use vstd::prelude::*;
        fn looped(n: u8) -> u8 {
            let mut i = 0;
            while i < n invariant i <= n decreases n - i { i = i + 1; }
            i
        }
        fn generic<T>(x: T) -> T { x }
    };
    let fs = infer("unsupported_functions", &code);
    let l = get(&fs, "looped");
    assert_eq!(l.status, "unsupported");
    assert_eq!(l.reason.as_deref(), Some("loop"));
    let g = get(&fs, "generic");
    assert_eq!(g.status, "unsupported");
    assert_eq!(g.reason.as_deref(), Some("generic function"));
}
