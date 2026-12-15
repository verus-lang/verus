#![feature(rustc_private)]
#[macro_use]
mod common;
use std::{collections::HashSet, iter::FromIterator};

use common::*;

test_verify_one_file_with_options! {
    #[test]
    test_json_verify_only_module ["--output-json", "--verify-only-module good"] => verus_code! {
        mod good { pub proof fn ok() {} }
        mod bad { pub proof fn contradiction() ensures false {} }
    } => Ok(res) => {
        let json = res.json_output.unwrap();
        let results = &json["verification-results"];
        assert_eq!(results["is-verifying-entire-crate"], false);
        assert!(results.get("success").is_none());
    }
}

test_verify_one_file_with_options! {
    #[test]
    test_json_verify_entire_crate ["--output-json"] => verus_code! {
        mod good { pub proof fn ok() {} }
        mod bad { pub proof fn contradiction() ensures false {} }
    } => Err(res) => {
        let json = res.json_output.unwrap();
        let results = &json["verification-results"];
        assert_eq!(results["is-verifying-entire-crate"], true);
        assert_eq!(results["success"], false);
    }
}

test_verify_one_file_with_options! {
    #[test]
    test_json_proof_note_on_requires ["--output-json"] => verus_code! {
        fn example(x: u64, y: u64) -> (z: u64)
            requires
                #![verifier::proof_note("Property 732")]
                x == y,
                #![verifier::proof_note("Label 451")]
                x != y,
        {
            x + y
        }

        fn caller() {
            let _ = example(1, 2); // precondition "Property 732" fails
            let _ = example(3, 3); // precondition "Label 451" fails
        }
    } => Err(err) => {
        let property_732 = "Property 732".to_string();
        let label_451 = "Label 451".to_string();
        assert_help_error_msg(err.clone(), &format!("note: {property_732}"));
        assert_help_error_msg(err.clone(), &format!("note: {label_451}"));

        let all_labels = HashSet::from_iter([property_732, label_451]);

        // Details about `example`
        with_json_func_details(&err, "test_crate::example", |details| {
            assert!(details.obligation_proof_notes.is_empty());
            assert!(details.failed_proof_notes.is_empty());
        });

        // Details about `caller`
        with_json_func_details(&err, "test_crate::caller", |details| {
            assert_eq!(details.obligation_proof_notes, all_labels);
            assert_eq!(details.failed_proof_notes, all_labels);
        });
    }
}

test_verify_one_file_with_options! {
    #[test]
    test_json_proof_note_on_ensures ["--output-json"] => verus_code! {
        fn example(x: u64, y: u64) -> (z: u64)
            ensures
                // both postconditions fail
                #![verifier::proof_note("Property 732")]
                z == x + y,
                #![verifier::proof_note("Label 451")]
                z == x - y,
        {
            x
        }

        fn caller() {
            let _ = example(1, 2);
        }
    } => Err(err) => {
        let property_732 = "Property 732".to_string();
        let label_451 = "Label 451".to_string();
        assert_help_error_msg(err.clone(), &format!("note: {property_732}"));
        assert_help_error_msg(err.clone(), &format!("note: {label_451}"));

        let all_labels = HashSet::from_iter([property_732, label_451]);

        // Details about `example`
        with_json_func_details(&err, "test_crate::example", |details| {
            assert_eq!(details.obligation_proof_notes, all_labels);
            assert_eq!(details.failed_proof_notes, all_labels);
        });

        // Details about `caller`
        with_json_func_details(&err, "test_crate::caller", |details| {
            assert!(details.obligation_proof_notes.is_empty());
            assert!(details.failed_proof_notes.is_empty());
        });
    }
}

test_verify_one_file_with_options! {
    #[test]
    test_json_custom_err_on_ensures ["--output-json"] => verus_code! {
        fn example(x: u64, y: u64) -> (z: u64)
            ensures
                #![verifier::custom_err("Custom ensures error")]
                z == x + y,
        {
            x
        }

        fn caller() {
            let _ = example(1, 2);
        }
    } => Err(err) => {
        assert_vir_error_msg(err.clone(), "Custom ensures error");

        with_json_func_details(&err, "test_crate::example", |details| {
            assert!(details.obligation_proof_notes.is_empty());
            assert!(details.failed_proof_notes.is_empty());
        });

        with_json_func_details(&err, "test_crate::caller", |details| {
            assert!(details.obligation_proof_notes.is_empty());
            assert!(details.failed_proof_notes.is_empty());
        });
    }
}

test_verify_one_file_with_options! {
    #[test]
    test_json_proof_note_on_assert ["--output-json"] => verus_code! {
        fn caller() {
            #[verifier::proof_note("Statement known to be false")]
            assert(1 > 2); // assertion fails
        }
    } => Err(err) => {
        let label = "Statement known to be false".to_string();
        assert_help_error_msg(err.clone(), &format!("note: {label}"));

        let all_labels = HashSet::from_iter([label]);

        // Details about `caller`
        with_json_func_details(&err, "test_crate::caller", |details| {
            assert_eq!(details.obligation_proof_notes, all_labels);
            assert_eq!(details.failed_proof_notes, all_labels);
        });
    }
}

test_verify_one_file_with_options! {
    #[test]
    test_json_custom_err_on_assert ["--output-json"] => verus_code! {
        fn caller() {
            #[verifier::custom_err("Custom assert error")]
            assert(1 > 2);
        }
    } => Err(err) => {
        assert_vir_error_msg(err.clone(), "Custom assert error");
        with_json_func_details(&err, "test_crate::caller", |details| {
            assert!(details.obligation_proof_notes.is_empty());
            assert!(details.failed_proof_notes.is_empty());
        });
    }
}

test_verify_one_file_with_options! {
    #[test]
    test_json_proof_note_on_assume_with_no_cheating ["--output-json", "--no-cheating"] =>
    verus_code! {
        fn caller() {
            #[verifier::proof_note("Statement known to be false")]
            assume(1 > 2); // assumption fails
        }
    } => Err(err) => {
        let label = "Statement known to be false".to_string();
        assert_help_error_msg(err.clone(), &format!("note: {label}"));

        let all_labels = HashSet::from_iter([label]);

        // Details about `caller`
        with_json_func_details(&err, "test_crate::caller", |details| {
            assert!(details.obligation_proof_notes.is_empty());
            assert_eq!(details.failed_proof_notes, all_labels);
        });
    }
}

test_verify_one_file_with_options! {
    #[test]
    test_json_custom_err_on_assume_with_no_cheating
        ["--output-json", "--no-cheating"] => verus_code! {
        fn caller() {
            #[verifier::custom_err("Custom assume error")]
            assume(1 > 2);
        }
    } => Err(err) => {
        assert_vir_error_msg(err.clone(), "Custom assume error");
        with_json_func_details(&err, "test_crate::caller", |details| {
            assert!(details.obligation_proof_notes.is_empty());
            assert!(details.failed_proof_notes.is_empty());
        });
    }
}

test_verify_one_file_with_options! {
    #[test]
    test_json_custom_err_on_requires ["--output-json"] => verus_code! {
        fn example(x: u64, y: u64) -> (z: u64)
            requires
                #![verifier::custom_err("Custom requires error")]
                x == y,
        {
            x
        }

        fn caller() {
            let _ = example(1, 2);
        }
    } => Err(err) => {
        assert_vir_error_msg(err.clone(), "Custom requires error");
        with_json_func_details(&err, "test_crate::caller", |details| {
            assert!(details.obligation_proof_notes.is_empty());
            assert!(details.failed_proof_notes.is_empty());
        });
    }
}

test_verify_one_file_with_options! {
    #[test]
    test_json_proof_note_on_assume_and_req_with_no_cheating ["--output-json", "--no-cheating"] =>
    verus_code! {
        fn func_with_precond(x: u64) -> u64
            requires
                #![verifier::proof_note("Precondition known to fail")]
                x < 10,
        {
            2 * x
        }

        fn caller() {
            let _ = func_with_precond(42);
            #[verifier::proof_note("Assumption forbidden by no-cheating")]
            assume(1 > 2);
        }
    } => Err(err) => {
        let assume_label = "Assumption forbidden by no-cheating".to_string();
        let requires_label = "Precondition known to fail".to_string();
        assert_help_error_msg(err.clone(), &format!("note: {assume_label}"));
        assert_help_error_msg(err.clone(), &format!("note: {requires_label}"));

        let expected_obligations = HashSet::from_iter([requires_label.clone()]);
        let expected_failed_notes = HashSet::from_iter([assume_label, requires_label]);

        // Details about `caller`
        with_json_func_details(&err, "test_crate::caller", |details| {
            assert_eq!(details.obligation_proof_notes, expected_obligations);
            assert_eq!(details.failed_proof_notes, expected_failed_notes);
        });
    }
}

fn with_json_func_details(err: &TestErr, func: &str, body: impl FnOnce(&FuncDetails)) {
    let json = err.json_output.as_ref().expect("expected JSON summary output");

    dbg!(json);

    let func_details = json
        .get("func-details")
        .and_then(|v| v.as_object())
        .expect("`func-details` missing or not an object");

    let details_json = func_details
        .get(func)
        .unwrap_or_else(|| panic!("func-details has no entry for `{}`", func));

    let details =
        serde_json::from_value(details_json.clone()).expect("failed to deserialize FuncDetails");

    body(&details);
}

#[derive(serde::Deserialize)]
pub struct FuncDetails {
    pub obligation_proof_notes: HashSet<String>,
    pub failed_proof_notes: HashSet<String>,
}

test_verify_one_file_with_options! {
    // Two impls of one trait for one type have the same `function` name; `def-path` tells
    // their entries (and verdicts) apart
    #[test] test_json_function_breakdown_def_path ["--output-json", "--time"] => verus_code! {
        use vstd::std_specs::convert::FromSpecImpl;
        pub enum E { A, B }
        impl FromSpecImpl<u8> for E {
            open spec fn obeys_from_spec() -> bool { true }
            open spec fn from_spec(x: u8) -> E { E::A }
        }
        impl From<u8> for E {
            fn from(x: u8) -> (r: E) { E::A }
        }
        impl FromSpecImpl<bool> for E {
            open spec fn obeys_from_spec() -> bool { true }
            open spec fn from_spec(x: bool) -> E { E::A }
        }
        impl From<bool> for E {
            fn from(x: bool) -> (r: E) { E::B } // FAILS
        }
    } => Err(res) => {
        let json = res.json_output.unwrap();
        let modules = json["times-ms"]["smt"]["smt-run-module-times"].as_array().unwrap();
        let entries: Vec<(String, String, bool)> = modules
            .iter()
            .flat_map(|m| m["function-breakdown"].as_array().unwrap().iter())
            .filter(|e| e["function"] == "test_crate::E::from")
            .map(|e| {
                (
                    e["function"].as_str().unwrap().to_string(),
                    e["def-path"].as_str().unwrap().to_string(),
                    e["success"].as_bool().unwrap(),
                )
            })
            .collect();
        let entries: HashSet<_> = HashSet::from_iter(entries);
        assert_eq!(
            entries,
            HashSet::from_iter([
                (
                    "test_crate::E::from".to_string(),
                    "<E as std::convert::From<u8>>::from".to_string(),
                    true
                ),
                (
                    "test_crate::E::from".to_string(),
                    "<E as std::convert::From<bool>>::from".to_string(),
                    false
                ),
            ])
        );
    }
}

test_verify_one_file_with_options! {
    // An inherent method and a trait impl's method of the same name on one type have the same
    // `function` name; each has its own `id`, in the function breakdown and as the key of
    // `func-details-by-id`
    #[test] test_json_unique_function_id ["--output-json", "--time"] => verus_code! {
        pub struct C { pub v: u8 }
        impl C {
            pub fn get(&self) -> (r: u8) ensures r == self.v { self.v }
        }
        pub trait T { fn get(&self) -> u8; }
        impl T for C {
            fn get(&self) -> u8 { 1 }
        }
    } => Ok(res) => {
        let json = res.json_output.unwrap();
        let modules = json["times-ms"]["smt"]["smt-run-module-times"].as_array().unwrap();
        let ids: HashSet<String> = modules
            .iter()
            .flat_map(|m| m["function-breakdown"].as_array().unwrap().iter())
            .filter(|e| e["function"] == "test_crate::C::get")
            .map(|e| e["id"].as_str().unwrap().to_string())
            .collect();
        assert_eq!(ids.len(), 2, "{ids:?}");
        let by_id = json["func-details-by-id"].as_object().unwrap();
        for id in ids.iter() {
            let d = by_id.get(id).unwrap_or_else(|| panic!("no func-details-by-id entry for {id}"));
            assert_eq!(d["function"], "test_crate::C::get");
        }
    }
}

test_verify_one_file_with_options! {
    // Functions of the same name nested in different blocks, and a function nested in a
    // function next to one in a module of the same name, each have their own `id`
    #[test] test_json_unique_function_id_nested ["--output-json", "--time"] => verus_code! {
        pub fn f() {
            {
                fn g() -> (r: u8) ensures r == 1 { 1 }
            }
            {
                fn g() -> (r: u8) ensures r == 2 { 2 }
            }
        }
        pub fn foo() {
            fn bar() -> (r: u8) ensures r == 3 { 3 }
        }
        pub mod foo {
            pub fn bar() -> (r: u8) ensures r == 4 { 4 }
        }
    } => Ok(res) => {
        let json = res.json_output.unwrap();
        let modules = json["times-ms"]["smt"]["smt-run-module-times"].as_array().unwrap();
        let entries: Vec<(String, String)> = modules
            .iter()
            .flat_map(|m| m["function-breakdown"].as_array().unwrap().iter())
            .map(|e| (e["function"].as_str().unwrap().to_string(), e["id"].as_str().unwrap().to_string()))
            .collect();
        let ids: HashSet<&String> = entries.iter().map(|(_, id)| id).collect();
        assert_eq!(ids.len(), entries.len(), "{entries:?}");
        assert_eq!(json["func-details-by-id"].as_object().unwrap().len(), 6, "{entries:?}");
    }
}
