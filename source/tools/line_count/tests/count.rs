mod common;
use common::*;

// run line_count on a file in line_count/test_cases
fn line_count_file(filename: &str) -> String {
    assert!(filename.ends_with(".rs"));
    let file_path = test_cases_path().join(filename);
    run_line_count(&file_path).expect(&format!("line_count failed on {:?}", file_path))
}

#[test]
fn test_line_count_full() {
    insta::assert_snapshot!(line_count_file("full.rs"), @r"
    | file    | Trusted | Spec | Proof | Exec | Proof+Exec | Comment | Layout | unaccounted | Definitions |
    |---------|---------|------|-------|------|------------|---------|--------|-------------|-------------|
    | full.rs |       1 |   35 |    14 |   38 |          0 |       7 |      0 |          33 | 1           |
    |---------|---------|------|-------|------|------------|---------|--------|-------------|-------------|
    | total   |       1 |   35 |    14 |   38 |          0 |       7 |      0 |          33 | 1           |
    ");
}

#[test]
fn test_line_count_spec_fn() {
    insta::assert_snapshot!(line_count_file("spec_fn.rs"), @r"
    | file       | Trusted | Spec | Proof | Exec | Proof+Exec | Comment | Layout | unaccounted |
    |------------|---------|------|-------|------|------------|---------|--------|-------------|
    | spec_fn.rs |       0 |    7 |     0 | 0    | 0          | 0       | 0      | 6           |
    |------------|---------|------|-------|------|------------|---------|--------|-------------|
    | total      |       0 |    7 |     0 | 0    | 0          | 0       | 0      | 6           |
    ");
}

#[test]
fn test_line_count_no_verus() {
    insta::assert_snapshot!(line_count_file("no_verus.rs"), @r"
    | file        | Trusted | Spec | Proof | Exec | Proof+Exec | Comment | Layout | unaccounted |
    |-------------|---------|------|-------|------|------------|---------|--------|-------------|
    | no_verus.rs |       0 |    0 | 0     | 0    | 0          | 0       | 0      | 3           |
    |-------------|---------|------|-------|------|------------|---------|--------|-------------|
    | total       |       0 |    0 | 0     | 0    | 0          | 0       | 0      | 3           |
    ");
}

#[test]
fn test_line_verus_outside() {
    insta::assert_snapshot!(line_count_file("verus_outside.rs"), @r"
    | file             | Trusted | Spec | Proof | Exec | Proof+Exec | Comment | Layout | unaccounted |
    |------------------|---------|------|-------|------|------------|---------|--------|-------------|
    | verus_outside.rs |       4 |    3 |     0 |    0 | 0          | 0       | 0      | 11          |
    |------------------|---------|------|-------|------|------------|---------|--------|-------------|
    | total            |       4 |    3 |     0 |    0 | 0          | 0       | 0      | 11          |
    ");
}

#[test]
fn test_line_verus_verify() {
    insta::assert_snapshot!(line_count_file("verus_verify.rs"), @r"
    | file            | Trusted | Spec | Proof | Exec | Proof+Exec | Comment | Layout | unaccounted |
    |-----------------|---------|------|-------|------|------------|---------|--------|-------------|
    | verus_verify.rs |       0 |    0 |     0 | 3    | 0          | 0       | 0      | 5           |
    |-----------------|---------|------|-------|------|------------|---------|--------|-------------|
    | total           |       0 |    0 |     0 | 3    | 0          | 0       | 0      | 5           |
    ");
}

#[test]
fn test_line_verus_verify_dual_spec() {
    insta::assert_snapshot!(line_count_file("verus_verify_dual_spec.rs"), @r"
    | file                      | Trusted | Spec | Proof | Exec | Proof+Exec | Comment | Layout | unaccounted |
    |---------------------------|---------|------|-------|------|------------|---------|--------|-------------|
    | verus_verify_dual_spec.rs |       0 |    0 |     0 | 3    | 0          | 0       | 0      | 5           |
    |---------------------------|---------|------|-------|------|------------|---------|--------|-------------|
    | total                     |       0 |    0 |     0 | 3    | 0          | 0       | 0      | 5           |
    ");
}

#[test]
fn test_multiple_item_attributes() {
    insta::assert_snapshot!(line_count_file("multiple_item_attributes.rs"), @r"
    | file                        | Trusted | Spec | Proof | Exec | Proof+Exec | Comment | Layout | unaccounted |
    |-----------------------------|---------|------|-------|------|------------|---------|--------|-------------|
    | multiple_item_attributes.rs |       3 |    1 |     0 |    0 | 0          | 0       | 0      | 6           |
    |-----------------------------|---------|------|-------|------|------------|---------|--------|-------------|
    | total                       |       3 |    1 |     0 |    0 | 0          | 0       | 0      | 6           |
    ");
}

#[test]
fn test_trusted() {
    insta::assert_snapshot!(line_count_file("trusted.rs"), @r"
    | file       | Trusted | Spec | Proof | Exec | Proof+Exec | Comment | Layout | unaccounted |
    |------------|---------|------|-------|------|------------|---------|--------|-------------|
    | trusted.rs |      11 |    0 |     2 |    0 | 0          | 0       | 0      | 13          |
    |------------|---------|------|-------|------|------------|---------|--------|-------------|
    | total      |      11 |    0 |     2 |    0 | 0          | 0       | 0      | 13          |
    ");
}

#[test]
fn test_ghost_code() {
    insta::assert_snapshot!(line_count_file("ghost_code.rs"), @r"
    | file          | Trusted | Spec | Proof | Exec | Proof+Exec | Comment | Layout | unaccounted |
    |---------------|---------|------|-------|------|------------|---------|--------|-------------|
    | ghost_code.rs |       0 |   22 |     6 |   15 |          6 |       0 | 0      | 13          |
    |---------------|---------|------|-------|------|------------|---------|--------|-------------|
    | total         |       0 |   22 |     6 |   15 |          6 |       0 | 0      | 13          |
    ");
}

#[test]
fn test_closures_and_atomically() {
    insta::assert_snapshot!(line_count_file("closures.rs"), @r"
    | file        | Trusted | Spec | Proof | Exec | Proof+Exec | Comment | Layout | unaccounted |
    |-------------|---------|------|-------|------|------------|---------|--------|-------------|
    | closures.rs |       0 |   13 |    10 |   15 |          2 |       0 | 0      | 8           |
    |-------------|---------|------|-------|------|------------|---------|--------|-------------|
    | total       |       0 |   13 |    10 |   15 |          2 |       0 | 0      | 8           |
    ");
}
