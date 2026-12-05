use cargo_verus::{
    BIN_NAME, ExecutionPlan, plan_execution,
    test_utils::{
        CARGO_DEFAULT_LIB_METADATA, CARGO_UNSTABLE_CHECKSUM_FRESHNESS, MockDep, MockPackage,
        MockWorkspace, RUSTC_BOOTSTRAP, RUSTC_WRAPPER, VERUS_DRIVER_ARGS, VERUS_DRIVER_ARGS_FOR,
        VERUS_DRIVER_VERIFY, VERUS_DRIVER_VIA_CARGO,
    },
};

#[test]
fn crate_optin_workdir() {
    let package_name = "foo";
    let verify_crate_prefix = format!("{VERUS_DRIVER_VERIFY}{package_name}-0.1.0-");
    let project_dir = MockPackage::new(package_name).lib().verify(true).materialize();

    let args = [BIN_NAME, "verify", "--override-verus-version", "VerusVersion"];

    let plan = plan_execution(project_dir.path(), args).expect("plan");
    let ExecutionPlan::RunCargo(cargo_plan) = plan else {
        panic!("expected `ExecutionPlan::RunCargo`");
    };

    assert_eq!(cargo_plan.args, ["check"]);

    cargo_plan.assert_env_has(RUSTC_WRAPPER);
    cargo_plan.assert_env_sets(CARGO_DEFAULT_LIB_METADATA, "verus-VerusVersion");
    cargo_plan.assert_env_sets(CARGO_UNSTABLE_CHECKSUM_FRESHNESS, "true");
    cargo_plan.assert_env_sets(RUSTC_BOOTSTRAP, "1");
    cargo_plan.assert_env_sets(VERUS_DRIVER_VIA_CARGO, "1");
    cargo_plan.assert_env_sets_key_prefix(&verify_crate_prefix, "1");
}

#[test]
fn single_v_verbosity_not_forwarded() {
    let package_name = "foo";
    let project_dir = MockPackage::new(package_name).lib().verify(true).materialize();

    let args = [BIN_NAME, "verify", "--override-verus-version", "VerusVersion", "-v"];
    let plan = plan_execution(project_dir.path(), args).expect("plan");
    let ExecutionPlan::RunCargo(cargo_plan) = plan else {
        panic!("expected `ExecutionPlan::RunCargo`");
    };

    assert_eq!(cargo_plan.args, ["check"]);

    let common_driver_args = cargo_plan.parse_driver_args(VERUS_DRIVER_ARGS);
    assert_eq!(
        common_driver_args.iter().filter(|arg| **arg == "-v").count(),
        0,
        "expected no forwarded -v in common Verus driver args: {common_driver_args:?}",
    );
}

#[test]
fn double_v_verbosity_forwarded_to_cargo_and_verus() {
    let package_name = "foo";
    let project_dir = MockPackage::new(package_name).lib().verify(true).materialize();

    let args = [BIN_NAME, "verify", "--override-verus-version", "VerusVersion", "-vv"];
    let plan = plan_execution(project_dir.path(), args).expect("plan");
    let ExecutionPlan::RunCargo(cargo_plan) = plan else {
        panic!("expected `ExecutionPlan::RunCargo`");
    };

    assert_eq!(cargo_plan.args, ["check", "-v"]);

    let common_driver_args = cargo_plan.parse_driver_args(VERUS_DRIVER_ARGS);
    assert_eq!(
        common_driver_args.iter().filter(|arg| **arg == "-v").count(),
        1,
        "expected at most one forwarded -v in common Verus driver args: {common_driver_args:?}",
    );
}

#[test]
fn triple_v_verbosity_forwarded_to_cargo_and_verus() {
    let package_name = "foo";
    let project_dir = MockPackage::new(package_name).lib().verify(true).materialize();

    let args = [BIN_NAME, "verify", "--override-verus-version", "VerusVersion", "-vvv"];
    let plan = plan_execution(project_dir.path(), args).expect("plan");
    let ExecutionPlan::RunCargo(cargo_plan) = plan else {
        panic!("expected `ExecutionPlan::RunCargo`");
    };

    assert_eq!(cargo_plan.args, ["check", "-v", "-v"]);

    let common_driver_args = cargo_plan.parse_driver_args(VERUS_DRIVER_ARGS);
    assert_eq!(
        common_driver_args.iter().filter(|arg| **arg == "-v").count(),
        1,
        "expected exactly one forwarded -v in common Verus driver args: {common_driver_args:?}",
    );
}

#[test]
fn crate_optin_manifest() {
    let package_name = "foo";
    let verify_crate_prefix = format!("{VERUS_DRIVER_VERIFY}{package_name}-0.1.0-");
    let package_dir = MockPackage::new(package_name).lib().verify(true).materialize();

    let manifest_path = package_dir.path().join("Cargo.toml");
    let manifest_path = manifest_path.to_str().expect("manifest path to string");

    let temp_dir = tempfile::tempdir().expect("create temp dir");
    let args = [
        BIN_NAME,
        "verify",
        "--override-verus-version",
        "VerusVersion",
        "--manifest-path",
        manifest_path,
    ];
    let plan = plan_execution(temp_dir.path(), args).expect("plan");
    let ExecutionPlan::RunCargo(cargo_plan) = plan else {
        panic!("expected `ExecutionPlan::RunCargo`");
    };

    assert_eq!(cargo_plan.args, ["check", "--manifest-path", manifest_path]);

    cargo_plan.assert_env_has(RUSTC_WRAPPER);
    cargo_plan.assert_env_sets(CARGO_DEFAULT_LIB_METADATA, "verus-VerusVersion");
    cargo_plan.assert_env_sets(VERUS_DRIVER_VIA_CARGO, "1");
    cargo_plan.assert_env_sets_key_prefix(&verify_crate_prefix, "1");
}

#[test]
fn crate_optout_workdir() {
    let package_name = "foo";
    let package_dir = MockPackage::new(package_name).lib().verify(false).materialize();

    let args = [BIN_NAME, "verify", "--override-verus-version", "VerusVersion"];

    let plan = plan_execution(package_dir.path(), args).expect("plan");
    let ExecutionPlan::RunCargo(cargo_plan) = plan else {
        panic!("expected `ExecutionPlan::RunCargo`");
    };

    assert_eq!(cargo_plan.args, ["check"]);

    cargo_plan.assert_env_has(RUSTC_WRAPPER);
    cargo_plan.assert_env_sets(CARGO_DEFAULT_LIB_METADATA, "verus-VerusVersion");
    cargo_plan.assert_env_sets(VERUS_DRIVER_VIA_CARGO, "1");
    cargo_plan.assert_env_has_no_key_prefix(VERUS_DRIVER_VERIFY);
}

#[test]
fn crate_optout_manifest() {
    let package_name = "foo";
    let package_dir = MockPackage::new(package_name).lib().verify(false).materialize();
    let manifest_path = package_dir.path().join("Cargo.toml");
    let manifest_path = manifest_path.to_str().expect("manifest path to string");

    let temp_dir = tempfile::tempdir().expect("create temp dir");
    let args = [
        BIN_NAME,
        "verify",
        "--override-verus-version",
        "VerusVersion",
        "--manifest-path",
        manifest_path,
    ];
    let plan = plan_execution(temp_dir.path(), args).expect("plan");
    let ExecutionPlan::RunCargo(cargo_plan) = plan else {
        panic!("expected `ExecutionPlan::RunCargo`");
    };

    assert_eq!(cargo_plan.args, ["check", "--manifest-path", manifest_path]);

    cargo_plan.assert_env_has(RUSTC_WRAPPER);
    cargo_plan.assert_env_sets(CARGO_DEFAULT_LIB_METADATA, "verus-VerusVersion");
    cargo_plan.assert_env_sets(VERUS_DRIVER_VIA_CARGO, "1");
    cargo_plan.assert_env_has_no_key_prefix(VERUS_DRIVER_VERIFY);
}

#[test]
fn crate_unset_workdir() {
    let package_name = "foo";
    let package_dir = MockPackage::new(package_name).lib().materialize();

    let args = [BIN_NAME, "verify", "--override-verus-version", "VerusVersion"];

    let plan = plan_execution(package_dir.path(), args).expect("plan");
    let ExecutionPlan::RunCargo(cargo_plan) = plan else {
        panic!("expected `ExecutionPlan::RunCargo`");
    };

    assert_eq!(cargo_plan.args, ["check"]);

    cargo_plan.assert_env_has(RUSTC_WRAPPER);
    cargo_plan.assert_env_sets(CARGO_DEFAULT_LIB_METADATA, "verus-VerusVersion");
    cargo_plan.assert_env_sets(VERUS_DRIVER_VIA_CARGO, "1");
    cargo_plan.assert_env_has_no_key_prefix(VERUS_DRIVER_VERIFY);
}

#[test]
fn crate_unset_manifest() {
    let package_name = "foo";
    let package_dir = MockPackage::new(package_name).lib().materialize();

    let manifest_path = package_dir.path().join("Cargo.toml");
    let manifest_path = manifest_path.to_str().expect("manifest path to string");

    let temp_dir = tempfile::tempdir().expect("create temp dir");
    let args = [
        BIN_NAME,
        "verify",
        "--override-verus-version",
        "VerusVersion",
        "--manifest-path",
        manifest_path,
    ];
    let plan = plan_execution(temp_dir.path(), args).expect("plan");
    let ExecutionPlan::RunCargo(cargo_plan) = plan else {
        panic!("expected `ExecutionPlan::RunCargo`");
    };

    assert_eq!(cargo_plan.args, ["check", "--manifest-path", manifest_path]);

    cargo_plan.assert_env_has(RUSTC_WRAPPER);
    cargo_plan.assert_env_sets(CARGO_DEFAULT_LIB_METADATA, "verus-VerusVersion");
    cargo_plan.assert_env_sets(VERUS_DRIVER_VIA_CARGO, "1");
    cargo_plan.assert_env_has_no_key_prefix(VERUS_DRIVER_VERIFY);
}

#[test]
fn workspace_workdir() {
    let optin = "optin";
    let optout = "optout";
    let unset = "unset";
    let hasdeps = "hasdeps";

    let workspace_dir = MockWorkspace::new()
        .members([
            MockPackage::new(optin).lib().verify(true),
            MockPackage::new(optout).lib().verify(false),
            MockPackage::new(unset).lib(),
            MockPackage::new(hasdeps).lib().deps([MockDep::workspace(optin)]).verify(true),
        ])
        .materialize();

    let verify_optin_prefix = format!("{VERUS_DRIVER_VERIFY}{optin}-0.1.0-");
    let verify_optout_prefix = format!("{VERUS_DRIVER_VERIFY}{optout}-0.1.0-");
    let verify_unset_prefix = format!("{VERUS_DRIVER_VERIFY}{unset}-0.1.0-");
    let verify_hasdeps_prefix = format!("{VERUS_DRIVER_VERIFY}{hasdeps}-0.1.0-");

    let args = [BIN_NAME, "verify", "--override-verus-version", "VerusVersion"];

    let plan = plan_execution(workspace_dir.path(), args).expect("plan");
    let ExecutionPlan::RunCargo(cargo_plan) = plan else {
        panic!("expected `ExecutionPlan::RunCargo`");
    };

    assert_eq!(cargo_plan.args, ["check"]);

    cargo_plan.assert_env_has(RUSTC_WRAPPER);
    cargo_plan.assert_env_sets(CARGO_DEFAULT_LIB_METADATA, "verus-VerusVersion");
    cargo_plan.assert_env_sets(VERUS_DRIVER_VIA_CARGO, "1");
    cargo_plan.assert_env_sets_key_prefix(&verify_optin_prefix, "1");
    cargo_plan.assert_env_sets_key_prefix(&verify_hasdeps_prefix, "1");
    cargo_plan.assert_env_has_no_key_prefix(&verify_optout_prefix);
    cargo_plan.assert_env_has_no_key_prefix(&verify_unset_prefix);
}

#[test]
fn workspace_manifest() {
    let optin = "optin";
    let optout = "optout";
    let unset = "unset";
    let hasdeps = "hasdeps";

    let workspace_dir = MockWorkspace::new()
        .members([
            MockPackage::new(optin).lib().verify(true),
            MockPackage::new(optout).lib().verify(false),
            MockPackage::new(unset).lib(),
            MockPackage::new(hasdeps).lib().deps([MockDep::workspace(optin)]).verify(true),
        ])
        .materialize();

    let verify_optin_prefix = format!("{VERUS_DRIVER_VERIFY}{optin}-0.1.0-");
    let verify_optout_prefix = format!("{VERUS_DRIVER_VERIFY}{optout}-0.1.0-");
    let verify_unset_prefix = format!("{VERUS_DRIVER_VERIFY}{unset}-0.1.0-");
    let verify_hasdeps_prefix = format!("{VERUS_DRIVER_VERIFY}{hasdeps}-0.1.0-");

    let manifest_path = workspace_dir.path().join("Cargo.toml");
    let manifest_path = manifest_path.to_str().expect("manifest path to string");

    let temp_dir = tempfile::tempdir().expect("create temp dir");
    let args = [
        BIN_NAME,
        "verify",
        "--override-verus-version",
        "VerusVersion",
        "--manifest-path",
        manifest_path,
    ];
    let plan = plan_execution(temp_dir.path(), args).expect("plan");
    let ExecutionPlan::RunCargo(cargo_plan) = plan else {
        panic!("expected `ExecutionPlan::RunCargo`");
    };

    assert_eq!(cargo_plan.args, ["check", "--manifest-path", manifest_path]);

    cargo_plan.assert_env_has(RUSTC_WRAPPER);
    cargo_plan.assert_env_sets(CARGO_DEFAULT_LIB_METADATA, "verus-VerusVersion");
    cargo_plan.assert_env_sets(VERUS_DRIVER_VIA_CARGO, "1");
    cargo_plan.assert_env_sets_key_prefix(&verify_optin_prefix, "1");
    cargo_plan.assert_env_sets_key_prefix(&verify_hasdeps_prefix, "1");
    cargo_plan.assert_env_has_no_key_prefix(&verify_optout_prefix);
    cargo_plan.assert_env_has_no_key_prefix(&verify_unset_prefix);
}

#[test]
fn workspace_manifest_package_optin() {
    let optin = "optin";
    let optout = "optout";
    let unset = "unset";
    let hasdeps = "hasdeps";

    let workspace_dir = MockWorkspace::new()
        .members([
            MockPackage::new(optin).lib().verify(true),
            MockPackage::new(optout).lib().verify(false),
            MockPackage::new(unset).lib(),
            MockPackage::new(hasdeps).lib().deps([MockDep::workspace(optin)]).verify(true),
        ])
        .materialize();

    let verify_optin_prefix = format!("{VERUS_DRIVER_VERIFY}{optin}-0.1.0-");
    let verify_optout_prefix = format!("{VERUS_DRIVER_VERIFY}{optout}-0.1.0-");
    let verify_unset_prefix = format!("{VERUS_DRIVER_VERIFY}{unset}-0.1.0-");
    let verify_hasdeps_prefix = format!("{VERUS_DRIVER_VERIFY}{hasdeps}-0.1.0-");

    let manifest_path = workspace_dir.path().join("Cargo.toml");
    let manifest_path = manifest_path.to_str().expect("manifest path to string");

    let temp_dir = tempfile::tempdir().expect("create temp dir");
    let args = [
        BIN_NAME,
        "verify",
        "--override-verus-version",
        "VerusVersion",
        "--manifest-path",
        manifest_path,
        "--package",
        optin,
    ];
    let plan = plan_execution(temp_dir.path(), args).expect("plan");
    let ExecutionPlan::RunCargo(cargo_plan) = plan else {
        panic!("expected `ExecutionPlan::RunCargo`");
    };

    assert_eq!(cargo_plan.args, ["check", "--manifest-path", manifest_path, "--package", optin]);

    cargo_plan.assert_env_has(RUSTC_WRAPPER);
    cargo_plan.assert_env_sets(CARGO_DEFAULT_LIB_METADATA, "verus-VerusVersion");
    cargo_plan.assert_env_sets(VERUS_DRIVER_VIA_CARGO, "1");
    cargo_plan.assert_env_sets_key_prefix(&verify_optin_prefix, "1");
    cargo_plan.assert_env_has_no_key_prefix(&verify_optout_prefix);
    cargo_plan.assert_env_has_no_key_prefix(&verify_unset_prefix);
    cargo_plan.assert_env_has_no_key_prefix(&verify_hasdeps_prefix);
}

#[test]
fn workspace_manifest_package_hasdeps() {
    let optin = "optin";
    let optout = "optout";
    let unset = "unset";
    let hasdeps = "hasdeps";

    let workspace_dir = MockWorkspace::new()
        .members([
            MockPackage::new(optin).lib().verify(true),
            MockPackage::new(optout).lib().verify(false),
            MockPackage::new(unset).lib(),
            MockPackage::new(hasdeps).lib().deps([MockDep::workspace(optin)]).verify(true),
        ])
        .materialize();

    let verify_optin_prefix = format!("{VERUS_DRIVER_VERIFY}{optin}-0.1.0-");
    let verify_optout_prefix = format!("{VERUS_DRIVER_VERIFY}{optout}-0.1.0-");
    let verify_unset_prefix = format!("{VERUS_DRIVER_VERIFY}{unset}-0.1.0-");
    let verify_hasdeps_prefix = format!("{VERUS_DRIVER_VERIFY}{hasdeps}-0.1.0-");

    let manifest_path = workspace_dir.path().join("Cargo.toml");
    let manifest_path = manifest_path.to_str().expect("manifest path to string");

    let temp_dir = tempfile::tempdir().expect("create temp dir");
    let args = [
        BIN_NAME,
        "verify",
        "--override-verus-version",
        "VerusVersion",
        "--manifest-path",
        manifest_path,
        "--package",
        hasdeps,
    ];
    let plan = plan_execution(temp_dir.path(), args).expect("plan");
    let ExecutionPlan::RunCargo(cargo_plan) = plan else {
        panic!("expected `ExecutionPlan::RunCargo`");
    };

    assert_eq!(cargo_plan.args, ["check", "--manifest-path", manifest_path, "--package", hasdeps],);

    cargo_plan.assert_env_has(RUSTC_WRAPPER);
    cargo_plan.assert_env_sets(CARGO_DEFAULT_LIB_METADATA, "verus-VerusVersion");
    cargo_plan.assert_env_sets(VERUS_DRIVER_VIA_CARGO, "1");
    cargo_plan.assert_env_sets_key_prefix(&verify_optin_prefix, "1");
    cargo_plan.assert_env_sets_key_prefix(&verify_hasdeps_prefix, "1");
    cargo_plan.assert_env_has_no_key_prefix(&verify_optout_prefix);
    cargo_plan.assert_env_has_no_key_prefix(&verify_unset_prefix);
}

#[test]
fn workspace_emits_import_for_transitive_verified_dep() {
    // consumer -> mid (alias `renamed`) -> deeper. All three are verify=true.
    // The verus driver args for consumer must include `import-dep-if-present`
    // entries for both the direct dep (using the consumer-side alias) and the
    // deeper dep (using its lib target name).
    let consumer = "consumer";
    let mid = "mid";
    let deeper = "deeper";

    let workspace_dir = MockWorkspace::new()
        .members([
            MockPackage::new(deeper).lib().verify(true),
            MockPackage::new(mid).lib().verify(true).deps([MockDep::workspace(deeper)]),
            MockPackage::new(consumer)
                .lib()
                .verify(true)
                .deps([MockDep::path(mid, "../mid").alias("renamed")]),
        ])
        .materialize();

    let manifest_path = workspace_dir.path().join("Cargo.toml");
    let manifest_path = manifest_path.to_str().expect("manifest path to string");
    let consumer_args_prefix = format!("{VERUS_DRIVER_ARGS_FOR}{consumer}-0.1.0-");

    let temp_dir = tempfile::tempdir().expect("create temp dir");
    let args = [
        BIN_NAME,
        "verify",
        "--override-verus-version",
        "VerusVersion",
        "--manifest-path",
        manifest_path,
        "--package",
        consumer,
    ];
    let plan = plan_execution(temp_dir.path(), args).expect("plan");
    let ExecutionPlan::RunCargo(cargo_plan) = plan else {
        panic!("expected `ExecutionPlan::RunCargo`");
    };

    let driver_args = cargo_plan.parse_driver_args_for_key_prefix(&consumer_args_prefix);
    assert!(
        driver_args.contains(&"import-dep-if-present=renamed"),
        "expected direct-dep alias in driver args, got: {driver_args:?}",
    );
    assert!(
        driver_args.contains(&"import-dep-if-present=deeper"),
        "expected transitive dep by lib name in driver args, got: {driver_args:?}",
    );
}

#[test]
fn workspace_renamed_dependency_import_uses_workspace_alias() {
    let consumer = "consumer";
    let dependency = "dependency";
    let renamed_dep = "renamed_dep";

    let workspace_dir = MockWorkspace::new()
        .members([
            MockPackage::new(consumer).lib().verify(true).deps([MockDep::workspace(renamed_dep)]),
            MockPackage::new(dependency).lib().verify(true).aliases([renamed_dep]),
        ])
        .materialize();

    let manifest_path = workspace_dir.path().join("Cargo.toml");
    let manifest_path = manifest_path.to_str().expect("manifest path to string");
    let consumer_args_prefix = format!("{VERUS_DRIVER_ARGS_FOR}{consumer}-0.1.0-");

    let temp_dir = tempfile::tempdir().expect("create temp dir");
    let args = [
        BIN_NAME,
        "verify",
        "--override-verus-version",
        "VerusVersion",
        "--manifest-path",
        manifest_path,
        "--package",
        consumer,
    ];
    let plan = plan_execution(temp_dir.path(), args).expect("plan");
    let ExecutionPlan::RunCargo(cargo_plan) = plan else {
        panic!("expected `ExecutionPlan::RunCargo`");
    };

    let driver_args = cargo_plan.parse_driver_args_for_key_prefix(&consumer_args_prefix);
    let renamed_import = format!("import-dep-if-present={renamed_dep}");
    let package_import = format!("import-dep-if-present={dependency}");
    assert!(
        driver_args.iter().any(|arg| *arg == renamed_import),
        "expected renamed workspace dep alias in driver args, got: {driver_args:?}",
    );
    assert!(
        !driver_args.iter().any(|arg| *arg == package_import),
        "expected alias (not package name) for direct renamed workspace dep, got: {driver_args:?}",
    );
}

#[test]
fn crate_with_trusted_dep() {
    let root = "root";
    let trusted_child = "trusted_child";
    let untrusted_grandchild = "untrusted_grandchild";
    let workspace_dir = MockWorkspace::new()
        .trusted_crates([trusted_child])
        .members([
            MockPackage::new(root).lib().verify(true).deps([MockDep::workspace(trusted_child)]),
            MockPackage::new(trusted_child)
                .lib()
                .verify(true)
                .deps([MockDep::workspace(untrusted_grandchild)]),
            MockPackage::new(untrusted_grandchild).lib().verify(true),
        ])
        .materialize();

    let plan = plan_execution(
        workspace_dir.path(),
        [BIN_NAME, "verify", "--override-verus-version", "VerusVersion", "--package", root],
    )
    .expect("plan");
    let ExecutionPlan::RunCargo(cargo_plan) = plan else {
        panic!("expected `ExecutionPlan::RunCargo`");
    };

    let trusted_child_args = cargo_plan.parse_driver_args_for_key_prefix(&format!(
        "{VERUS_DRIVER_ARGS_FOR}{trusted_child}-0.1.0-"
    ));
    assert!(trusted_child_args.contains(&"--no-verify"));

    let untrusted_grandchild_args = cargo_plan.parse_driver_args_for_key_prefix(&format!(
        "{VERUS_DRIVER_ARGS_FOR}{untrusted_grandchild}-0.1.0-"
    ));
    assert!(!untrusted_grandchild_args.contains(&"--no-verify"));
}

#[test]
fn crate_with_trusted_dep_verify_trusted() {
    let root = "root";
    let trusted_child = "trusted_child";
    let workspace_dir = MockWorkspace::new()
        .trusted_crates([trusted_child])
        .members([
            MockPackage::new(root).lib().verify(true).deps([MockDep::workspace(trusted_child)]),
            MockPackage::new(trusted_child).lib().verify(true),
        ])
        .materialize();

    let plan = plan_execution(
        workspace_dir.path(),
        [
            BIN_NAME,
            "verify",
            "--override-verus-version",
            "VerusVersion",
            "--verify-trusted",
            "--package",
            root,
        ],
    )
    .expect("plan");
    let ExecutionPlan::RunCargo(cargo_plan) = plan else {
        panic!("expected `ExecutionPlan::RunCargo`");
    };

    let trusted_child_args = cargo_plan.parse_driver_args_for_key_prefix(&format!(
        "{VERUS_DRIVER_ARGS_FOR}{trusted_child}-0.1.0-"
    ));
    assert!(!trusted_child_args.contains(&"--no-verify"));
}

fn plan_verify(dir: &std::path::Path, extra: &[&str]) -> anyhow::Result<cargo_verus::CargoRunPlan> {
    let mut args = vec![BIN_NAME, "verify", "--override-verus-version", "VerusVersion"];
    args.extend_from_slice(extra);
    match plan_execution(dir, args)? {
        ExecutionPlan::RunCargo(cargo_plan) => Ok(cargo_plan),
        _ => panic!("expected `ExecutionPlan::RunCargo`"),
    }
}

fn is_no_verify(plan: &cargo_verus::CargoRunPlan, name: &str, version: &str) -> bool {
    let args =
        plan.parse_driver_args_for_key_prefix(&format!("{VERUS_DRIVER_ARGS_FOR}{name}-{version}-"));
    args.contains(&"--no-verify")
}

/// Workspace members `b` and `c` both depend on non-member `a` (issue #3185, shape 2).
fn shared_dep_workspace(workspace_trust: Option<&[&str]>) -> MockWorkspace {
    let mut workspace =
        MockWorkspace::new().non_member("a", MockPackage::new("a").lib().verify(true)).members([
            MockPackage::new("b").lib().verify(true).deps([MockDep::path("a", "../a")]),
            MockPackage::new("c").lib().verify(true).deps([MockDep::path("a", "../a")]),
        ]);
    if let Some(names) = workspace_trust {
        workspace = workspace.trusted_crates(names.iter().copied());
    }
    workspace
}

#[test]
fn trusted_crates_in_workspace_member_is_rejected() {
    // `c` trusting `a` used to skip verification of `a` for `b` too under `--workspace`.
    let workspace_dir = MockWorkspace::new()
        .non_member("a", MockPackage::new("a").lib().verify(true))
        .members([
            MockPackage::new("b").lib().verify(true).deps([MockDep::path("a", "../a")]),
            MockPackage::new("c")
                .lib()
                .verify(true)
                .trusted_crates(["a"])
                .deps([MockDep::path("a", "../a")]),
        ])
        .materialize();

    for extra in [&["--workspace"][..], &["-p", "b"], &["-p", "c"]] {
        let err = plan_verify(workspace_dir.path(), extra).err().expect("planning must fail");
        let msg = format!("{err:#}");
        assert!(msg.contains("workspace member `c`"), "{msg}");
        assert!(msg.contains("[workspace.metadata.verus]"), "{msg}");
    }
}

#[test]
fn trusted_crates_in_single_member_workspace_is_rejected() {
    // A member whose manifest is not the workspace root manifest is not a standalone package.
    let workspace_dir = MockWorkspace::new()
        .non_member("a", MockPackage::new("a").lib().verify(true))
        .members([MockPackage::new("r")
            .lib()
            .verify(true)
            .trusted_crates(["a"])
            .deps([MockDep::path("a", "../a")])])
        .materialize();
    let err = plan_verify(workspace_dir.path(), &[]).err().expect("planning must fail");
    assert!(format!("{err:#}").contains("workspace member `r`"));
}

#[test]
fn workspace_trust_is_independent_of_selected_roots() {
    for (trust, expect_trusted) in [(None, false), (Some(&["a"][..]), true)] {
        let workspace_dir = shared_dep_workspace(trust).materialize();
        for extra in [&["--workspace"][..], &["-p", "b"], &["-p", "c"]] {
            let plan = plan_verify(workspace_dir.path(), extra).expect("plan");
            assert_eq!(
                is_no_verify(&plan, "a", "0.1.0"),
                expect_trusted,
                "trust = {trust:?}, args = {extra:?}"
            );
            for member in ["b", "c"] {
                assert!(!is_no_verify(&plan, member, "0.1.0"));
            }
        }
    }
}

#[test]
fn workspace_trust_verify_trusted() {
    let workspace_dir = shared_dep_workspace(Some(&["a"])).materialize();
    let plan =
        plan_verify(workspace_dir.path(), &["--workspace", "--verify-trusted"]).expect("plan");
    assert!(!is_no_verify(&plan, "a", "0.1.0"));
}

/// `r` depends on `a 0.1.0` and on `m`; `m` depends on a different package `a 0.2.0`.
fn same_name_workspace(trust: &[&str]) -> tempfile::TempDir {
    MockWorkspace::new()
        .trusted_crates(trust.iter().copied())
        .non_member("a1", MockPackage::new("a").version("0.1.0").lib().verify(true))
        .non_member("a2", MockPackage::new("a").version("0.2.0").lib().verify(true))
        .members([
            MockPackage::new("m").lib().verify(true).deps([MockDep::path("a", "../a2")]),
            MockPackage::new("r")
                .lib()
                .verify(true)
                .deps([MockDep::path("a", "../a1"), MockDep::workspace("m")]),
        ])
        .materialize()
}

#[test]
fn trusted_crates_ambiguous_name_is_rejected() {
    let workspace_dir = same_name_workspace(&["a"]);
    let err = plan_verify(workspace_dir.path(), &["-p", "r"]).err().expect("planning must fail");
    let msg = format!("{err:#}");
    assert!(msg.contains("`trusted_crates` entry `a` is ambiguous"), "{msg}");
    assert!(msg.contains("a@<version>"), "{msg}");
}

#[test]
fn trusted_crates_name_at_version_selects_one_package() {
    let workspace_dir = same_name_workspace(&["a@0.1.0"]);
    let plan = plan_verify(workspace_dir.path(), &["-p", "r"]).expect("plan");
    assert!(is_no_verify(&plan, "a", "0.1.0"));
    assert!(!is_no_verify(&plan, "a", "0.2.0"));
    assert!(!is_no_verify(&plan, "m", "0.1.0"));
    assert!(!is_no_verify(&plan, "r", "0.1.0"));
}

#[test]
fn trusted_crates_unknown_or_invalid_entry_is_rejected() {
    let workspace_dir = shared_dep_workspace(Some(&["nonexistent"])).materialize();
    let err =
        plan_verify(workspace_dir.path(), &["--workspace"]).err().expect("planning must fail");
    assert!(format!("{err:#}").contains("does not match any package"));

    let workspace_dir = shared_dep_workspace(Some(&["a@0.1"])).materialize();
    let err =
        plan_verify(workspace_dir.path(), &["--workspace"]).err().expect("planning must fail");
    assert!(format!("{err:#}").contains("invalid version"));
}

#[test]
fn trusted_crates_cannot_include_selected_root() {
    let workspace_dir = shared_dep_workspace(Some(&["b"])).materialize();
    let err =
        plan_verify(workspace_dir.path(), &["--workspace"]).err().expect("planning must fail");
    assert!(format!("{err:#}").contains("cannot be listed in `trusted_crates`: b"));
    // Trusting a member is fine when it is not selected for verification.
    let plan = plan_verify(workspace_dir.path(), &["-p", "c"]).expect("plan");
    assert!(!is_no_verify(&plan, "a", "0.1.0"));
}

#[test]
fn trusted_crates_in_standalone_package() {
    let dep_dir = MockPackage::new("a").lib().verify(true).materialize();
    let dep_path = dep_dir.path().to_str().expect("utf-8 path").to_owned();
    let project_dir = MockPackage::new("r")
        .lib()
        .verify(true)
        .trusted_crates(["a"])
        .deps([MockDep::path("a", &dep_path)])
        .materialize();
    let plan = plan_verify(project_dir.path(), &[]).expect("plan");
    assert!(is_no_verify(&plan, "a", "0.1.0"));
    assert!(!is_no_verify(&plan, "r", "0.1.0"));
}

/// `r` has an optional dependency on `a 0.1.0` (feature `a`), and depends on `m`; `m` depends on
/// `a 0.2.0` unless `with_m` is false. Packages present only under a disabled feature are absent
/// from `cargo metadata`, so trust must be matched against the all-features graph.
fn optional_dep_workspace(trust: &[&str], with_m: bool) -> tempfile::TempDir {
    let mut r_deps = vec![MockDep::path("a", "../a1").optional()];
    let mut workspace = MockWorkspace::new()
        .trusted_crates(trust.iter().copied())
        .non_member("a1", MockPackage::new("a").version("0.1.0").lib().verify(true));
    if with_m {
        r_deps.push(MockDep::workspace("m"));
        workspace = workspace
            .non_member("a2", MockPackage::new("a").version("0.2.0").lib().verify(true))
            .members([MockPackage::new("m")
                .lib()
                .verify(true)
                .deps([MockDep::path("a", "../a2")])]);
    }
    workspace.members([MockPackage::new("r").lib().verify(true).deps(r_deps)]).materialize()
}

#[test]
fn trusted_crates_ambiguity_is_independent_of_features() {
    // Without the feature, only `a 0.2.0` is in the build; `"a"` must not silently select it.
    let workspace_dir = optional_dep_workspace(&["a"], true);
    for extra in [&["-p", "r"][..], &["-p", "r", "--features", "r/a"]] {
        let err = plan_verify(workspace_dir.path(), extra).err().expect("planning must fail");
        let msg = format!("{err:#}");
        assert!(msg.contains("`trusted_crates` entry `a` is ambiguous"), "{extra:?}: {msg}");
    }
}

#[test]
fn trusted_crates_optional_dep_with_version() {
    let workspace_dir = optional_dep_workspace(&["a@0.1.0"], true);

    let plan = plan_verify(workspace_dir.path(), &["-p", "r"]).expect("plan");
    assert!(!is_no_verify(&plan, "a", "0.2.0"));

    let plan = plan_verify(workspace_dir.path(), &["-p", "r", "--features", "r/a"]).expect("plan");
    assert!(is_no_verify(&plan, "a", "0.1.0"));
    assert!(!is_no_verify(&plan, "a", "0.2.0"));
}

#[test]
fn trusted_crates_disabled_optional_dep_is_not_an_error() {
    let workspace_dir = optional_dep_workspace(&["a"], false);

    let plan = plan_verify(workspace_dir.path(), &["-p", "r"]).expect("plan");
    assert!(!is_no_verify(&plan, "r", "0.1.0"));

    let plan = plan_verify(workspace_dir.path(), &["-p", "r", "--features", "r/a"]).expect("plan");
    assert!(is_no_verify(&plan, "a", "0.1.0"));
}
