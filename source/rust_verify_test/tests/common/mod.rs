#![allow(dead_code, clippy::result_large_err)]

extern crate rustc_driver;
extern crate rustc_errors;
extern crate rustc_span;

use serde::Deserialize;

#[allow(unused_imports)]
pub use rust_verify_test_macros::{code, code_str, verus_code, verus_code_str};

#[derive(Clone, Debug, Deserialize)]
pub struct DiagnosticText {
    pub text: String,
    pub highlight_start: usize,
    pub highlight_end: usize,
}

#[derive(Clone, Debug, Deserialize)]
pub struct DiagnosticSpan {
    pub file_name: String,
    pub line_start: usize,
    pub line_end: usize,
    pub column_start: usize,
    pub column_end: usize,
    pub byte_start: usize,
    pub byte_end: usize,
    pub is_primary: bool,
    pub label: Option<String>,
    pub text: Vec<DiagnosticText>,
}

#[derive(Clone, Debug, Deserialize)]
pub struct DiagnosticCode {
    pub code: String,
    pub explanation: Option<String>,
}

#[derive(Clone, Debug, Deserialize)]
pub struct Diagnostic {
    pub code: Option<DiagnosticCode>,
    pub message: String,
    pub level: String,
    pub spans: Vec<DiagnosticSpan>,
    pub rendered: String,
}

#[derive(Clone, Debug)]
pub struct TestErr {
    pub errors: Vec<Diagnostic>,
    pub warnings: Vec<Diagnostic>,
    pub notes: Vec<Diagnostic>,
    pub expand_errors_notes: Vec<Diagnostic>, // produced by the `--expand-errors` flag
    pub json_output: Option<serde_json::Value>, // captured when `--output-json` is used
}

/// The cargo profile directory (e.g., `target-verus/debug`) that contains the Verus build
/// artifacts and the test binaries.
///
/// We can't simply walk up a fixed number of directories from the test binary, since cargo's
/// build-dir layout changed in Rust 1.100: test binaries now live in
/// `<target-dir>/<profile>/build/<package>/<hash>/out/` rather than `<target-dir>/<profile>/deps/`.
/// Instead, we find the ancestor of the test binary that is a direct child of the target dir.
pub fn target_profile_dir() -> std::path::PathBuf {
    let target_dir = std::path::Path::new(env!("CARGO_TARGET_TMPDIR"))
        .parent()
        .expect("CARGO_TARGET_TMPDIR should have a parent");
    let target_dir = target_dir.canonicalize().unwrap_or(target_dir.to_path_buf());
    let current_exe = std::env::current_exe().unwrap();
    let current_exe = current_exe.canonicalize().unwrap_or(current_exe);
    current_exe
        .ancestors()
        .find(|a| a.parent() == Some(target_dir.as_path()))
        .expect("test binary should be inside the cargo target dir (setting a separate cargo `build-dir` is not supported)")
        .to_path_buf()
}

/// The directory with the Verus build artifacts (`target-verus/<profile>`).
pub fn verus_target_profile_dir() -> std::path::PathBuf {
    let profile_dir = target_profile_dir();
    let profile = profile_dir.file_name().unwrap();
    profile_dir
        .ancestors()
        .nth(2)
        .expect("expected path to have at least two parents")
        .join("target-verus")
        .join(profile)
}

pub fn verify_files(
    name: &str,
    files: impl IntoIterator<Item = (String, String)>,
    entry_file: String,
    options: &[&str],
) -> Result<(), TestErr> {
    verify_files_vstd(name, files, entry_file, false, options)
}

use std::{cell::RefCell, path};
thread_local! {
    pub static THREAD_LOCAL_TEST_NAME: RefCell<Option<String>> = const { RefCell::new(None) };
    /// Directory that the next run_verus call on this thread should write its logs to
    pub static THREAD_LOCAL_TEST_LOG_DIR: RefCell<Option<std::path::PathBuf>> =
        const { RefCell::new(None) };
}

/// If VERUS_TEST_LOG_DIR is set, record the test's source files under
/// `$VERUS_TEST_LOG_DIR/<test binary>/<test name>/src` and arrange for the next run_verus call
/// on this thread to write its SST and AIR logs to `$VERUS_TEST_LOG_DIR/<test binary>/<test name>/log`.
/// Unlike VERUS_EXTRA_ARGS="--log-all", this works when many tests run at once.
/// Only the first run of a test is recorded (some tests run Verus more than once).
pub fn prepare_test_log_dir(
    test_binary: &str,
    test_name: &str,
    entry_file: &str,
    files: &[(String, String)],
    options: &[&str],
) {
    let Ok(root) = std::env::var("VERUS_TEST_LOG_DIR") else {
        return;
    };
    // test binaries are named <test file>-<hash>
    let test_binary = match test_binary.rsplit_once('-') {
        Some((stem, hash)) if hash.chars().all(|c| c.is_ascii_hexdigit()) => stem,
        _ => test_binary,
    };
    let test_dir = std::path::PathBuf::from(root).join(test_binary).join(test_name);
    if std::fs::create_dir_all(test_dir.parent().unwrap()).is_err()
        || std::fs::create_dir(&test_dir).is_err()
    {
        return;
    }
    let src_dir = test_dir.join("src");
    std::fs::create_dir(&src_dir).expect("failed to create test log src directory");
    for (file_name, file_contents) in files {
        std::fs::write(src_dir.join(file_name), file_contents)
            .expect("failed to write test log source file");
    }
    let meta = serde_json::json!({
        "test_binary": test_binary,
        "test_name": test_name,
        "entry_file": entry_file,
        "options": options,
    });
    std::fs::write(test_dir.join("meta.json"), meta.to_string())
        .expect("failed to write test log meta.json");
    THREAD_LOCAL_TEST_LOG_DIR.with(|d| *d.borrow_mut() = Some(test_dir.join("log")));
}

/// Record the outcome of the Verus run whose logs were requested by prepare_test_log_dir
fn record_test_log_result(log_dir: &std::path::Path, run: &std::process::Output) {
    let test_dir = log_dir.parent().unwrap();
    let result = serde_json::json!({
        "exit_code": run.status.code(),
        "stdout": String::from_utf8_lossy(&run.stdout),
        "stderr": String::from_utf8_lossy(&run.stderr),
    });
    std::fs::write(test_dir.join("verus_result.json"), result.to_string())
        .expect("failed to write test log verus_result.json");
}

pub fn verify_files_vstd(
    name: &str,
    files: impl IntoIterator<Item = (String, String)>,
    entry_file: String,
    import_vstd: bool,
    options: &[&str],
) -> Result<(), TestErr> {
    verify_files_vstd_all_diags(name, files, entry_file, import_vstd, options).map(|_| ())
}

pub fn verify_files_vstd_all_diags(
    name: &str,
    files: impl IntoIterator<Item = (String, String)>,
    entry_file: String,
    import_vstd: bool,
    options: &[&str],
) -> Result<TestErr, TestErr> {
    THREAD_LOCAL_TEST_NAME.with(|tn| *tn.borrow_mut() = Some(name.to_string()));

    fn print_input_dir_rerun_info(
        test_input_dir: &std::path::PathBuf,
        options: &[&str],
        entry_file: &String,
    ) {
        eprintln!("the input directory is {}", test_input_dir.to_string_lossy());
        eprintln!("{}", yansi::Paint::blue("rerun this test with:"));
        eprintln!(
            "cargo run --release -p rust_verify -- --crate-type=lib {} {}",
            options.join(" "),
            test_input_dir.join(entry_file).to_string_lossy()
        );
        eprintln!();
    }

    let files: Vec<(String, String)> = files.into_iter().collect();

    let target_dir = target_profile_dir();

    let (test_binary, test_name) = {
        let mut args = std::env::args();
        let test_binary = std::path::PathBuf::from(args.next().unwrap());
        let test_name = THREAD_LOCAL_TEST_NAME.with(|tn| tn.take().unwrap());
        (test_binary.file_name().unwrap().to_str().unwrap().to_string(), test_name)
    };
    let test_input_dir_parent = target_dir.join("test_inputs");

    std::fs::create_dir_all(&test_input_dir_parent).unwrap();
    let test_input_dir = test_input_dir_parent.join(format!("{test_binary}-{test_name}"));
    if test_input_dir.exists() {
        std::fs::remove_dir_all(&test_input_dir).unwrap();
    }
    std::fs::create_dir(&test_input_dir).unwrap();

    let keep_test_dir = std::env::var("VERUS_KEEP_TEST_DIR")
        .ok()
        .and_then(|x| if x.trim() == "0" { None } else { Some(()) })
        .is_some();
    if keep_test_dir {
        print_input_dir_rerun_info(&test_input_dir, options, &entry_file);
    }

    prepare_test_log_dir(&test_binary, &test_name, &entry_file, &files, options);

    for (file_name, file_contents) in files {
        use std::io::Write;
        let mut f = std::fs::File::create(test_input_dir.join(file_name))
            .expect("failed to create test file");
        f.write_all(file_contents.as_bytes()).expect("failed to write test file contents");
    }

    let run =
        run_verus(options, &test_input_dir, &test_input_dir.join(&entry_file), import_vstd, true);
    let rust_output = std::str::from_utf8(&run.stderr[..]).unwrap().trim();
    let json_output = if options.contains(&"--output-json") {
        let stdout_str = std::str::from_utf8(&run.stdout[..]).unwrap_or("").trim();
        serde_json::from_str(stdout_str).ok()
    } else {
        None
    };

    let mut errors = Vec::new();
    let mut expand_errors_notes = Vec::new();

    #[cfg(target_os = "windows")]
    let is_run_success = run.status.success();

    #[cfg(not(target_os = "windows"))]
    let is_run_success = run.status.success();

    #[cfg(not(target_os = "windows"))]
    {
        use std::os::unix::process::ExitStatusExt;
        if let Some(signal) = run.status.signal() {
            eprintln!("test terminated by a signal: {:?}", signal);
        }
    }

    let mut is_failure = !is_run_success;
    let (warnings, notes) =
        parse_diags(rust_output, &mut errors, &mut expand_errors_notes, &mut is_failure);

    if !keep_test_dir {
        if !is_failure {
            std::fs::remove_dir_all(&test_input_dir).unwrap();
        } else {
            print_input_dir_rerun_info(&test_input_dir, options, &entry_file);
        }
    }

    if is_failure {
        Err(TestErr { errors, warnings, notes, expand_errors_notes, json_output })
    } else {
        Ok(TestErr { errors, warnings, notes, expand_errors_notes, json_output })
    }
}

pub fn parse_diags(
    rust_output: &str,
    errors: &mut Vec<Diagnostic>,
    expand_errors_notes: &mut Vec<Diagnostic>,
    is_failure: &mut bool,
) -> (Vec<Diagnostic>, Vec<Diagnostic>) {
    let aborting_due_to_re =
        regex::Regex::new(r"^aborting due to( [0-9]+)? previous errors?").unwrap();

    let mut warnings = Vec::new();
    let mut notes = Vec::new();

    // eprintln!("rust_output: {}", &rust_output);
    if rust_output.len() > 0 {
        for ss in rust_output.split("\n") {
            let diag: Result<Diagnostic, _> = serde_json::from_str(ss);
            if let Ok(diag) = diag {
                eprintln!("{}", diag.rendered);
                if diag.level == "note" && diag.message.starts_with("diagnostics via expansion") {
                    // TODO(main_new) define in defs
                    expand_errors_notes.push(diag);
                    continue;
                } else if diag.level == "note" {
                    notes.push(diag);
                    continue;
                } else if diag.level == "warning" {
                    warnings.push(diag);
                    continue;
                } else if diag.level == "failure-note" {
                    continue;
                }
                assert!(diag.level == "error");
                if aborting_due_to_re.is_match(&diag.message) {
                    continue;
                }
                errors.push(diag);
            } else {
                *is_failure = true;
                eprintln!("[unexpected json] \"{}\"", ss);
            }
        }
    }
    (warnings, notes)
}

/// Extra arguments for verifying one crate of a multi-crate test (see verify_crates)
#[derive(Default)]
pub struct CrateArgs {
    /// Previously verified crates to import: (crate name, rlib path, exported vir path)
    pub deps: Vec<(String, std::path::PathBuf, std::path::PathBuf)>,
    /// If Some((rlib, vir)), compile this crate to rlib and export its VIR to vir
    pub export: Option<(std::path::PathBuf, std::path::PathBuf)>,
    /// Crates that Verus does not import: (crate name, library path), for `--extern` only
    pub externs: Vec<(String, std::path::PathBuf)>,
}

pub fn run_verus(
    options: &[&str],
    test_dir: &std::path::Path,
    entry_file: &std::path::PathBuf,
    import_vstd: bool,
    json_errors: bool,
) -> std::process::Output {
    run_verus_with_crate_args(
        options,
        test_dir,
        entry_file,
        import_vstd,
        json_errors,
        &CrateArgs::default(),
    )
}

pub fn run_verus_with_crate_args(
    options: &[&str],
    test_dir: &std::path::Path,
    entry_file: &std::path::PathBuf,
    import_vstd: bool,
    json_errors: bool,
    crate_args: &CrateArgs,
) -> std::process::Output {
    if std::env::var("VERUS_IN_VARGO").is_err() {
        panic!("not running in vargo, read the README for instructions");
    }

    let extra_args: Vec<_> = std::env::var("VERUS_EXTRA_ARGS")
        .map(|x| x.split_whitespace().map(|x| x.to_string()).collect::<Vec<_>>())
        .unwrap_or(Vec::new());

    #[cfg(target_os = "macos")]
    let (pre, dl, exe) = ("lib", "dylib", "");

    #[cfg(target_os = "linux")]
    let (pre, dl, exe) = ("lib", "so", "");

    #[cfg(target_os = "windows")]
    let (pre, dl, exe) = ("", "dll", ".exe");

    let verus_target_path = verus_target_profile_dir();

    let verus_target_path_str = verus_target_path.to_str().unwrap();

    let lib_builtin_path = verus_target_path.join("libverus_builtin.rlib");
    assert!(lib_builtin_path.exists());
    let lib_builtin_path = lib_builtin_path.to_str().unwrap();
    let lib_builtin_macros_path =
        verus_target_path.join(format!("{}verus_builtin_macros.{}", pre, dl));
    assert!(lib_builtin_macros_path.exists());
    let lib_builtin_macros_path = lib_builtin_macros_path.to_str().unwrap();
    let lib_state_machines_macros_path =
        verus_target_path.join(format!("{}verus_state_machines_macros.{}", pre, dl));
    assert!(lib_state_machines_macros_path.exists());
    let lib_state_machines_macros_path = lib_state_machines_macros_path.to_str().unwrap();

    let bin = verus_target_path.join(format!("rust_verify{exe}"));

    // Delay so that we not only "wait_exists" for the files to be created,
    // but also wait for the files to be written to and closed.
    #[cfg(target_os = "windows")]
    std::thread::sleep(std::time::Duration::from_millis(1000));

    let mut verus_args = Vec::new();
    let mut no_external_by_default = false;
    let mut is_core = false;
    let mut use_internal_test_mode = true;
    let mut allow_hand_written_internal_attrs = false;
    let mut crate_name = "test_crate";
    let mut crate_type = "lib";

    for option in options.iter() {
        if let Some(name) = option.strip_prefix("--crate-name=") {
            crate_name = name;
        } else if *option == "--crate-type=bin" {
            crate_type = "bin";
        } else if let Some(metadata) = option.strip_prefix("-Cmetadata=") {
            verus_args.push("-C".to_string());
            verus_args.push(format!("metadata={metadata}"));
        } else if let Some(module) = option.strip_prefix("--verify-only-module ") {
            verus_args.push("--verify-only-module".to_string());
            verus_args.push(module.to_string());
        } else if *option == "--expand-errors" {
            verus_args.push("--expand-errors".to_string());
            verus_args.push("--multiple-errors".to_string());
            verus_args.push("2".to_string());
        } else if *option == "--compile" {
            verus_args.push("--compile".to_string());
        } else if *option == "--no-external-by-default" {
            no_external_by_default = true;
        } else if *option == "--no-lifetime" {
            verus_args.push("--no-lifetime".to_string());
        } else if *option == "--no-check-drops" {
            verus_args.push("--no-check-drops".to_string());
        } else if *option == "--no-erasure-check" {
            verus_args.push("--no-erasure-check".to_string());
        } else if *option == "--build-sst" {
            verus_args.push("--build-sst".to_string());
        } else if *option == "--no-verify" {
            verus_args.push("--no-verify".to_string());
        } else if *option == "--no-report-long-running" {
            verus_args.push("--no-report-long-running".to_string());
        } else if *option == "--no-cheating" {
            verus_args.push("--no-cheating".to_string());
        } else if *option == "--no-trait-conflicts" {
            verus_args.push("--no-trait-conflicts".to_string());
        } else if *option == "--output-json" {
            verus_args.push("--output-json".to_string());
        } else if *option == "--incremental" {
            // mimic cargo's default for dev builds
            verus_args.push("-C".to_string());
            verus_args.push(format!("incremental={}", test_dir.join("incremental").display()));
        } else if *option == "--time" {
            verus_args.push("--time".to_string());
        } else if *option == "vstd" {
            // ignore
        } else if *option == "-V allow-inline-air" {
            verus_args.push("-V".to_string());
            verus_args.push("allow-inline-air".to_string());
        } else if *option == "-V ignore-unexpected-smt" {
            verus_args.push("-V".to_string());
            verus_args.push("ignore-unexpected-smt".to_string());
        } else if *option == "-V check-api-safety" {
            verus_args.push("-V".to_string());
            verus_args.push("check-api-safety".to_string());
        } else if *option == "-V axiom-usage-info" {
            verus_args.push("-V".to_string());
            verus_args.push("axiom-usage-info".to_string());
        } else if *option == "-V spinoff-all" {
            verus_args.push("-V".to_string());
            verus_args.push("spinoff-all".to_string());
        } else if *option == "-V cvc5-smtlib" {
            verus_args.push("-V".to_string());
            verus_args.push("cvc5-smtlib".to_string());
        } else if *option == "--log-mono-items" {
            verus_args.push("--log".to_string());
            verus_args.push("mono-items".to_string());
        } else if let Some(level) = option.strip_prefix("-Copt-level=") {
            verus_args.push("-C".to_string());
            verus_args.push(format!("opt-level={level}"));
        } else if *option == "--log-smt" {
            verus_args.push("--log".to_string());
            verus_args.push("smt".to_string());
        } else if let Some(log_dir) = option.strip_prefix("--log-dir=") {
            verus_args.push("--log-dir".to_string());
            verus_args.push(log_dir.to_string());
        } else if *option == "--is-core" {
            verus_args.push("--is-core".to_string());
            is_core = true;
        } else if *option == "--disable-internal-test-mode" {
            use_internal_test_mode = false;
        } else if *option == "--allow-hand-written-internal-attrs" {
            allow_hand_written_internal_attrs = true;
        } else if *option == "no-bv-simplify" {
            verus_args.push("-V".to_string());
            verus_args.push("no-bv-simplify".to_string());
        } else if *option == "--edition 2024" {
            verus_args.push("--edition".to_string());
            verus_args.push("2024".to_string());
        } else if *option == "cvc5" {
            verus_args.push("-V".to_string());
            verus_args.push("cvc5".to_string());
        } else if option.starts_with("observer=") {
            verus_args.push("-V".to_string());
            verus_args.push(option.to_string());
        } else if *option == "--edition 2021" {
            verus_args.push("--edition".to_string());
            verus_args.push("2021".to_string());
        } else if *option == "--edition 2018" {
            verus_args.push("--edition".to_string());
            verus_args.push("2018".to_string());
        } else {
            panic!("option '{}' not recognized by test harness", option);
        }
    }
    if allow_hand_written_internal_attrs {
        verus_args.insert(0, "--internal-test-allow-hand-written-internal-attrs".to_string());
    }
    if use_internal_test_mode {
        verus_args.insert(0, "--internal-test-mode".to_string());
    }
    if no_external_by_default {
        verus_args.push("--no-external-by-default".to_string());
    }

    verus_args.extend(
        vec![
            "--crate-name".to_string(),
            crate_name.to_string(),
            "--crate-type".to_string(),
            crate_type.to_string(),
        ]
        .into_iter(),
    );
    if !is_core {
        verus_args.extend(
            vec!["--extern".to_string(), format!("verus_builtin={lib_builtin_path}")].into_iter(),
        );
    }
    verus_args.extend(
        vec![
            "--extern".to_string(),
            format!("verus_builtin_macros={lib_builtin_macros_path}"),
            "--extern".to_string(),
            format!("verus_state_machines_macros={lib_state_machines_macros_path}"),
            "-L".to_string(),
            format!("dependency={verus_target_path_str}"),
            // suppress Rust's generation of long-type files
            "-Z".to_string(),
            "write_long_types_to_disk=no".to_string(),
            // suppress common warnings in examples and tests
            "-A".to_string(),
            "non_snake_case".to_string(),
            "-A".to_string(),
            "deprecated".to_string(),
        ]
        .into_iter(),
    );

    let compile = options.contains(&"--compile");
    verus_args.push("-o".to_string());
    if let Some((rlib, vir)) = &crate_args.export {
        verus_args.push(rlib.to_str().expect("valid path").to_owned());
        if !compile {
            verus_args.push("--compile".to_string());
        }
        verus_args.push("--export".to_string());
        verus_args.push(vir.to_str().expect("valid path").to_owned());
    } else if compile {
        verus_args.push(test_dir.join("libtest.rlib").to_str().expect("valid path").to_owned());
    } else {
        verus_args
            .push(test_dir.join("libtest_crate.rmeta").to_str().expect("valid path").to_owned());
        verus_args.push("--emit=metadata".to_string());
    }

    if json_errors {
        verus_args.push("--error-format=json".to_string());
    }

    verus_args.extend(extra_args.into_iter());

    let test_log_dir = THREAD_LOCAL_TEST_LOG_DIR.with(|d| d.take());
    if let Some(log_dir) = &test_log_dir {
        verus_args.extend(
            ["--log-dir", log_dir.to_str().unwrap(), "--log", "vir-sst", "--log", "air"]
                .map(|x| x.to_string()),
        );
    }

    verus_args.push(entry_file.to_str().unwrap().to_string());

    if import_vstd && !is_core && use_internal_test_mode {
        let lib_vstd_vir_path = verus_target_path.join("vstd.vir");
        let lib_vstd_vir_path = lib_vstd_vir_path.to_str().unwrap();
        let lib_vstd_path = verus_target_path.join("libvstd.rlib");
        let lib_vstd_path = lib_vstd_path.to_str().unwrap();
        verus_args.append(&mut vec!["--cfg".to_string(), "vstd_todo".to_string()]);
        verus_args.append(&mut vec![
            "--extern".to_string(),
            format!("vstd={lib_vstd_path}"),
            "--import".to_string(),
            format!("vstd={lib_vstd_vir_path}"),
        ]);
    }

    if !import_vstd {
        verus_args.append(&mut vec!["--cfg".to_string(), "verus_no_vstd".to_string()]);
    }

    for (dep_name, rlib, vir) in crate_args.deps.iter() {
        verus_args.push("--extern".to_string());
        verus_args.push(format!("{dep_name}={}", rlib.to_str().expect("valid path")));
        verus_args.push("--import".to_string());
        verus_args.push(format!("{dep_name}={}", vir.to_str().expect("valid path")));
        // (the libraries that this one was built with are next to it)
        verus_args.push("-L".to_string());
        verus_args.push(format!(
            "dependency={}",
            rlib.parent().expect("library directory").to_str().expect("valid path")
        ));
    }
    for (dep_name, lib) in crate_args.externs.iter() {
        verus_args.push("--extern".to_string());
        verus_args.push(format!("{dep_name}={}", lib.to_str().expect("valid path")));
    }

    let mut child = std::process::Command::new(bin);
    child.env(
        "VERUS_Z3_PATH",
        std::env::var("VERUS_Z3_PATH")
            .map(|p| {
                let p = std::path::PathBuf::from(p);
                (if p.is_relative() { std::path::PathBuf::from("..").join(p) } else { p })
                    .into_os_string()
            })
            .unwrap_or({
                if cfg!(target_os = "windows") {
                    std::ffi::OsString::from("..\\z3.exe")
                } else {
                    std::ffi::OsString::from("../z3")
                }
            }),
    );
    let child = child
        .args(&verus_args[..])
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .expect("could not execute test rustc process");
    let run = child.wait_with_output().expect("lifetime rustc wait failed");
    if let Some(log_dir) = &test_log_dir {
        record_test_log_result(log_dir, &run);
    }
    run
}

pub fn run_verus_raw(args: &[&str], dir: &std::path::Path) -> std::process::Output {
    if std::env::var("VERUS_IN_VARGO").is_err() {
        panic!("not running in vargo, read the README for instructions");
    }
    let exe = if cfg!(target_os = "windows") { ".exe" } else { "" };

    let verus_target_path = verus_target_profile_dir();
    let bin = verus_target_path.join(format!("rust_verify{exe}"));

    let z3 = std::env::var("VERUS_Z3_PATH")
        .map(|p| {
            let p = std::path::PathBuf::from(p);
            if p.is_relative() { std::path::PathBuf::from("..").join(p) } else { p }
        })
        .unwrap_or({
            if cfg!(target_os = "windows") {
                std::path::PathBuf::from("..\\z3.exe")
            } else {
                std::path::PathBuf::from("../z3")
            }
        });
    let z3 = path::absolute(z3).expect("Failed to find absolute path for Z3 executable");

    std::process::Command::new(bin)
        .current_dir(dir)
        .env("VERUS_Z3_PATH", z3)
        .args(args)
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .expect("could not execute verus")
        .wait_with_output()
        .expect("raw verus wait failed")
}

pub fn run_cargo_verus(args: &[&str], dir: &std::path::Path) -> std::process::Output {
    run_cargo_verus_with_target(args, dir, &dir.join("target"))
}

pub fn run_cargo_verus_with_target(
    args: &[&str],
    dir: &std::path::Path,
    target_dir: &std::path::Path,
) -> std::process::Output {
    if std::env::var("VERUS_IN_VARGO").is_err() {
        panic!("not running in vargo, read the README for instructions");
    }
    #[cfg(any(target_os = "macos", target_os = "linux"))]
    let exe = "";

    #[cfg(target_os = "windows")]
    let exe = ".exe";

    // Compute the path to the cargo-verus executable,
    // following the pattern from run_verus
    let verus_target_path = verus_target_profile_dir();
    let bin = verus_target_path.join(format!("cargo-verus{exe}"));

    let mut child = std::process::Command::new(bin);
    let invocation_dir = tempfile::tempdir().expect("temporary cargo invocation directory");
    let manifest_path = dir.join("Cargo.toml");
    if args.first() == Some(&"new") {
        child.current_dir(dir);
    } else {
        child.current_dir(invocation_dir.path());
    }
    child.env("CARGO_TARGET_DIR", target_dir);
    child.env("CARGO_BUILD_TARGET_DIR", target_dir);
    child.env("CARGO_BUILD_BUILD_DIR", target_dir);

    let z3 = std::env::var("VERUS_Z3_PATH")
        .map(|p| {
            let p = std::path::PathBuf::from(p);
            (if p.is_relative() { std::path::PathBuf::from("..").join(p) } else { p })
                .into_os_string()
        })
        .unwrap_or({
            if cfg!(target_os = "windows") {
                std::ffi::OsString::from("..\\z3.exe")
            } else {
                std::ffi::OsString::from("../z3")
            }
        });
    let z3 = path::absolute(z3).expect("Failed to find absolute path for Z3 executable");
    child.env("VERUS_Z3_PATH", z3);

    let mut cargo_verus_args = Vec::new();
    cargo_verus_args.push(args[0]);
    if args.first() != Some(&"new") {
        cargo_verus_args
            .extend(["--manifest-path", manifest_path.to_str().expect("valid manifest path")]);
    }
    cargo_verus_args.extend(&args[1..]);

    let child = child
        .args(cargo_verus_args)
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .expect("could not execute cargo-verus process");
    let run = child.wait_with_output().expect("cargo-verus wait failed");
    if !run.status.success() {
        let rust_output = std::str::from_utf8(&run.stderr[..]).unwrap().trim();
        eprintln!("Failed with output:\n{}", rust_output);
    }
    run
}

// Assumes normal `cargo` is in the caller's path
pub fn run_cargo(args: &[&str], dir: &std::path::Path) -> std::process::Output {
    run_cargo_with_target(args, dir, &dir.join("target"))
}

pub fn run_cargo_with_target(
    args: &[&str],
    dir: &std::path::Path,
    target_dir: &std::path::Path,
) -> std::process::Output {
    // if std::env::var("VERUS_IN_VARGO").is_err() {
    //     panic!("not running in vargo, read the README for instructions");
    // }
    let invocation_dir = tempfile::tempdir().expect("temporary cargo invocation directory");
    let manifest_path = dir.join("Cargo.toml");
    let mut child = std::process::Command::new("cargo");
    child.current_dir(invocation_dir.path());

    // Remove Verus-specific RUSTFLAGS that are set by vargo, as they cause
    // verus_builtin and vstd to require unstable features not available on stable Rust
    child.env_remove("RUSTFLAGS");
    child.env("CARGO_TARGET_DIR", target_dir);
    child.env("CARGO_BUILD_TARGET_DIR", target_dir);
    child.env("CARGO_BUILD_BUILD_DIR", target_dir);

    let child = child
        .args(args)
        .args(["--manifest-path", manifest_path.to_str().expect("valid manifest path")])
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .expect("could not execute cargo process");
    let run = child.wait_with_output().expect("cargo wait failed");
    if !run.status.success() {
        let rust_output = std::str::from_utf8(&run.stderr[..]).unwrap().trim();
        eprintln!("Failed with output:\n{}", rust_output);
    }
    run
}

pub const FEATURE_PRELUDE: &str = crate::common::code_str! {
    // If we're using the pre-macro-expanded vstd lib, then it might have
    // some macro-internal stuff in it, and rustc needs this option in order to accept it.
    #![feature(fmt_internals)]

    #![allow(unused_imports)]
    #![allow(unused_features)]
    #![allow(unused_macros)]
    #![allow(deprecated)]
    #![allow(non_snake_case)]
    #![allow(non_camel_case_types)]
    #![allow(non_upper_case_globals)]
    #![allow(unused_comparisons)]
    #![allow(noop_method_call)]
    #![feature(allocator_ext)]
    #![feature(proc_macro_hygiene)]
    #![feature(core_intrinsics)]
    #![feature(ptr_metadata)]
    #![feature(sized_hierarchy)]
    #![feature(btree_cursors)]
    #![feature(const_destruct)]
    #![feature(print_internals)]
    #![feature(iter_advance_by)]
    #![feature(maybe_uninit_array_assume_init)]
    #![feature(dropck_eyepatch)]
    #![feature(trivial_clone)]
};

pub const USE_PRELUDE: &str = crate::common::code_str! {
    use verus_builtin::*;
    use verus_builtin_macros::*;
};

pub fn verify_one_file(name: &str, code: String, options: &[&str]) -> Result<TestErr, TestErr> {
    let mut options: Vec<_> = options.into_iter().map(|x| *x).collect();
    let mut no_prelude = false;
    let mut exec_allows_no_decreases_clause = false;
    options.retain(|x| {
        if *x == "exec_allows_no_decreases_clause" {
            exec_allows_no_decreases_clause = true;
            false
        } else if *x == "no-auto-import-verus_builtin" {
            no_prelude = true;
            false
        } else {
            true
        }
    });

    let vstd = code.contains("vstd::") || options.contains(&"vstd");
    let code = if no_prelude {
        code
    } else {
        let exec_allows_no_decreases_clause_str = if exec_allows_no_decreases_clause {
            "#![verifier::exec_allows_no_decreases_clause]\n"
        } else {
            ""
        };
        format!(
            "{}{}{}\n{}",
            FEATURE_PRELUDE,
            exec_allows_no_decreases_clause_str,
            USE_PRELUDE,
            code.as_str()
        )
    };

    let files = vec![("test.rs".to_string(), code)];
    verify_files_vstd_all_diags(name, files, "test.rs".to_string(), vstd, &options[..])
}

/// Verify a sequence of crates, where each crate may import all of the previous crates
/// (e.g. `use a::...` for an earlier crate named "a").
/// Every crate except the last is compiled and its VIR is exported;
/// if any of these fails, its diagnostics are returned.
/// Otherwise, the result is the result of verifying the last crate.
/// All crates import vstd and are prefixed with the standard test prelude.
pub fn verify_crates(
    name: &str,
    crates: Vec<(&str, String)>,
    options: &[&str],
) -> Result<TestErr, TestErr> {
    let crates = crates.into_iter().map(|(n, code)| (n, None, code)).collect();
    verify_crates_with_deps(name, crates, options)
}

/// Like verify_crates, but each crate may optionally list the earlier crates it imports
/// (None means import all earlier crates).
pub fn verify_crates_with_deps(
    name: &str,
    crates: Vec<(&str, Option<Vec<&str>>, String)>,
    options: &[&str],
) -> Result<TestErr, TestErr> {
    verify_crates_with_lib_options(name, crates, options, &[])
}

/// Like verify_crates_with_deps, with `lib_options` added for every crate except the last
pub fn verify_crates_with_lib_options(
    name: &str,
    crates: Vec<(&str, Option<Vec<&str>>, String)>,
    options: &[&str],
    lib_options: &[&str],
) -> Result<TestErr, TestErr> {
    assert!(crates.len() >= 1);
    let current_exe = std::env::current_exe().unwrap();
    let target_dir = current_exe.parent().unwrap().parent().unwrap();
    let test_binary = current_exe.file_name().unwrap().to_str().unwrap().to_string();
    let test_input_dir = target_dir.join("test_inputs").join(format!("{test_binary}-{name}"));
    if test_input_dir.exists() {
        std::fs::remove_dir_all(&test_input_dir).unwrap();
    }
    std::fs::create_dir_all(&test_input_dir).unwrap();

    let n_crates = crates.len();
    let mut deps: Vec<(String, std::path::PathBuf, std::path::PathBuf)> = Vec::new();
    for (i, (crate_name, crate_deps, code)) in crates.into_iter().enumerate() {
        let is_last = i + 1 == n_crates;
        let entry_file = test_input_dir.join(format!("{crate_name}.rs"));
        let code = format!("{}{}\n{}", FEATURE_PRELUDE, USE_PRELUDE, code);
        std::fs::write(&entry_file, code).expect("failed to write test file");
        let crate_name_opt = format!("--crate-name={crate_name}");
        let mut crate_options: Vec<&str> = options.to_vec();
        crate_options.push(&crate_name_opt);
        if !is_last {
            crate_options.extend_from_slice(lib_options);
        }
        let export = if is_last {
            None
        } else {
            Some((
                test_input_dir.join(format!("lib{crate_name}.rlib")),
                test_input_dir.join(format!("{crate_name}.vir")),
            ))
        };
        let crate_deps = match &crate_deps {
            None => deps.clone(),
            Some(names) => names
                .iter()
                .map(|n| {
                    deps.iter()
                        .find(|(d, _, _)| d == n)
                        .unwrap_or_else(|| panic!("crate {}: unknown dependency {n}", crate_name))
                        .clone()
                })
                .collect(),
        };
        let crate_args =
            CrateArgs { deps: crate_deps, export: export.clone(), ..Default::default() };
        let run = run_verus_with_crate_args(
            &crate_options,
            &test_input_dir,
            &entry_file,
            true,
            true,
            &crate_args,
        );
        let rust_output = std::str::from_utf8(&run.stderr[..]).unwrap().trim();
        let mut errors = Vec::new();
        let mut expand_errors_notes = Vec::new();
        let mut is_failure = !run.status.success();
        let (warnings, notes) =
            parse_diags(rust_output, &mut errors, &mut expand_errors_notes, &mut is_failure);
        let result = TestErr { errors, warnings, notes, expand_errors_notes, json_output: None };
        if is_failure {
            eprintln!(
                "crate {crate_name} failed; the input directory is {}",
                test_input_dir.to_string_lossy()
            );
            return Err(result);
        }
        if is_last {
            std::fs::remove_dir_all(&test_input_dir).unwrap();
            return Ok(result);
        }
        let (rlib, vir) = export.unwrap();
        deps.push((crate_name.to_string(), rlib, vir));
    }
    unreachable!()
}

/// Test a sequence of crates, each of which may import the previous ones:
///   test_verify_crates! { #[test] name ["a" => verus_code! {...}, "b" => verus_code! {...}] => Ok(()) }
/// By default, each crate imports all earlier crates;
/// to import only some, list them after the crate name: "c" ["a"] => verus_code! {...}
#[macro_export]
macro_rules! test_verify_crates {
    ($(#[$attrs:meta])* $name:ident [$($crate_name:literal $([$($dep:literal),*])? => $body:expr),+ $(,)?] => $result:pat => $assertions:expr ) => {
        $(#[$attrs])*
        fn $name() {
            let result = verify_crates_with_deps(::std::stringify!($name), vec![$(($crate_name, {
                #[allow(unused_mut, unused_assignments)]
                let mut deps: Option<Vec<&str>> = None;
                $(deps = Some(vec![$($dep),*]);)?
                deps
            }, $body)),+], &[]);
            #[allow(irrefutable_let_patterns)]
            if let $result = result {
                $assertions
            } else {
                assert!(false, "Err(_) does not match $result");
            }
        }
    };
    ($(#[$attrs:meta])* $name:ident [$($crate_name:literal $([$($dep:literal),*])? => $body:expr),+ $(,)?] => $result:pat) => {
        $(#[$attrs])*
        fn $name() {
            let result = verify_crates_with_deps(::std::stringify!($name), vec![$(($crate_name, {
                #[allow(unused_mut, unused_assignments)]
                let mut deps: Option<Vec<&str>> = None;
                $(deps = Some(vec![$($dep),*]);)?
                deps
            }, $body)),+], &[]);
            let result_unit = result.as_ref().map(|_| ());
            #[allow(irrefutable_let_patterns)]
            if let $result = result_unit {
                if let Ok(err) = result {
                    assert_eq!(err.warnings.len(), 0);
                }
            } else {
                assert!(false, "Err(_) does not match $result");
            }
        }
    };
}

#[macro_export]
macro_rules! test_verify_one_file_with_options {
    ($(#[$attrs:meta])* $name:ident $options:expr => $body:expr => $result:pat => $assertions:expr ) => {
        $(#[$attrs])*
        fn $name() {
            let result = verify_one_file(::std::stringify!($name), $body, &$options);
            #[allow(irrefutable_let_patterns)]
            if let $result = result {
                $assertions
            } else {
                assert!(false, "Err(_) does not match $result");
            }
        }
    };
    ($(#[$attrs:meta])* $name:ident $options:expr => $body:expr => $result:pat) => {
        $(#[$attrs])*
        fn $name() {
            let result = verify_one_file(::std::stringify!($name), $body, &$options);
            let result_unit = result.as_ref().map(|_| ());
            #[allow(irrefutable_let_patterns)]
            if let $result = result_unit {
                if let Ok(err) = result {
                    assert_eq!(err.warnings.len(), 0);
                }
            } else {
                assert!(false, "Err(_) does not match $result");
            }
        }
    };
}

#[macro_export]
macro_rules! test_verify_one_file {
    ($(#[$attrs:meta])* $name:ident $body:expr => $result:pat => $assertions:expr ) => {
        test_verify_one_file_with_options!($(#[$attrs])* $name [] => $body => $result => $assertions);
    };
    ($(#[$attrs:meta])* $name:ident $body:expr => $result:pat) => {
        test_verify_one_file_with_options!($(#[$attrs])* $name [] => $body => $result);
    };
}

// We run the bit-vector tests twice; once with interpreter-based simplification on
// (to mirror what the end-user sees) and once with it off (to check that our SMT encoding
// of bit-vector operations is correct).
#[macro_export]
macro_rules! test_verify_one_bv_file_with_options {
    ($(#[$attrs:meta])* $name:ident $options:expr => $body:expr => $result:pat => $assertions:expr ) => {
        $(#[$attrs])*
        fn $name() {
            let result = verify_one_file(::std::stringify!($name), $body, &$options);
            #[allow(irrefutable_let_patterns)]
            if let $result = result {
                $assertions
            } else {
                assert!(false, "Err(_) does not match $result");
            }
            // Run a second time with simplification off
            let mut opts = Vec::new();
            opts.extend_from_slice(&$options);
            opts.push("no-bv-simplify");
            let result = verify_one_file(::std::stringify!($name), $body, opts.as_slice());
            #[allow(irrefutable_let_patterns)]
            if let $result = result {
                $assertions
            } else {
                assert!(false, "Err(_) does not match $result, with bit-vector simplification disabled");
            }
        }
    };
    ($(#[$attrs:meta])* $name:ident $options:expr => $body:expr => $result:pat) => {
        $(#[$attrs])*
        fn $name() {
            let result = verify_one_file(::std::stringify!($name), $body, &$options);
            let result_unit = result.as_ref().map(|_| ());
            #[allow(irrefutable_let_patterns)]
            if let $result = result_unit {
                if let Ok(err) = result {
                    assert_eq!(err.warnings.len(), 0);
                }
            } else {
                assert!(false, "Err(_) does not match $result");
            }

            // Run a second time with simplification off
            let mut opts = Vec::new();
            opts.extend_from_slice(&$options);
            opts.push("no-bv-simplify");
            let result = verify_one_file(::std::stringify!($name), $body, opts.as_slice());
            let result_unit = result.as_ref().map(|_| ());
            #[allow(irrefutable_let_patterns)]
            if let $result = result_unit {
                if let Ok(err) = result {
                    assert_eq!(err.warnings.len(), 0);
                }
            } else {
                assert!(false, "Err(_) does not match $result, with bit-vector simplification disabled");
            }
        }
    };
}

#[macro_export]
macro_rules! test_verify_one_bv_file {
    ($(#[$attrs:meta])* $name:ident $body:expr => $result:pat => $assertions:expr ) => {
        test_verify_one_bv_file_with_options!($(#[$attrs])* $name [] => $body => $result => $assertions);
    };
    ($(#[$attrs:meta])* $name:ident $body:expr => $result:pat) => {
        test_verify_one_bv_file_with_options!($(#[$attrs])* $name [] => $body => $result);
    };
}

pub fn relevant_error_span(err: &Vec<DiagnosticSpan>) -> &DiagnosticSpan {
    if let Some(e) = err.iter().find(|e| e.label == Some("at this exit".to_string())) {
        return e;
    } else if let Some(e) = err.iter().find(|e| e.label == Some("at this call-site".to_string())) {
        return e;
    } else if let Some(e) =
        err.iter().find(|e| e.label == Some("might not be allowed at this call-site".to_string()))
    {
        return e;
    } else if let Some(e) = err.iter().find(|e| {
        e.label == Some(vir::def::THIS_POST_FAILED.to_string()) && !e.text[0].text.contains("TRAIT")
    }) {
        return e;
    }
    err.iter().find(|e| e.label != Some(vir::def::THIS_PRE_FAILED.to_string())).expect("span")
}

/// Assert that one verification failure happened on source lines containing the string "FAILS".
pub fn assert_one_fails(err: TestErr) {
    assert_eq!(err.errors.len(), 1);
    assert!(
        relevant_error_span(&err.errors[0].spans)
            .text
            .iter()
            .find(|x| x.text.contains("FAILS"))
            .is_some()
    );
}

/// When this testcase has ONE verification failure,
/// assert that all spans are properly reported (All spans are respoinsible to the verification failure)
pub fn assert_expand_fails(err: TestErr, span_count: usize) {
    assert_fails(err.clone(), 1);

    assert_eq!(err.expand_errors_notes.len(), 1);
    let expand_errors_diag = &err.expand_errors_notes.last().unwrap();
    assert_eq!(expand_errors_diag.spans.len(), span_count);
    for c in 0..span_count {
        assert!(&expand_errors_diag.spans[c].text[0].text.contains("EXPAND-ERRORS"));
    }
}

/// Assert that `count` verification failures happened on source lines containin the string "FAILS".
pub fn assert_fails(err: TestErr, count: usize) {
    assert_eq!(err.errors.len(), count);
    for c in 0..count {
        assert!(
            relevant_error_span(&err.errors[c].spans)
                .text
                .iter()
                .find(|x| x.text.contains("FAILS"))
                .is_some()
        );
    }
}

pub fn assert_vir_warning_msg(err: TestErr, expected_msg: &str) {
    assert_eq!(err.errors.len(), 0);
    dbg!(&err.warnings);
    assert_eq!(err.warnings.len(), 2);
    assert!(err.warnings[0].code.is_none()); // thus likely a VIR error
    assert!(err.warnings[0].message.contains(expected_msg));
    assert!(err.warnings[1].message.contains("1 warning emitted"));
}

pub fn assert_vir_error_msg(err: TestErr, expected_msg: &str) {
    assert_eq!(err.errors.len(), 1);
    assert!(err.errors[0].code.is_none()); // thus likely a VIR error
    assert!(err.errors[0].message.contains(expected_msg));
}

pub fn assert_any_vir_error_msg(err: TestErr, expected_msg: &str) {
    assert!(err.errors.iter().all(|x| x.code.is_none())); // thus likely a VIR error
    assert!(err.errors.iter().any(|x| x.message.contains(expected_msg)));
}

pub fn assert_vir_error_msgs(err: TestErr, expected_msgs: &[&str]) {
    assert!(err.errors.len() == expected_msgs.len());
    assert!(err.errors.iter().all(|x| x.code.is_none())); // thus likely a VIR error
    for (error, expected_msg) in err.errors.iter().zip(expected_msgs.iter()) {
        assert!(error.message.contains(expected_msg));
    }
}

pub fn assert_custom_attr_error_msg(err: TestErr, expected_msg: &str) {
    assert!(
        err.errors.iter().any(|x| x.message.contains("custom attribute panicked")
            && x.rendered.contains(expected_msg))
    );
}

pub fn assert_help_error_msg(err: TestErr, expected_msg: &str) {
    assert!(err.errors.iter().any(|x| x.rendered.contains(expected_msg)));
}

pub fn assert_help_error_msgs(err: TestErr, expected_msgs: &[&str]) {
    assert!(
        expected_msgs
            .iter()
            .all(|expected_msg| err.errors.iter().any(|x| x.rendered.contains(expected_msg)))
    );
}

pub fn assert_rust_error_msg(err: TestErr, expected_msg: &str) {
    assert_eq!(err.errors.len(), 1);
    let error_re = regex::Regex::new(r"^E[0-9]{4}$").unwrap();
    // usually we can use the existence of an error code to tell if something is a
    // Rust error message, though some error messages don't come with error codes
    assert!(
        err.errors[0].code.as_ref().map(|x| error_re.is_match(&x.code)) == Some(true)
            || err.errors[0].message.contains("lifetime may not live long enough")
    ); // thus a Rust error
    assert!(err.errors[0].message.contains(expected_msg));
}

pub fn assert_rust_error_msg_skip_spec_msgs(mut err: TestErr, expected_msg: &str) {
    err.errors.retain(|e| !e.message.contains("(Verus spec"));
    assert_rust_error_msg(err, expected_msg)
}

pub fn assert_rust_error_msgs(err: TestErr, expected_msgs: &[&str]) {
    assert_eq!(err.errors.len(), expected_msgs.len());
    let error_re = regex::Regex::new(r"^E[0-9]{4}$").unwrap();
    // usually we can use the existence of an error code to tell if something is a
    // Rust error message, though some error messages don't come with error codes
    assert!(
        err.errors[0].code.as_ref().map(|x| error_re.is_match(&x.code)) == Some(true)
            || err.errors[0].message.contains("lifetime may not live long enough")
    ); // thus a Rust error
    for (error, expected_msg) in err.errors.iter().zip(expected_msgs.iter()) {
        assert!(error.message.contains(expected_msg));
    }
}

pub fn assert_rust_error_msg_all(err: TestErr, expected_msg: &str) {
    assert!(err.errors.len() >= 1);
    let error_re = regex::Regex::new(r"^E[0-9]{4}$").unwrap();
    for e in &err.errors {
        assert!(e.code.as_ref().map(|x| error_re.is_match(&x.code)) == Some(true)); // thus a Rust error
        assert!(e.message.contains(expected_msg));
    }
}

pub fn assert_rust_error_msg_any(err: TestErr, expected_msg: &str) {
    assert!(err.errors.len() >= 1);
    let error_re = regex::Regex::new(r"^E[0-9]{4}$").unwrap();
    let mut found = false;
    for e in &err.errors {
        assert!(e.code.as_ref().map(|x| error_re.is_match(&x.code)) == Some(true)); // thus a Rust error
        if e.message.contains(expected_msg) {
            found = true;
        }
    }
    assert!(found);
}

pub fn assert_error_msgs(err: TestErr, expected_msgs: &[&str]) {
    assert_eq!(err.errors.len(), expected_msgs.len());
    for (error, expected_msg) in err.errors.iter().zip(expected_msgs.iter()) {
        assert!(error.message.contains(expected_msg));
    }
}

pub fn assert_spans_contain(err: &Diagnostic, needle: &str) {
    assert!(
        err.spans
            .iter()
            .find(|s| s.label.is_some() && s.label.as_ref().unwrap().contains(needle))
            .is_some()
    );
}

pub fn assert_fails_bv(err: TestErr, fail32: bool, fail64: bool) {
    assert_eq!(err.errors.len(), (if fail32 { 1 } else { 0 }) + (if fail64 { 1 } else { 0 }));
    if fail32 {
        assert!(err.errors[0].message.contains("with arch-size set to 32 bits"));
    }
    if fail64 {
        let i = err.errors.len() - 1;
        assert!(err.errors[i].message.contains("with arch-size set to 64 bits"));
    }
}

pub fn assert_fails_bv_32bit(err: TestErr) {
    assert_fails_bv(err, true, false);
}

pub fn assert_fails_bv_64bit(err: TestErr) {
    assert_fails_bv(err, false, true);
}

pub fn assert_fails_bv_32bit_64bit(err: TestErr) {
    assert_fails_bv(err, true, true);
}

pub fn typ_inv_relevant_error_span(err: &Vec<DiagnosticSpan>) -> &DiagnosticSpan {
    err.iter().find(|e| e.label != Some("type invariant declared here".to_string())).expect("span")
}

pub fn assert_has_recommends_failure(err: TestErr) {
    assert!(err.errors.len() > 0);
    let mut found_rec_failure = false;
    for note in err.notes.iter() {
        if note.message.contains("recommendation not met") {
            found_rec_failure = true;
            break;
        }
    }
    assert!(found_rec_failure);
}

pub fn assert_fails_type_invariant_error(err: TestErr, count: usize) {
    assert_eq!(err.errors.len(), count);
    for c in 0..count {
        assert!(err.errors[c].message.contains("may fail to meet its declared type invariant"));
        assert!(
            typ_inv_relevant_error_span(&err.errors[c].spans)
                .text
                .iter()
                .find(|x| x.text.contains("FAILS"))
                .is_some()
        );
    }
}
