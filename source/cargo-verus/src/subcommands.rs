use std::collections::{BTreeMap as Map, BTreeSet as Set};
use std::env;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};

use anyhow::{Context, Result, anyhow, bail};
use cargo_metadata::{Metadata, PackageId};
use clap::ValueEnum;
use colored::Colorize;
use sha2::{Digest, Sha256};
use walkdir::WalkDir;

use crate::cli::{CargoOptions, FmtCommand, NewCommand, VerifyCommand, VerusArgFwdSelector};
use crate::metadata::{MetadataIndex, VerusMetadata, fetch_metadata, make_package_id};
use crate::toolchains::{self, TOOLCHAINS, is_matching_known_and_used};
use crate::vstd_build::{VstdBuild, build_vstd};

pub const CARGO_DEFAULT_LIB_METADATA: &str = "__CARGO_DEFAULT_LIB_METADATA";
pub const CARGO_UNSTABLE_CHECKSUM_FRESHNESS: &str = "CARGO_UNSTABLE_CHECKSUM_FRESHNESS";

pub const RUSTC_WRAPPER: &str = "RUSTC_WRAPPER";
pub const RUSTC_BOOTSTRAP: &str = "RUSTC_BOOTSTRAP";

pub const VERUS_DRIVER_ARGS: &str = " __VERUS_DRIVER_ARGS__";
pub const VERUS_DRIVER_ARGS_FOR: &str = " __VERUS_DRIVER_ARGS_FOR_";
pub const VERUS_DRIVER_ARGS_SEP: &str = "__VERUS_DRIVER_ARGS_SEP__";
pub const VERUS_DRIVER_IS_BUILTIN: &str = " __VERUS_DRIVER_IS_BUILTIN_";
pub const VERUS_DRIVER_IS_BUILTIN_MACROS: &str = " __VERUS_DRIVER_IS_BUILTIN_MACROS_";
pub const VERUS_DRIVER_TRUST_MANIFEST_DIR: &str = "__VERUS_DRIVER_TRUST_MANIFEST_DIR_";
pub const VERUS_DRIVER_TRUST_MANIFEST_TARGETS: &str = "__VERUS_DRIVER_TRUST_MANIFEST_TARGETS_";
pub const VERUS_DRIVER_VERIFY: &str = "__VERUS_DRIVER_VERIFY_";
pub const VERUS_DRIVER_VIA_CARGO: &str = "__VERUS_DRIVER_VIA_CARGO__";

pub struct NewCreationPlan {
    pub current_dir: PathBuf,
    pub name: String,
    pub is_bin: bool,
    pub vstd_dependency: String,
}

/// Plan the creation of a project with `cargo verus new`.
pub fn plan_new_project(current_dir: PathBuf, command: NewCommand) -> Result<NewCreationPlan> {
    let verus_version = match command.override_verus_version {
        Some(version) => version,
        None => get_verus_driver_version()?,
    };
    let vstd_source_dir = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("cargo-verus manifest directory should have a parent")
        .join("vstd");
    let vstd_dependency = toolchains::infer_vstd_dependency(&verus_version, &vstd_source_dir)?;
    let (name, is_bin) = match (command.project_kind.bin, command.project_kind.lib) {
        (Some(name), None) => (name, true),
        (None, Some(name)) => (name, false),
        _ => unreachable!("clap enforces exactly one of --bin/--lib"),
    };

    Ok(NewCreationPlan { current_dir, name, is_bin, vstd_dependency })
}

pub fn create_new_project(creation_plan: &NewCreationPlan) -> Result<ExitCode> {
    let NewCreationPlan { current_dir, name, is_bin, vstd_dependency } = creation_plan;

    let (src_rs, src_rs_data) = if *is_bin {
        (
            "main.rs",
            r#"
use vstd::prelude::*;

verus! {

fn main() {
    assert(1 == 0 + 1);
}

} // verus!
"#,
        )
    } else {
        (
            "lib.rs",
            r#"
use vstd::prelude::*;

verus! {

fn foo() {
    assert(1 == 0 + 1);
}

} // verus!
"#,
        )
    };

    let gitignore_data = "/target";
    let cargo_toml_data = format!(
        r#"
[package]
name = "{name}"
version = "0.1.0"
edition = "2021"

[dependencies]
vstd = {vstd_dependency}

[package.metadata.verus]
verify = true

[lints.rust]
# Verus supports ghost code, code that is used for proofs but erased during compilation.
# This means that ghost items that are imported via `use` will not exist during a normal
# `cargo build`, leading to compilation errors. These errors can be prevented by guarding the
# use statements with the feature flag `verus_only`, which Verus turns on during
# verification.
#
# WARNING: this flag should only be used on import statements and setting config attributes,
# see the documentation (https://verus-lang.github.io/verus/guide/erasure.html) for more details.
#
# This lint suppression prevents cargo from complaining about the
# `verus_only` feature flag being undeclared.
unexpected_cfgs = {{ level = "warn", check-cfg = [
  'cfg(verus_only)',
] }}"#
    );

    let project_dir = current_dir.join(name);
    if project_dir.exists() {
        bail!("Directory `{}` already exists", name);
    }

    std::fs::create_dir(&project_dir)?;
    std::fs::create_dir(project_dir.join("src"))?;
    std::fs::write(project_dir.join(".gitignore"), gitignore_data.trim_start())?;
    std::fs::write(project_dir.join("Cargo.toml"), cargo_toml_data.trim_start())?;
    std::fs::write(project_dir.join("src").join(src_rs), src_rs_data.trim_start())?;
    let git_init = Command::new("git")
        .current_dir(project_dir)
        .arg("init")
        .stdout(std::process::Stdio::null())
        .status()?;
    assert!(git_init.success());

    println!("Created new Verus project at {name}");

    Ok(ExitCode::SUCCESS)
}

pub struct FormattingPlan {
    pub is_check: bool,
    pub cargo_targets: Vec<PathBuf>,
    pub verus_targets: Vec<PathBuf>,
    pub verusfmt_args: Vec<String>,
}

/// Plan formatting Verus and Rust packages based on `cargo metadata`.
pub fn plan_formatting(current_dir: PathBuf, command: FmtCommand) -> Result<FormattingPlan> {
    let metadata_args = if let Some(manifest_path) = &command.manifest.manifest_path {
        vec!["--manifest-path".to_owned(), manifest_path.to_string_lossy().into_owned()]
    } else {
        vec![]
    };
    let metadata = fetch_metadata(metadata_args, current_dir)?;
    let metadata_index = MetadataIndex::new(&metadata)?;
    let mut workspace = clap_cargo::Workspace::default();
    workspace.package = command.package;
    workspace.all = command.all;
    let (included_packages, _) = workspace.partition_packages(&metadata);

    let mut cargo_targets = Vec::new();
    let mut verus_targets = Vec::new();
    for package in included_packages {
        let manifest_path = package.manifest_path.clone().into_std_path_buf();
        if let Some(metadata) = &metadata_index.get(&package.id).verus_metadata
            && !metadata.fmt_as_rust
        {
            verus_targets.push(manifest_path);
        } else {
            cargo_targets.push(manifest_path);
        }
    }
    cargo_targets.sort();
    verus_targets.sort();

    if command.verbosity > 0 {
        println!("Packages to format using `cargo fmt`:");
        for manifest_path in &cargo_targets {
            println!("  {}", manifest_path.display());
        }
        println!("Packages to format using `verusfmt`:");
        for manifest_path in &verus_targets {
            println!("  {}", manifest_path.display());
        }
    }

    Ok(FormattingPlan {
        is_check: command.check,
        cargo_targets,
        verus_targets,
        verusfmt_args: command.verusfmt_args,
    })
}

pub fn run_formatting(plan: &FormattingPlan) -> Result<ExitCode> {
    for manifest_path in &plan.cargo_targets {
        let mut command = Command::new(env::var("CARGO").unwrap_or("cargo".into()));
        command.args(["fmt", "--manifest-path"]).arg(manifest_path);
        if plan.is_check {
            command.arg("--check");
        }
        let exit_status = command
            .spawn()
            .context("Failed to spawn `cargo fmt`")?
            .wait()
            .context("Failed to wait for `cargo fmt`")?;

        if let Some(exit_code) = formatting_exit_code(exit_status)? {
            return Ok(exit_code);
        }
    }

    let verusfmt = env::var("VERUSFMT").unwrap_or_else(|_| "verusfmt".to_owned());
    for manifest_path in &plan.verus_targets {
        let package_root = manifest_path.parent().context(format!(
            "package manifest `{}` has no parent directory",
            manifest_path.display()
        ))?;
        let mut target_paths = WalkDir::new(package_root)
            .follow_links(true)
            .into_iter()
            .filter_map(|entry| match entry {
                Ok(entry)
                    if entry.file_type().is_file()
                        && entry.path().extension().is_some_and(|extension| extension == "rs") =>
                {
                    Some(Ok(entry.into_path()))
                }
                Ok(_) => None,
                Err(error) => Some(Err(error.into())),
            })
            .collect::<Result<Vec<_>>>()?;
        target_paths.sort();

        let mut command = Command::new(&verusfmt);
        if plan.is_check {
            command.arg("--check");
        }
        let exit_status = command
            .args(&plan.verusfmt_args)
            .args(target_paths)
            .spawn()
            .context("Failed to spawn `verusfmt`")?
            .wait()
            .context("Failed to wait for `verusfmt`")?;

        if let Some(exit_code) = formatting_exit_code(exit_status)? {
            return Ok(exit_code);
        }
    }

    Ok(ExitCode::SUCCESS)
}

fn formatting_exit_code(exit_status: std::process::ExitStatus) -> Result<Option<ExitCode>> {
    match exit_status.code() {
        Some(0) => Ok(None),
        Some(code) => u8::try_from(code)
            .map(ExitCode::from)
            .map(Some)
            .map_err(|_| anyhow!("Formatting command terminated with an odd exit code: {code}")),
        None => bail!("Formatting command was terminated by a signal: {exit_status}"),
    }
}

pub fn list_toolchains() -> Result<ExitCode> {
    let stdout = std::io::stdout();
    let mut out = stdout.lock();
    for toolchain in TOOLCHAINS.iter() {
        writeln!(&mut out, "verus = {:?}", toolchain.verus)?;
        writeln!(&mut out, "vstd = {}", toolchain.vstd)?;
        writeln!(&mut out, "z3 = {:?}", toolchain.z3)?;
        writeln!(&mut out)?;
    }
    Ok(ExitCode::SUCCESS)
}

pub struct VerusConfig {
    pub current_dir: PathBuf,
    pub subcommand: &'static str,
    pub options: VerifyCommand,
    pub compile_primary: bool,
    pub verify_deps: bool,
    pub warn_if_nothing_verified: bool,
}

pub fn plan_cargo_run(cfg: VerusConfig) -> Result<CargoRunPlan> {
    let fwd_verus_args_to = cfg.options.fwd_verus_args_to.expect("fwd_verus_args_to must be set");
    let trust_manifest_dir = cfg.options.emit_trust_manifests.as_ref().map(|directory| {
        if directory.is_absolute() { directory.clone() } else { cfg.current_dir.join(directory) }
    });

    //////////////////////////////////////////////////
    // Phase 1: fetch metadata via `cargo metadata` //
    //////////////////////////////////////////////////
    let metadata_args = {
        let for_cargo_metadata = true;
        make_cargo_args(&cfg.options.cargo_opts, for_cargo_metadata, cfg.options.verbosity)
    };
    let metadata = fetch_metadata(metadata_args, cfg.current_dir.clone())?;
    let metadata_index = MetadataIndex::new(&metadata)?;

    let (included_packages, _excluded_packages) =
        cfg.options.cargo_opts.workspace.partition_packages(&metadata);

    let root_packages: Set<PackageId> =
        included_packages.iter().map(|package| package.id.clone()).collect();
    let all_packages = metadata_index.get_transitive_closure(root_packages.clone());
    let dep_packages: Set<PackageId> = all_packages.difference(&root_packages).cloned().collect();

    let build_only_vstd = if cfg.subcommand == "build"
        && root_packages.len() == 1
        && let Some(vstd_id) = root_packages
            .iter()
            .find(|package_id| {
                metadata_index
                    .get(package_id)
                    .verus_metadata
                    .as_ref()
                    .is_some_and(|metadata| metadata.is_vstd)
            })
            .cloned()
    {
        // When the only primary package to build is `vstd`, special treatment of resulting artifacts is needed.
        let vstd_metadata = metadata_index.get(&vstd_id);
        let deps: Map<String, PackageId> =
            vstd_metadata.deps.values().map(|node| (node.name.clone(), node.pkg.clone())).collect();

        Some(VstdBuild { vstd_id, deps })
    } else {
        None
    };

    let packages_to_process = &all_packages;

    let packages_to_verify = if cfg.verify_deps {
        if cfg.options.verify_trusted {
            &all_packages
        } else {
            // Remove `trusted_crates` from the set of packages to verify.
            let resolution_metadata = fetch_trust_resolution_metadata(&cfg, &metadata_index)?;
            let trusted_packages = metadata_index.get_trusted(
                Some(resolution_metadata.as_ref().unwrap_or(&metadata)),
                &root_packages,
                &all_packages,
            )?;
            &all_packages.difference(&trusted_packages).cloned().collect()
        }
    } else {
        &root_packages
    };

    let fwd_verus_args_packages = match fwd_verus_args_to {
        VerusArgFwdSelector::All => &all_packages,
        VerusArgFwdSelector::Roots => &root_packages,
        VerusArgFwdSelector::Deps => &dep_packages,
    };

    let verus_version = match &cfg.options.override_verus_version {
        Some(version) => version.clone(),
        None => get_verus_driver_version()?,
    };

    if cfg.options.check_toolchain {
        if cfg.options.verbosity > 0 {
            println!("Checking toolchain components...");
        }

        let vstd_metadata = metadata_index.collect_vstd_metadata(packages_to_verify);

        if cfg.options.verbosity > 0 {
            println!("verus version: {verus_version:?}");
            println!("`vstd` instances:");
            for vstd in &vstd_metadata {
                println!("version = {:?}", vstd.version.to_string());
                println!("source = {:?}", vstd.source);
                println!();
            }
        }

        for used_vstd in &vstd_metadata {
            let is_compatible = toolchains::find_toolchain(&verus_version)
                .is_some_and(|toolchain| is_matching_known_and_used(&toolchain.vstd, used_vstd));
            if !is_compatible {
                bail!(
                    "Components are incompatible:\n\
                    * verus = {verus_version}\n\
                    * vstd = {used_vstd:?}\n"
                );
            }
        }
    }

    /////////////////////////////////////////////////////////
    // Phase 2: plan to run Verus via `cargo {subcommand}` //
    /////////////////////////////////////////////////////////

    let cargo_args = {
        let mut options = cfg.options.cargo_opts;
        if !cfg.verify_deps {
            // Ensure that partially verified artifacts are separated from complete results
            let target_dir =
                options.target_dir.unwrap_or(metadata.target_directory.clone().into_std_path_buf());
            options.target_dir = Some(target_dir.join("verus-partial"));
        }

        let for_cargo_metadata = false;
        make_cargo_args(&options, for_cargo_metadata, cfg.options.verbosity)
    };

    let mut common_verus_driver_args: Vec<String> =
        vec!["--VIA-CARGO".to_owned(), "compile-when-not-primary-package".to_owned()];

    if cfg.compile_primary {
        common_verus_driver_args.extend_from_slice(&[
            "--VIA-CARGO".to_owned(),
            "compile-when-primary-package".to_owned(),
        ]);
    }
    if cfg.options.verbosity >= 2 {
        common_verus_driver_args.push("-v".to_owned());
        eprintln!("verbosity level >= 2; forwarding 1 `-v` to Verus");
    } else if cfg.options.verbosity > 0 {
        eprintln!("verbosity level = 1; keeping Verus non-verbose");
    }

    let building_only_vstd = build_only_vstd.is_some();

    let plan = make_cargo_plan(
        cfg.current_dir,
        &verus_version,
        build_only_vstd,
        trust_manifest_dir.clone(),
        cfg.subcommand,
        cargo_args,
        common_verus_driver_args,
        &metadata_index,
        packages_to_process,
        packages_to_verify,
        &cfg.options.verus_args,
        fwd_verus_args_packages,
    )?;

    if cfg.options.verbosity > 0 {
        let command = plan.to_command();
        eprintln!(
            "forwarding Verus args to crates: <{}>",
            fwd_verus_args_to.to_possible_value().expect("arg value").get_name(),
        );
        eprintln!("running cargo command:\n{command:?}");
    }

    if !building_only_vstd && cfg.warn_if_nothing_verified && !plan.verified_something {
        eprint!(
            "{}",
            "\
WARNING: You asked for verification, but cargo did not find any crates that opted into verification.
         If this is unexpected, try adding this entry to your Cargo.toml file:
            [package.metadata.verus]
            verify = true
"
            .red(),
        );
    }

    Ok(plan)
}

/// Fetch the metadata used to match `trusted_crates` entries to packages: the same workspace with
/// all features enabled (see `MetadataIndex::get_trusted`). Returns `None` if `metadata` can be
/// used instead, because there are no entries or all features are already enabled.
fn fetch_trust_resolution_metadata(
    cfg: &VerusConfig,
    metadata_index: &MetadataIndex,
) -> Result<Option<Metadata>> {
    if metadata_index.trusted_crates_policy()?.is_empty()
        || cfg.options.cargo_opts.features.all_features
    {
        return Ok(None);
    }
    let mut opts = cfg.options.cargo_opts.clone();
    opts.features.all_features = true;
    opts.features.no_default_features = false;
    opts.features.features.clear();
    let args = make_cargo_args(&opts, true, cfg.options.verbosity);
    match fetch_metadata(args, cfg.current_dir.clone()) {
        Ok(all_features_metadata) => Ok(Some(all_features_metadata)),
        Err(err) => {
            eprintln!(
                "warning: `cargo metadata --all-features` failed ({err}); matching \
                 `trusted_crates` entries against the dependency graph of the current feature \
                 selection only. A plain name may then select a different package than it would \
                 with other features; use `name@version` entries to avoid this."
            );
            Ok(None)
        }
    }
}

fn make_cargo_args(opts: &CargoOptions, for_cargo_metadata: bool, verbosity: u8) -> Vec<String> {
    let mut args = vec![];

    for _ in 1..verbosity {
        args.push("-v".to_owned());
    }
    if verbosity > 0 {
        eprintln!(
            "verbosity level = {verbosity}; forwarding {} `-v` arg(s) to Cargo",
            verbosity - 1,
        );
    }

    if opts.frozen {
        args.push("--frozen".to_owned());
    }

    if opts.locked {
        args.push("--locked".to_owned());
    }

    if opts.offline {
        args.push("--offline".to_owned());
    }

    for cfg in &opts.config {
        args.push("--config".to_owned());
        args.push(cfg.clone());
    }

    for flag in &opts.unstable_flags {
        args.push("-Z".to_owned());
        args.push(flag.clone());
    }

    if let Some(path) = &opts.manifest.manifest_path {
        args.push("--manifest-path".to_owned());
        args.push(path.to_string_lossy().into_owned());
    }

    if opts.features.all_features {
        args.push("--all-features".to_owned());
    }

    if opts.features.no_default_features {
        args.push("--no-default-features".to_owned());
    }

    if !opts.features.features.is_empty() {
        args.push("--features".to_owned());
        args.push(opts.features.features.join(" "));
    }

    if !for_cargo_metadata {
        if opts.release {
            args.push("--release".to_owned());
        }

        if let Some(path) = &opts.target_dir {
            args.push("--target-dir".to_owned());
            args.push(path.to_string_lossy().into_owned());
        }

        for pkg in &opts.workspace.package {
            args.push("--package".to_owned());
            args.push(pkg.clone());
        }

        if opts.workspace.workspace {
            args.push("--workspace".to_owned());
        }

        if opts.workspace.all {
            args.push("--all".to_owned());
        }

        for exclude in &opts.workspace.exclude {
            args.push("--exclude".to_owned());
            args.push(exclude.clone());
        }

        args.extend(opts.cargo_args.iter().cloned());
    }

    args
}

#[derive(Clone, Debug)]
pub struct CargoRunPlan {
    pub current_dir: PathBuf,
    pub build_only_vstd: Option<VstdBuild>,
    pub trust_manifest_dir: Option<PathBuf>,
    pub args: Vec<String>,
    pub env: Map<String, String>,
    pub verified_something: bool,
}

impl CargoRunPlan {
    fn to_command(&self) -> Command {
        let mut command = Command::new(env::var("CARGO").unwrap_or("cargo".into()));
        command.current_dir(&self.current_dir);
        command.args(&self.args);
        for (key, value) in &self.env {
            command.env(key, value);
        }
        command
    }
}

// Cargo does not include wrapper-only arguments in its freshness calculation. Give each trust
// manifest directory its own artifact namespace so a manifest run cannot reuse ordinary
// verification artifacts or artifacts generated for another output directory.
fn cargo_default_lib_metadata(verus_version: &str, trust_manifest_dir: Option<&Path>) -> String {
    let Some(directory) = trust_manifest_dir else {
        return format!("verus-{verus_version}");
    };

    let mut hasher = Sha256::new();
    hasher.update(directory.as_os_str().as_encoded_bytes());
    let directory_hash = hex::encode(hasher.finalize());
    format!("verus-{verus_version}-trust-{}", &directory_hash[..12])
}

/// Describe a package's targets for the driver, one `<kind>\t<source path>` per line, so that it can
/// tell which target a rustc invocation compiles (in particular, which target a `--test` build
/// tests) when naming trust manifests.
fn trust_manifest_targets(package: &cargo_metadata::Package) -> String {
    package
        .targets
        .iter()
        .filter(|target| !target.is_custom_build())
        .map(|target| {
            let kind = if target.is_proc_macro() {
                "proc-macro".to_owned()
            } else if target.is_lib()
                || target.is_rlib()
                || target.is_dylib()
                || target.is_cdylib()
                || target.is_staticlib()
            {
                "lib".to_owned()
            } else {
                target.kind.first().map_or_else(|| "lib".to_owned(), |kind| kind.to_string())
            };
            format!("{kind}\t{}", target.src_path)
        })
        .collect::<Vec<_>>()
        .join("\n")
}

fn make_cargo_plan(
    current_dir: PathBuf,
    verus_version: &str,
    build_only_vstd: Option<VstdBuild>,
    trust_manifest_dir: Option<PathBuf>,
    subcommand: &'static str,
    mut cargo_args: Vec<String>,
    common_verus_driver_args: Vec<String>,
    metadata_index: &MetadataIndex,
    packages_to_process: &Set<PackageId>,
    packages_to_verify: &Set<PackageId>,
    // Args forwarded to Verus
    fwd_verus_args: &[String],
    // Packages to receive forwarded Verus args
    fwd_verus_args_packages: &Set<PackageId>,
) -> Result<CargoRunPlan> {
    let mut env_overrides = Map::new();
    env_overrides
        .insert(RUSTC_WRAPPER.to_owned(), get_verus_driver_path().to_string_lossy().into_owned());
    env_overrides.insert(VERUS_DRIVER_VIA_CARGO.to_owned(), "1".to_owned());
    // See https://github.com/rust-lang/cargo/blob/94aa7fb1321545bbe922a87cb11f5f4559e3be63/src/cargo/core/compiler/fingerprint/mod.rs#L71
    env_overrides.insert(
        CARGO_DEFAULT_LIB_METADATA.to_owned(),
        cargo_default_lib_metadata(verus_version, trust_manifest_dir.as_deref()),
    );
    env_overrides.insert(CARGO_UNSTABLE_CHECKSUM_FRESHNESS.to_owned(), "true".to_owned());
    env_overrides.insert(RUSTC_BOOTSTRAP.to_owned(), "1".to_owned());

    let common_verus_driver_args = pack_verus_driver_args_for_env(common_verus_driver_args.iter());

    if !common_verus_driver_args.is_empty() {
        env_overrides.insert(VERUS_DRIVER_ARGS.to_owned(), common_verus_driver_args);
    }

    let mut verified_something = false;
    for pkg_id in packages_to_process {
        let no_verify = !packages_to_verify.contains(&pkg_id);
        let receives_fwd_verus_args = fwd_verus_args_packages.contains(&pkg_id);

        let entry = metadata_index.get(pkg_id);
        let package = entry.package;

        let package_id =
            make_package_id(&package.name, package.version.to_string(), &package.manifest_path);

        let default_verus_metadata = VerusMetadata::default();
        let verus_metadata = entry.verus_metadata.as_ref().unwrap_or(&default_verus_metadata);

        // The is_builtin, is_builtin_macro, and verify fields are passed as env vars as they
        // are relevant for crates which are skipped by Verus. In such cases, the driver avoids
        // depending on __VERUS_DRIVER_ARGS__ to prevent unecessary rebuilds when its value
        // changes.

        if verus_metadata.is_builtin {
            env_overrides.insert(format!("{VERUS_DRIVER_IS_BUILTIN}{package_id}"), "1".to_owned());
        }

        if verus_metadata.is_builtin_macros {
            env_overrides
                .insert(format!("{VERUS_DRIVER_IS_BUILTIN_MACROS}{package_id}"), "1".to_owned());
        }

        if verus_metadata.verify {
            // Any project using Verus may pull in vstd, which has a Cargo.toml file verify=true
            if !verus_metadata.is_vstd && !no_verify {
                verified_something = true;
            }
            env_overrides.insert(format!("{VERUS_DRIVER_VERIFY}{package_id}"), "1".to_owned());

            // vstd and core are built with `--is-vstd`/`--is-core`, which `--no-cheating` rejects
            if !no_verify
                && !verus_metadata.is_vstd
                && !verus_metadata.is_core
                && let Some(trust_manifest_dir) = &trust_manifest_dir
            {
                let package_dir = trust_manifest_dir.join(&package_id);
                env_overrides.insert(
                    format!("{VERUS_DRIVER_TRUST_MANIFEST_DIR}{package_id}"),
                    package_dir.to_string_lossy().into_owned(),
                );
                env_overrides.insert(
                    format!("{VERUS_DRIVER_TRUST_MANIFEST_TARGETS}{package_id}"),
                    trust_manifest_targets(package),
                );
            }

            let mut verus_driver_args_for_package = vec![];

            if verus_metadata.is_core {
                verus_driver_args_for_package.push("--is-core".to_owned());
            }

            if verus_metadata.is_vstd {
                verus_driver_args_for_package.push("--is-vstd".to_owned());
            }

            if verus_metadata.no_vstd {
                verus_driver_args_for_package.push("--no-vstd".to_owned());
            }

            if no_verify {
                verus_driver_args_for_package.push("--no-verify".to_owned());
            }

            for import_name in metadata_index.transitive_verified_import_names(pkg_id) {
                verus_driver_args_for_package.extend_from_slice(&[
                    "--VIA-CARGO".to_owned(),
                    format!("import-dep-if-present={import_name}"),
                ]);
            }

            // If the package has a lib target *and* a non-lib target, like a test or example,
            // add the lib as a dependency so the auxiliary target can see it. This adds the lib
            // as a dep to itself, but it will not be present in the externs, so will be ignored.
            if let Some(lib_target) = package.targets.iter().find(|t| t.is_lib()) {
                if package.targets.iter().any(|t| !t.is_lib()) {
                    verus_driver_args_for_package.extend_from_slice(&[
                        "--VIA-CARGO".to_owned(),
                        format!("import-dep-if-present={}", lib_target.name),
                    ])
                }
            }

            if receives_fwd_verus_args {
                verus_driver_args_for_package.extend(fwd_verus_args.iter().cloned());
            }

            if !verus_driver_args_for_package.is_empty() {
                env_overrides.insert(
                    format!("{VERUS_DRIVER_ARGS_FOR}{package_id}"),
                    pack_verus_driver_args_for_env(verus_driver_args_for_package.iter()),
                );
            }
        }
    }

    let mut args = vec![subcommand.to_owned()];
    args.append(&mut cargo_args);

    Ok(CargoRunPlan {
        current_dir,
        build_only_vstd,
        trust_manifest_dir,
        args,
        env: env_overrides,
        verified_something,
    })
}

pub fn run_cargo(plan: &CargoRunPlan) -> Result<ExitCode> {
    if let Some(directory) = &plan.trust_manifest_dir {
        std::fs::create_dir_all(directory).with_context(|| {
            format!("failed to create trust manifest directory {}", directory.display())
        })?;
    }

    // TODO: use the "+ ... toolchain" argument?
    let mut command = plan.to_command();

    if let Some(vstd_build) = &plan.build_only_vstd {
        return build_vstd(vstd_build, command);
    }

    let exit_status = command
        .spawn()
        .context("Failed to spawn cargo")?
        .wait()
        .context("Failed to wait for cargo")?;

    match exit_status.code() {
        Some(code) => u8::try_from(code)
            .map(From::from)
            .map_err(|_| anyhow!("Command {command:?} terminated with an odd exit code: {code}")),
        None => bail!("Command {command:?} was terminated by a signal: {exit_status}"),
    }
}

fn pack_verus_driver_args_for_env(args: impl Iterator<Item = impl AsRef<str>>) -> String {
    args.flat_map(|arg| [VERUS_DRIVER_ARGS_SEP.to_owned(), arg.as_ref().to_owned()]).collect()
}

fn get_verus_driver_path() -> PathBuf {
    let mut path =
        env::current_exe().expect("current executable path invalid").with_file_name("verus");

    if cfg!(windows) {
        path.set_extension("exe");
    }

    path
}

/// Run `verus --version` and capture its output.
fn get_verus_driver_version() -> Result<String> {
    let command = get_verus_driver_path();
    let output = Command::new(&command)
        .arg("--version")
        .output()
        .context(format!("running `{} --version`", command.display()))?;

    if !output.status.success() {
        bail!(
            "`{} --version` failed with status {}.\n\
            stdout:\n{}\n\
            stderr:\n{}",
            command.display(),
            output.status,
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr),
        );
    }

    let stdout = String::from_utf8(output.stdout)
        .context(format!("`{} --version` produced non-UTF-8 stdout", command.display()))?;

    stdout.lines().find_map(|line| line.strip_prefix("  Version: ").map(ToOwned::to_owned)).context(
        format!("Failed to parse version from `{}` output:\n{}", command.display(), stdout),
    )
}
