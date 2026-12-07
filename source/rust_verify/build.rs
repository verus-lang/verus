use std::process::Command;

use cargo_verus_toolchains::versions::{get_git_head_paths, get_verus_version};

fn main() {
    let (version, sha) =
        match (std::env::var("VARGO_BUILD_VERSION"), std::env::var("VARGO_BUILD_SHA")) {
            (Ok(version), Ok(sha)) => (version, sha),
            (version, sha) => {
                let (default_version, default_sha) = get_verus_version(true).expect("version info");
                (version.unwrap_or(default_version), sha.unwrap_or(default_sha))
            }
        };

    let profile = std::env::var("VARGO_BUILD_PROFILE")
        .unwrap_or_else(|_| std::env::var("PROFILE").expect("build profile"));
    let toolchain = std::env::var("VARGO_TOOLCHAIN").unwrap_or_else(|_| {
        run_command(&["rustup", "show", "active-toolchain"]).expect("active toolchain")
    });

    for path in get_git_head_paths().unwrap_or_default() {
        println!("cargo::rerun-if-changed={}", path.display());
    }
    println!("cargo::rerun-if-env-changed=VARGO_BUILD_PROFILE");
    println!("cargo::rerun-if-env-changed=VARGO_BUILD_VERSION");
    println!("cargo::rerun-if-env-changed=VARGO_BUILD_SHA");
    println!("cargo::rerun-if-env-changed=VARGO_TOOLCHAIN");

    println!("cargo::rustc-env=VARGO_BUILD_PROFILE={profile}");
    println!("cargo::rustc-env=VARGO_BUILD_VERSION={version}");
    println!("cargo::rustc-env=VARGO_BUILD_SHA={sha}");
    println!("cargo::rustc-env=VARGO_TOOLCHAIN={toolchain}");
}

fn run_command(program_and_args: &[&str]) -> Option<String> {
    let output = Command::new(program_and_args[0]).args(&program_and_args[1..]).output().ok()?;
    output.status.success().then(|| String::from_utf8_lossy(&output.stdout).trim().to_owned())
}
