use std::collections::BTreeMap;
use std::fs;
use std::path::Path;

use crate::subcommands::CargoRunPlan;

pub use crate::subcommands::{
    CARGO_DEFAULT_LIB_METADATA, CARGO_UNSTABLE_CHECKSUM_FRESHNESS, RUSTC_BOOTSTRAP, RUSTC_WRAPPER,
    VERUS_DRIVER_ARGS, VERUS_DRIVER_ARGS_FOR, VERUS_DRIVER_ARGS_SEP, VERUS_DRIVER_IS_BUILTIN,
    VERUS_DRIVER_IS_BUILTIN_MACROS, VERUS_DRIVER_TRUST_MANIFEST_DIR,
    VERUS_DRIVER_TRUST_MANIFEST_TARGETS, VERUS_DRIVER_VERIFY, VERUS_DRIVER_VIA_CARGO,
};

pub struct MockWorkspace {
    members: Vec<MockPackage>,
    /// Packages placed in the given subdirectory but excluded from the workspace.
    non_members: Vec<(String, MockPackage)>,
    trusted_crates: Option<Vec<String>>,
}

pub struct MockPackage {
    name: String,
    version: String,
    aliases: Vec<String>,
    has_lib: bool,
    bin_names: Vec<String>,
    example_names: Vec<String>,
    deps: Vec<(DepKind, Option<String>, MockDep)>,
    features: Vec<String>,
    verus_verify: Option<bool>,
    trusted_crates: Vec<String>,
    verus_fmt_as_rust: Option<bool>,
    is_vstd: bool,
}

#[derive(Clone)]
pub struct MockDep {
    alias: Option<String>,
    package: String,
    version: Option<String>,
    source: DepSource,
    optional: bool,
}

#[derive(Clone)]
enum DepSource {
    Registry,
    Git { url: String, commit: GitCommit },
    Path(String),
    Workspace,
}

#[derive(Clone)]
enum GitCommit {
    Latest,
    Rev(String),
    Tag(String),
    Branch(String),
}

impl MockDep {
    pub fn registry(package: &str, version: &str) -> Self {
        Self {
            alias: None,
            package: package.to_owned(),
            version: Some(version.to_owned()),
            optional: false,
            source: DepSource::Registry,
        }
    }

    pub fn path(package: &str, path: &str) -> Self {
        Self {
            alias: None,
            package: package.to_owned(),
            version: None,
            optional: false,
            source: DepSource::Path(path.to_owned()),
        }
    }

    pub fn git(package: &str, url: &str) -> Self {
        Self {
            alias: None,
            package: package.to_owned(),
            version: None,
            optional: false,
            source: DepSource::Git { url: url.to_owned(), commit: GitCommit::Latest },
        }
    }

    pub fn git_rev(package: &str, url: &str, rev: &str) -> Self {
        Self {
            alias: None,
            package: package.to_owned(),
            version: None,
            optional: false,
            source: DepSource::Git { url: url.to_owned(), commit: GitCommit::Rev(rev.to_owned()) },
        }
    }

    pub fn git_tag(package: &str, url: &str, tag: &str) -> Self {
        Self {
            alias: None,
            package: package.to_owned(),
            version: None,
            optional: false,
            source: DepSource::Git { url: url.to_owned(), commit: GitCommit::Tag(tag.to_owned()) },
        }
    }

    pub fn git_branch(package: &str, url: &str, branch: &str) -> Self {
        Self {
            alias: None,
            package: package.to_owned(),
            version: None,
            optional: false,
            source: DepSource::Git {
                url: url.to_owned(),
                commit: GitCommit::Branch(branch.to_owned()),
            },
        }
    }

    pub fn workspace(package: &str) -> Self {
        Self {
            alias: None,
            package: package.to_owned(),
            version: None,
            optional: false,
            source: DepSource::Workspace,
        }
    }

    pub fn optional(mut self) -> Self {
        self.optional = true;
        self
    }

    pub fn alias(mut self, alias: &str) -> Self {
        self.alias = Some(alias.to_owned());
        self
    }

    pub fn version(mut self, version: &str) -> Self {
        self.version = Some(version.to_owned());
        self
    }
}

#[derive(Clone, Copy)]
enum DepKind {
    Normal,
    Build,
    Dev,
}

impl MockWorkspace {
    pub fn new() -> Self {
        MockWorkspace { members: vec![], non_members: vec![], trusted_crates: None }
    }

    /// Add a package in subdirectory `dir` that is excluded from the workspace, so that it can be
    /// reached only as a path dependency (e.g. `MockDep::path(name, "../dir")`).
    pub fn non_member(mut self, dir: &str, package: MockPackage) -> Self {
        self.non_members.push((dir.to_owned(), package));
        self
    }

    /// Set `trusted_crates` in `[workspace.metadata.verus]`.
    pub fn trusted_crates(mut self, names: impl IntoIterator<Item = impl AsRef<str>>) -> Self {
        self.trusted_crates
            .get_or_insert_with(Vec::new)
            .extend(names.into_iter().map(|name| name.as_ref().to_owned()));
        self
    }

    pub fn members(mut self, packages: impl IntoIterator<Item = MockPackage>) -> Self {
        self.members.extend(packages);
        self
    }

    pub fn materialize(self) -> tempfile::TempDir {
        let root = tempfile::tempdir().expect("create temp dir");
        let mut member_names = vec![];
        let mut workspace_aliases = BTreeMap::<String, String>::new();
        for member in self.members {
            let package_name = &member.name;
            member_names.push(package_name.clone());
            for alias in &member.aliases {
                if workspace_aliases.insert(alias.clone(), package_name.clone()).is_some() {
                    panic!("workspace-level alias `{alias}` already exists for `{package_name}`");
                }
            }
            let package_dir = root.path().join(&package_name);
            std::fs::create_dir(&package_dir).expect("create package dir {package_dir:?}");
            member.materialize_in_dir(&package_dir);
        }
        let mut excluded_dirs = vec![];
        for (dir, package) in self.non_members {
            let package_dir = root.path().join(&dir);
            std::fs::create_dir(&package_dir).expect("create package dir {package_dir:?}");
            package.materialize_in_dir(&package_dir);
            excluded_dirs.push(dir);
        }

        let mut manifest_lines = vec!["[workspace]".to_owned()];
        manifest_lines.push("net.offline = true".to_owned());

        manifest_lines.push("members = [".to_owned());
        for name in &member_names {
            manifest_lines.push(format!("    \"{name}\","));
        }
        manifest_lines.push("]".to_owned());
        manifest_lines.push(format!("exclude = {excluded_dirs:?}"));
        manifest_lines.push("".to_owned());

        if let Some(trusted_crates) = &self.trusted_crates {
            manifest_lines.push("[workspace.metadata.verus]".to_owned());
            manifest_lines.push(format!("trusted_crates = {trusted_crates:?}"));
            manifest_lines.push("".to_owned());
        }

        manifest_lines.push("[workspace.dependencies]".to_owned());
        for name in &member_names {
            manifest_lines.push(format!("{name} = {{ path = \"{name}\" }}"));
        }
        for (alias, package) in &workspace_aliases {
            manifest_lines
                .push(format!("{alias} = {{ path = \"{package}\", package = \"{package}\" }}"));
        }
        manifest_lines.push("".to_owned());

        manifest_lines.push("[patch.crates-io]".to_owned());
        for name in &member_names {
            manifest_lines.push(format!("{name} = {{ path = \"{name}\" }}"));
        }
        manifest_lines.push("".to_owned());

        let manifest = root.path().join("Cargo.toml");
        std::fs::write(&manifest, manifest_lines.join("\n"))
            .unwrap_or_else(|_| panic!("write manifest to {manifest:?}"));

        root
    }
}

impl MockPackage {
    pub fn new(name: &str) -> Self {
        MockPackage {
            name: name.to_owned(),
            version: "0.1.0".to_owned(),
            aliases: vec![],
            has_lib: false,
            bin_names: vec![],
            example_names: vec![],
            deps: vec![],
            features: vec![],
            verus_verify: None,
            trusted_crates: vec![],
            verus_fmt_as_rust: None,
            is_vstd: false,
        }
    }

    pub fn version(mut self, version: &str) -> Self {
        self.version = version.to_owned();
        self
    }

    pub fn aliases(mut self, names: impl IntoIterator<Item = impl AsRef<str>>) -> Self {
        self.aliases.extend(names.into_iter().map(|n| n.as_ref().to_owned()));
        self
    }

    pub fn lib(mut self) -> Self {
        self.has_lib = true;
        self
    }

    pub fn bin(mut self, name: &str) -> Self {
        self.bin_names.push(name.to_owned());
        self
    }

    pub fn example(mut self, name: &str) -> Self {
        self.example_names.push(name.to_owned());
        self
    }

    pub fn features(mut self, names: impl IntoIterator<Item = impl AsRef<str>>) -> Self {
        self.features.extend(names.into_iter().map(|n| n.as_ref().to_owned()));
        self
    }

    pub fn deps(mut self, deps: impl IntoIterator<Item = MockDep>) -> Self {
        self.deps.extend(deps.into_iter().map(|d| (DepKind::Normal, None, d)));
        self
    }

    pub fn build_deps(mut self, deps: impl IntoIterator<Item = MockDep>) -> Self {
        self.deps.extend(deps.into_iter().map(|d| (DepKind::Build, None, d)));
        self
    }

    pub fn dev_deps(mut self, deps: impl IntoIterator<Item = MockDep>) -> Self {
        self.deps.extend(deps.into_iter().map(|d| (DepKind::Dev, None, d)));
        self
    }

    pub fn target_deps(mut self, cfg: &str, deps: impl IntoIterator<Item = MockDep>) -> Self {
        self.deps.extend(deps.into_iter().map(|d| (DepKind::Normal, Some(cfg.to_owned()), d)));
        self
    }

    pub fn verify(mut self, setting: bool) -> Self {
        self.verus_verify = Some(setting);
        self
    }

    pub fn trusted_crates(mut self, names: impl IntoIterator<Item = impl AsRef<str>>) -> Self {
        self.trusted_crates.extend(names.into_iter().map(|name| name.as_ref().to_owned()));
        self
    }

    pub fn fmt_as_rust(mut self, setting: bool) -> Self {
        self.verus_fmt_as_rust = Some(setting);
        self
    }

    pub fn mark_as_vstd(mut self) -> Self {
        self.is_vstd = true;
        self
    }

    pub fn materialize(self) -> tempfile::TempDir {
        let root = tempfile::tempdir().expect("create temp dir");
        self.materialize_in_dir(root.path());
        root
    }

    pub fn materialize_in_dir(self, root: &Path) {
        let mut manifest_lines: Vec<String> = vec![
            "[package]".to_owned(),
            "publish = false".to_owned(),
            format!("name = \"{}\"", self.name),
            format!("version = \"{}\"", self.version),
            "edition = \"2021\"".to_owned(),
            "".to_owned(),
        ];

        let mut normal = vec![];
        let mut build = vec![];
        let mut dev = vec![];
        let mut targets: BTreeMap<String, Vec<String>> = Default::default();
        for (kind, cfg, dep) in self.deps {
            let name = dep.alias.as_ref().unwrap_or(&dep.package);

            let package_part = dep
                .alias
                .as_ref()
                .map(|_| format!("package = {:?},", dep.package))
                .unwrap_or(String::new());

            let mut version_part = if let Some(version) = dep.version {
                format!("version = {version:?},")
            } else {
                String::new()
            };
            if dep.optional {
                version_part.push_str(" optional = true,");
            }

            let entry = match dep.source {
                DepSource::Workspace => {
                    format!("{name} = {{ {package_part} {version_part} workspace = true }}")
                }
                DepSource::Path(path) => {
                    format!("{name} = {{ {package_part} {version_part} path = {path:?} }}")
                }
                DepSource::Git { url, commit } => {
                    let commit_part = match commit {
                        GitCommit::Latest => "".to_owned(),
                        GitCommit::Rev(rev) => format!(", rev = {rev:?}"),
                        GitCommit::Tag(tag) => format!(", tag = {tag:?}"),
                        GitCommit::Branch(branch) => format!(", branch = {branch:?}"),
                    };
                    format!(
                        "{name} = {{ {package_part} {version_part} git = {url:?} {commit_part} }}"
                    )
                }
                DepSource::Registry => {
                    format!("{name} = {{ {package_part} {version_part} }}")
                }
            };

            match (kind, cfg) {
                (DepKind::Normal, None) => normal.push(entry),
                (DepKind::Build, None) => build.push(entry),
                (DepKind::Dev, None) => dev.push(entry),
                (DepKind::Normal, Some(cfg)) => {
                    targets.entry(cfg).or_default().push(entry);
                }
                (DepKind::Build, Some(_)) => {
                    unimplemented!()
                }
                (DepKind::Dev, Some(_)) => {
                    unimplemented!()
                }
            }
        }

        if !normal.is_empty() {
            manifest_lines.push("[dependencies]".to_owned());
            manifest_lines.extend(normal);
            manifest_lines.push("".to_owned());
        }

        if !build.is_empty() {
            manifest_lines.push("[build-dependencies]".to_owned());
            manifest_lines.extend(build);
            manifest_lines.push("".to_owned());
        }

        if !dev.is_empty() {
            manifest_lines.push("[dev-dependencies]".to_owned());
            manifest_lines.extend(dev);
            manifest_lines.push("".to_owned());
        }

        for (cfg, entries) in targets {
            manifest_lines.push(format!("[target.'{}'.dependencies]", cfg));
            manifest_lines.extend(entries);
            manifest_lines.push("".to_owned());
        }

        if !self.features.is_empty() {
            manifest_lines.push("[features]".to_owned());
            manifest_lines.extend(self.features);
            manifest_lines.push("".to_owned());
        }

        let mut verus_metadata_lines = vec![];
        if let Some(verus_verify) = self.verus_verify {
            verus_metadata_lines.push(format!("verify = {verus_verify}"));
        }
        if !self.trusted_crates.is_empty() {
            verus_metadata_lines.push(format!("trusted_crates = {:?}", self.trusted_crates));
        }
        if let Some(verus_fmt_as_rust) = self.verus_fmt_as_rust {
            verus_metadata_lines.push(format!("fmt-as-rust = {verus_fmt_as_rust}"));
        }
        if self.is_vstd {
            verus_metadata_lines.push(format!("is-vstd = true"));
        }
        if !verus_metadata_lines.is_empty() {
            manifest_lines.push("[package.metadata.verus]".to_owned());
            manifest_lines.extend(verus_metadata_lines);
            manifest_lines.push("".to_owned());
        }

        let manifest = root.join("Cargo.toml");
        std::fs::write(&manifest, manifest_lines.join("\n"))
            .unwrap_or_else(|_| panic!("write manifest to {manifest:?}"));

        if !self.has_lib || self.bin_names.is_empty() {
            let src = root.join("src");
            fs::create_dir(&src).expect("create dir {src}");

            if self.has_lib {
                let lib = src.join("lib.rs");
                std::fs::write(&lib, "").unwrap_or_else(|_| panic!("write {lib:?}"));
            }

            for name in self.bin_names {
                let bin = src.join(format!("{name}.rs"));
                std::fs::write(&bin, "").unwrap_or_else(|_| panic!("write {bin:?}"));
            }
        }

        if !self.example_names.is_empty() {
            let examples = root.join("examples");
            fs::create_dir(&examples).expect("create dir {examples}");

            for name in self.example_names {
                let example = examples.join(format!("{name}.rs"));
                std::fs::write(&example, "fn main() {}")
                    .unwrap_or_else(|_| panic!("write {example:?}"));
            }
        }
    }
}

impl CargoRunPlan {
    pub fn assert_env_has(&self, key: &str) {
        assert!(self.env.contains_key(key), "Cargo env MUST have key {}", key);
    }

    pub fn assert_env_sets(&self, key: &str, value: &str) {
        assert_eq!(
            self.env.get(key).map(String::as_str),
            Some(value),
            "Cargo env MUST have entry {} = {}",
            key,
            value,
        );
    }

    pub fn assert_env_sets_key_prefix(&self, key_prefix: &str, value: &str) {
        assert!(
            self.env.iter().any(|(k, v)| k.starts_with(key_prefix) && v == value),
            "Cargo env MUST have entry with key prefix {}* = {}",
            key_prefix,
            value,
        );
    }

    pub fn assert_env_has_no_key_prefix(&self, key_prefix: &str) {
        assert!(
            !self.env.keys().any(|k| k.starts_with(key_prefix)),
            "Cargo env MUST NOT have a key with prefix {}*",
            key_prefix,
        );
    }

    pub fn parse_driver_args(&self, key: &str) -> Vec<&str> {
        let encoded_args =
            self.env.get(key).unwrap_or_else(|| panic!("retrieve env var `{}`", key));
        encoded_args.split(VERUS_DRIVER_ARGS_SEP).collect()
    }

    pub fn parse_driver_args_for_key_prefix(&self, key_prefix: &str) -> Vec<&str> {
        let Some((_, value)) = self.env.iter().find(|(k, _)| k.starts_with(key_prefix)) else {
            return vec![];
        };
        value.split(VERUS_DRIVER_ARGS_SEP).collect()
    }
}
