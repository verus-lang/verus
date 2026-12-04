use std::{
    collections::{BTreeMap, BTreeSet as Set, VecDeque},
    path::PathBuf,
};

use anyhow::{Context, Result, bail};
use cargo_metadata::{Metadata, MetadataCommand, Package, PackageId, Source, semver::Version};
use serde::Deserialize;
use sha2::{Digest, Sha256};

#[derive(Debug, Default, Deserialize)]
pub struct VerusMetadata {
    #[serde(rename = "fmt-as-rust", default)]
    pub fmt_as_rust: bool,
    #[serde(default)]
    pub verify: bool,
    /// `trusted_crates` from `[package.metadata.verus]`
    #[serde(default)]
    pub trusted_crates: Option<Vec<String>>,
    #[serde(rename = "no-vstd", default)]
    pub no_vstd: bool,
    #[serde(rename = "is-vstd", default)]
    pub is_vstd: bool,
    #[serde(rename = "is-core", default)]
    pub is_core: bool,
    #[serde(rename = "is-builtin", default)]
    pub is_builtin: bool,
    #[serde(rename = "is-builtin-macros", default)]
    pub is_builtin_macros: bool,
}

impl VerusMetadata {
    pub fn parse_from_package(package: &cargo_metadata::Package) -> Result<Option<VerusMetadata>> {
        match package.metadata.as_object().and_then(|obj| obj.get("verus")) {
            Some(value) => serde_json::from_value::<VerusMetadata>(value.clone())
                .map(Some)
                .with_context(|| {
                    format!("Failed to parse {}-{}.metadata.verus", package.name, package.version)
                }),
            None => Ok(None),
        }
    }
}

/// The subset of `[workspace.metadata.verus]` that cargo-verus understands.
#[derive(Debug, Default, Deserialize)]
pub struct WorkspaceVerusMetadata {
    #[serde(default)]
    pub trusted_crates: Option<Vec<String>>,
}

pub struct MetadataIndex<'a> {
    pub entries: BTreeMap<&'a PackageId, MetadataIndexEntry<'a>>,
    metadata: &'a Metadata,
}

pub struct MetadataIndexEntry<'a> {
    pub package: &'a Package,
    pub verus_metadata: Option<VerusMetadata>,
    pub deps: BTreeMap<&'a PackageId, &'a cargo_metadata::NodeDep>,
}

impl<'a> MetadataIndex<'a> {
    pub fn new(metadata: &'a Metadata) -> Result<Self> {
        assert!(metadata.resolve.is_some());
        let mut deps_by_package = BTreeMap::new();
        for node in &metadata.resolve.as_ref().unwrap().nodes {
            let mut deps = BTreeMap::new();
            for dep in &node.deps {
                assert!(deps.insert(&dep.pkg, dep).is_none());
            }
            assert!(deps_by_package.insert(&node.id, deps).is_none());
        }
        let mut entries = BTreeMap::new();
        for package in &metadata.packages {
            assert!(
                entries
                    .insert(
                        &package.id,
                        MetadataIndexEntry {
                            package,
                            verus_metadata: VerusMetadata::parse_from_package(package)?,
                            deps: deps_by_package.remove(&package.id).unwrap(),
                        }
                    )
                    .is_none()
            );
        }
        assert!(deps_by_package.is_empty());
        Ok(Self { entries, metadata })
    }

    pub fn iter_package_ids(&self) -> impl Iterator<Item = &PackageId> {
        self.entries.keys().map(|package_id| *package_id)
    }

    pub fn get(&self, id: &PackageId) -> &MetadataIndexEntry<'a> {
        self.entries.get(id).unwrap()
    }

    pub fn get_transitive_closure(&self, roots: Set<PackageId>) -> Set<PackageId> {
        // Breadth-first traversal to collect transitive deps of `roots`
        let mut visited = roots;
        let mut queue = VecDeque::from_iter(visited.iter().cloned());
        while let Some(id) = queue.pop_front() {
            let entry = self.get(&id);
            for dep in entry.deps.values() {
                if !visited.contains(&dep.pkg) {
                    visited.insert(dep.pkg.clone());
                    queue.push_back(dep.pkg.clone());
                }
            }
        }
        visited
    }

    /// Collect the trusted packages for the build, i.e. the packages that are not verified.
    ///
    /// The `trusted_crates` policy is a property of the workspace, not of the root packages
    /// selected for a particular run, so that `cargo verus verify -p x` and
    /// `cargo verus verify --workspace` agree on what is trusted. It comes from:
    /// - `[workspace.metadata.verus]` in the workspace root manifest, or
    /// - `[package.metadata.verus]` of a standalone package, i.e. one whose manifest is the
    ///   workspace root manifest and which is the only workspace member.
    ///
    /// `trusted_crates` in `[package.metadata.verus]` of any other workspace member is an error.
    /// `trusted_crates` of packages outside the workspace (dependencies) is ignored.
    ///
    /// Each entry is either a package name (`"a"`) or a name with an exact version (`"a@0.1.0"`),
    /// and must identify exactly one package in the dependency graph of the workspace with all
    /// features enabled.
    ///
    /// Fails if an entry matches no package or several packages, or if a trusted package is one
    /// of `root_packages`.
    ///
    /// Entries are matched against `resolution_metadata`, which should be the
    /// metadata of the same workspace fetched with `--all-features`.  Matching
    /// against the all-features graph makes the result independent of feature
    /// flags, and lets an entry name an optional dependency that this build
    /// does not enable. Pass `None` to match against this build's graph instead.
    pub fn get_trusted(
        &self,
        resolution_metadata: Option<&Metadata>,
        root_packages: &Set<PackageId>,
        all_packages: &Set<PackageId>,
    ) -> Result<Set<PackageId>> {
        let trusted_specs = self.trusted_crates_policy()?;

        let candidates: Vec<&Package> = match resolution_metadata {
            Some(metadata) => metadata.packages.iter().collect(),
            None => self.entries.values().map(|entry| entry.package).collect(),
        };
        let mut trusted_packages = Set::new();
        for spec in &trusted_specs {
            trusted_packages.insert(resolve_trusted_spec(&candidates, spec)?.clone());
        }

        let trusted_roots: Vec<String> = trusted_packages
            .intersection(root_packages)
            .map(|package_id| self.get(package_id).package.name.to_string())
            .collect();
        if !trusted_roots.is_empty() {
            bail!(
                "packages selected for verification cannot be listed in `trusted_crates`: {}",
                trusted_roots.join(", "),
            );
        }

        Ok(trusted_packages.intersection(all_packages).cloned().collect())
    }

    /// The `trusted_crates` entries that apply to this workspace; see [`Self::get_trusted`].
    pub fn trusted_crates_policy(&self) -> Result<Vec<String>> {
        let workspace_manifest = self.metadata.workspace_root.join("Cargo.toml");

        let workspace_trusted = match self.metadata.workspace_metadata.get("verus") {
            Some(value) => {
                serde_json::from_value::<WorkspaceVerusMetadata>(value.clone())
                    .with_context(|| {
                        format!("Failed to parse workspace.metadata.verus in {workspace_manifest}")
                    })?
                    .trusted_crates
            }
            None => None,
        };

        let members = &self.metadata.workspace_members;
        let mut standalone_trusted = None;
        for member in members {
            let entry = self.get(member);
            let Some(member_trusted) =
                entry.verus_metadata.as_ref().and_then(|m| m.trusted_crates.as_ref())
            else {
                continue;
            };
            let is_standalone =
                members.len() == 1 && entry.package.manifest_path == workspace_manifest;
            if !is_standalone {
                bail!(
                    "`trusted_crates` in `[package.metadata.verus]` of workspace member `{}` \
                     ({}) is not supported: trust settings apply to the whole workspace, so \
                     move them to `[workspace.metadata.verus]` in {}",
                    entry.package.name,
                    entry.package.manifest_path,
                    workspace_manifest,
                );
            }
            if workspace_trusted.is_some() {
                bail!(
                    "`trusted_crates` is set in both `[package.metadata.verus]` and \
                     `[workspace.metadata.verus]` of {workspace_manifest}; set it in only one",
                );
            }
            standalone_trusted = Some(member_trusted.clone());
        }

        Ok(workspace_trusted.or(standalone_trusted).unwrap_or_default())
    }

    /// Names to pass via `--import-dep-if-present` for every `verify=true`
    /// crate transitively reachable from `root` (excluding `root` itself).
    ///
    /// rustc only exposes direct deps as `--extern`, but when a re-exporting
    /// facade pulls items in by canonical path rustc still loads the deeper
    /// crate's metadata and Verus needs the matching `.vir`. Direct deps use
    /// the consumer-side dep name (so `package = "..."` renames are honored);
    /// deeper deps fall back to the lib target name, since there is no alias
    /// from the consumer's perspective. Crates with no lib target are skipped.
    pub fn transitive_verified_import_names(&self, root: &PackageId) -> Vec<String> {
        let mut visited: Set<&PackageId> = Set::new();
        let mut queue: VecDeque<(&PackageId, Option<String>)> = VecDeque::new();
        for dep in self.get(root).deps.values() {
            queue.push_back((&dep.pkg, Some(dep.name.clone())));
        }
        let mut names = Vec::new();
        while let Some((pkg_id, name_override)) = queue.pop_front() {
            if !visited.insert(pkg_id) {
                continue;
            }
            let entry = self.get(pkg_id);
            if entry.verus_metadata.as_ref().is_some_and(|metadata| metadata.verify) {
                let import_name = name_override.or_else(|| {
                    entry.package.targets.iter().find(|t| t.is_lib()).map(|t| t.name.clone())
                });
                if let Some(name) = import_name {
                    names.push(name);
                }
            }
            for dep in entry.deps.values() {
                queue.push_back((&dep.pkg, None));
            }
        }
        names
    }

    /// Collect sources of `vstd` that appear in the verified part of the build.
    pub fn collect_vstd_metadata(
        &self,
        packages_to_verify: &Set<PackageId>,
    ) -> Set<PackageMetadata> {
        // Packages that verification will run on.
        let packages_will_verify = Set::from_iter(
            packages_to_verify
                .iter()
                .filter(|package_id| {
                    self.get(package_id)
                        .verus_metadata
                        .as_ref()
                        .is_some_and(|metadata| metadata.verify)
                })
                .cloned(),
        );
        // Transitive closure of packages that verification will run on.
        let tclosure_will_verify = self.get_transitive_closure(packages_will_verify);

        // Metadata of all `vstd` instances that appear anywhere in the transitive closure.
        let vstd_metadata: Set<PackageMetadata> = tclosure_will_verify
            .iter()
            .flat_map(|package_id| {
                let entry = self.get(package_id);
                if entry.verus_metadata.as_ref().is_some_and(|metadata| metadata.is_vstd) {
                    Some(PackageMetadata::from(entry.package))
                } else {
                    None
                }
            })
            .collect();

        assert!(
            vstd_metadata.len() <= 1,
            "The `vstd` versioning scheme prevents multiple instances in a resolve set.",
            // This is a consequence of the current `vstd` versioning scheme.
            // In the current scheme, each version matches `0.0.0-*`.
            // By definition, *all* such versions are semver-compatible.
            // Cargo disallows different *compatible* versions in a resolve set.
            // https://doc.rust-lang.org/cargo/reference/resolver.html#semver-compatibility
        );

        vstd_metadata
    }
}

/// Resolve a `trusted_crates` entry (`name` or `name@version`) to exactly one package.
fn resolve_trusted_spec<'p>(candidates: &[&'p Package], spec: &str) -> Result<&'p PackageId> {
    let (name, version) = match spec.split_once('@') {
        Some((name, version)) => {
            let version = Version::parse(version).with_context(|| {
                format!(
                    "invalid version in `trusted_crates` entry `{spec}`: \
                     expected `name` or `name@major.minor.patch`"
                )
            })?;
            (name, Some(version))
        }
        None => (spec, None),
    };

    let matches: Vec<&'p Package> = candidates
        .iter()
        .copied()
        .filter(|package| {
            package.name.as_str() == name
                && version.as_ref().is_none_or(|version| &package.version == version)
        })
        .collect();

    match matches.as_slice() {
        [package] => Ok(&package.id),
        [] => bail!(
            "`trusted_crates` entry `{spec}` does not match any package in the dependency graph \
             (with all features enabled)"
        ),
        _ => {
            let candidates: Vec<String> =
                matches.iter().map(|package| format!("`{}`", package.id)).collect();
            let hint = if version.is_none() {
                format!("; use `{name}@<version>` to select one")
            } else {
                String::new()
            };
            bail!(
                "`trusted_crates` entry `{spec}` is ambiguous: it matches {}{hint}",
                candidates.join(", "),
            )
        }
    }
}

/// Metadata about a package.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct PackageMetadata {
    pub version: Version,
    pub source: PackageSource,
}

/// Details of a package source.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum PackageSource {
    Registry { url: String },
    Git { url: String, rev: Option<String> },
    Unsupported,
}

impl From<&Package> for PackageMetadata {
    fn from(package: &Package) -> Self {
        let version = package.version.clone();
        let source =
            package.source.as_ref().map(PackageSource::from).unwrap_or(PackageSource::Unsupported);
        PackageMetadata { version, source }
    }
}

/// NOTE: This code relies on Cargo internals because there's no stable API.
/// The tests in `test_vstd_sources.rs` should be able to detect if these assumptions break.
impl From<&Source> for PackageSource {
    fn from(source: &Source) -> Self {
        let repr = &source.repr;
        if let Some(registry) = repr.strip_prefix("registry+") {
            PackageSource::Registry { url: registry.to_string() }
        } else if let Some(git_source) = repr.strip_prefix("git+") {
            let (url, rev) = if let Some((url, rev)) = git_source.rsplit_once('#') {
                (url, Some(rev.to_owned()))
            } else {
                (git_source, None)
            };
            // Trim the query part of the URL.
            let url = url.split_once('?').map_or(url, |(trimmed_url, _query)| trimmed_url);
            PackageSource::Git { url: url.to_string(), rev }
        } else {
            PackageSource::Unsupported
        }
    }
}

pub fn make_package_id(
    name: impl AsRef<str>,
    version: impl AsRef<str>,
    manifest_path: impl AsRef<str>,
) -> String {
    let manifest_path_hash = {
        let mut hasher = Sha256::new();
        hasher.update(manifest_path.as_ref().as_bytes());
        hex::encode(hasher.finalize())
    };
    format!("{}-{}-{}", name.as_ref(), version.as_ref(), &manifest_path_hash[..12])
}

pub fn fetch_metadata(metadata_args: Vec<String>, current_dir: PathBuf) -> Result<Metadata> {
    let mut cmd = MetadataCommand::new();
    cmd.other_options(metadata_args);
    cmd.current_dir(current_dir);
    let metadata = cmd.exec()?;
    Ok(metadata)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::test_utils::{MockDep, MockPackage, MockWorkspace};

    #[test]
    fn metadata_index_duplicate_dep_names() {
        let workspace = MockWorkspace::new()
            .members([
                MockPackage::new("serde-core").version("1.0.0").lib(),
                MockPackage::new("serde").version("1.0.0").lib(),
                MockPackage::new("consumer")
                    .lib()
                    .deps([MockDep::registry("serde-core", "1.0.0").alias("serde")])
                    .target_deps(
                        "cfg(any())",
                        [MockDep::registry("serde", "1.0.0").alias("serde")],
                    ),
            ])
            .materialize();

        let manifest_path: String =
            workspace.path().join("Cargo.toml").to_string_lossy().to_string();

        let metadata = fetch_metadata(
            vec!["--offline".to_string(), "--manifest-path".to_string(), manifest_path],
            workspace.path().to_path_buf(),
        )
        .unwrap();

        let _index = MetadataIndex::new(&metadata).unwrap();
    }

    #[test]
    fn transitive_verified_import_names_walks_closure() {
        let workspace = MockWorkspace::new()
            .members([
                MockPackage::new("deeper").lib().verify(true),
                MockPackage::new("mid").lib().verify(true).deps([MockDep::workspace("deeper")]),
                MockPackage::new("not_verified")
                    .lib()
                    .verify(false)
                    .deps([MockDep::workspace("deeper")]),
                MockPackage::new("consumer").lib().verify(true).deps([
                    MockDep::path("mid", "../mid").alias("renamed"),
                    MockDep::workspace("not_verified"),
                ]),
            ])
            .materialize();

        let manifest_path: String =
            workspace.path().join("Cargo.toml").to_string_lossy().to_string();
        let metadata = fetch_metadata(
            vec!["--manifest-path".to_string(), manifest_path],
            workspace.path().to_path_buf(),
        )
        .unwrap();
        let index = MetadataIndex::new(&metadata).unwrap();

        let consumer_id = &metadata
            .packages
            .iter()
            .find(|p| p.name.as_str() == "consumer")
            .expect("consumer package")
            .id;

        let mut names = index.transitive_verified_import_names(consumer_id);
        names.sort();

        // - `mid` (a direct verified dep) is emitted using the consumer-side
        //   alias `renamed`, not the package name `mid`.
        // - `deeper` (a deeper verified dep, only reachable through `mid` /
        //   `not_verified`) is emitted using its lib target name. It appears
        //   exactly once even though two paths reach it.
        // - `not_verified` is not emitted, but the walk still descends into
        //   its deps to reach `deeper`.
        assert_eq!(names, vec!["deeper".to_string(), "renamed".to_string()]);
    }

    #[test]
    fn trusted_crates_in_both_package_and_workspace_metadata_is_rejected() {
        let root = tempfile::tempdir().unwrap();
        std::fs::write(
            root.path().join("Cargo.toml"),
            "[package]\nname = \"r\"\nversion = \"0.1.0\"\nedition = \"2021\"\n\
             [dependencies]\na = { path = \"a\" }\n\
             [package.metadata.verus]\nverify = true\ntrusted_crates = [\"a\"]\n\
             [workspace]\nexclude = [\"a\"]\n\
             [workspace.metadata.verus]\ntrusted_crates = [\"a\"]\n",
        )
        .unwrap();
        std::fs::create_dir_all(root.path().join("src")).unwrap();
        std::fs::write(root.path().join("src/lib.rs"), "").unwrap();
        std::fs::create_dir(root.path().join("a")).unwrap();
        MockPackage::new("a").lib().materialize_in_dir(&root.path().join("a"));

        let metadata = fetch_metadata(vec![], root.path().to_path_buf()).unwrap();
        let index = MetadataIndex::new(&metadata).unwrap();
        let roots: Set<PackageId> = metadata.workspace_members.iter().cloned().collect();
        let all_packages = index.get_transitive_closure(roots.clone());
        let err = index.get_trusted(None, &roots, &all_packages).unwrap_err();
        assert!(format!("{err:#}").contains("set in both"), "{err:#}");
    }
}
