//! vstd's build script, plus `VSTD_KIND=IsVstd`: verus_builtin_macros otherwise decides whether
//! it is compiling vstd from `CARGO_PKG_NAME`, which is `vstd_spec_check_test` here.

mod vstd_build {
    include!("../../vstd/build.rs");

    pub(super) fn run() {
        main()
    }
}

fn main() {
    vstd_build::run();
    println!("cargo:rustc-env=VSTD_KIND=IsVstd");
}
