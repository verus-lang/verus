// A build script that asks the compiler for its version as libc's and rustversion's do: through
// `$RUSTC_WRAPPER $RUSTC`, which under cargo-verus is the Verus driver. It must answer as rustc.
use std::process::Command;

fn run(args: &[&str]) -> String {
    let rustc = std::env::var("RUSTC").expect("RUSTC");
    let mut cmd = match std::env::var("RUSTC_WRAPPER") {
        Ok(wrapper) if !wrapper.is_empty() => {
            let mut cmd = Command::new(wrapper);
            cmd.arg(&rustc);
            cmd
        }
        _ => Command::new(&rustc),
    };
    let out = cmd.args(args).output().expect("could not run rustc");
    assert!(out.status.success(), "{args:?} failed");
    String::from_utf8(out.stdout).expect("utf8")
}

fn main() {
    let v = run(&["--version"]);
    assert!(v.starts_with("rustc 1"), "unexpected `rustc --version`: {v}");
    let vv = run(&["-vV"]);
    assert!(vv.starts_with("rustc 1"), "unexpected `rustc -vV`: {vv}");
    assert!(vv.lines().any(|l| l.starts_with("host: ")), "no host in `rustc -vV`: {vv}");
    assert!(vv.lines().any(|l| l.starts_with("verus: ")), "no verus line in `-vV`: {vv}");
}
