// The drop check for `no_unwind` functions and invariant blocks across crates: calls through
// `dyn` values whose vtable is made in another crate, invariant blocks of imported functions,
// and the facts of imported crates. Each program that is rejected here verifies without the
// check and, compiled with a `main` that catches the panic of an unverified `Drop` impl, leaves
// a type invariant broken (`get() = 0` against `ensures r > 0`); the accepted ones are controls.

#![feature(rustc_private)]
#[macro_use]
mod common;
use common::*;

/// Builds the crates in order, each importing the crates in its list (all earlier ones if
/// `None`), with its own options; every crate but the last is compiled and exported. The result
/// is that of the last crate, or of the first one that fails.
fn verify_crates_with_options(
    name: &str,
    crates: Vec<(&str, Option<Vec<&str>>, &str, &[&str])>,
) -> Result<TestErr, TestErr> {
    verify_crates_logging_warnings(name, crates, &mut vec![])
}

/// As `verify_crates_with_options`, and records the warnings of each crate that was built (the
/// crate's name and the messages)
fn verify_crates_logging_warnings(
    name: &str,
    crates: Vec<(&str, Option<Vec<&str>>, &str, &[&str])>,
    warnings_of: &mut Vec<(String, Vec<String>)>,
) -> Result<TestErr, TestErr> {
    let dir = tempfile::TempDir::new().expect("temporary directory");
    let n = crates.len();
    let mut built: Vec<(String, std::path::PathBuf, std::path::PathBuf)> = vec![];
    for (i, (crate_name, deps, code, options)) in crates.into_iter().enumerate() {
        let is_last = i + 1 == n;
        let entry = dir.path().join(format!("{crate_name}.rs"));
        std::fs::write(&entry, format!("{}{}\n{}", FEATURE_PRELUDE, USE_PRELUDE, code))
            .expect("write the crate");
        let crate_name_option = format!("--crate-name={crate_name}");
        let mut crate_options: Vec<&str> = options.to_vec();
        crate_options.push(&crate_name_option);
        let export = (!is_last).then(|| {
            (
                dir.path().join(format!("lib{crate_name}.rlib")),
                dir.path().join(format!("{crate_name}.vir")),
            )
        });
        let deps = match &deps {
            None => built.clone(),
            Some(names) => {
                built.iter().filter(|(d, _, _)| names.contains(&d.as_str())).cloned().collect()
            }
        };
        let crate_args = CrateArgs { deps, export: export.clone(), ..Default::default() };
        let run =
            run_verus_with_crate_args(&crate_options, dir.path(), &entry, true, true, &crate_args);
        let rust_output = std::str::from_utf8(&run.stderr[..]).unwrap().trim();
        let mut errors = Vec::new();
        let mut expand_errors_notes = Vec::new();
        let mut is_failure = !run.status.success();
        let (warnings, notes) =
            parse_diags(rust_output, &mut errors, &mut expand_errors_notes, &mut is_failure);
        let result = TestErr { errors, warnings, notes, expand_errors_notes, json_output: None };
        warnings_of.push((
            crate_name.to_string(),
            result.warnings.iter().map(|w| w.message.clone()).collect(),
        ));
        if is_failure {
            if !is_last {
                eprintln!("{name}: crate {crate_name} failed");
            }
            return Err(result);
        }
        if is_last {
            return Ok(result);
        }
        let (rlib, vir) = export.unwrap();
        built.push((crate_name.to_string(), rlib, vir));
    }
    unreachable!()
}

#[test]
fn dyn_vtable_made_in_imported_crate() {
    // the vtable of `W<PanickingDrop>` is made by a verified function of the imported crate; the call through the `dyn` value is in an invariant block here
    let result = verify_crates_with_options(
        "dyn_vtable_made_in_imported_crate",
        vec![
            (
                "liba",
                None,
                r#"use vstd::prelude::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
pub trait Tr { fn clear(&mut self) opens_invariants none no_unwind; }
pub struct W<T> { pub v: Option<T> }
impl<T> Tr for W<T> { fn clear(&mut self) { self.v = None; } }
pub fn mkw() -> W<PanickingDrop> { W { v: Some(mkp()) } }
pub fn mkdyn(w: &mut W<PanickingDrop>) -> &mut dyn Tr { w }
} // verus!
"#,
                &[],
            ),
            (
                "mainb",
                None,
                r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
use liba::*;
verus! {
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
impl Holder {
    #[verifier::type_invariant] spec fn wf(&self) -> bool { self.inv@.constant() == self.cell.id() }
    pub fn new() -> (h: Holder) {
        let (cell, Tracked(perm)) = PCell::new(1u32);
        let tracked inv = LocalInvariant::<vstd::cell::CellId, PointsTo<u32>, Pred>::new(cell.id(), perm, 0int);
        Holder { cell, inv: Tracked(inv) }
    }
    pub fn get(&self) -> (r: u32) ensures r > 0 {
        proof { use_type_invariant(self); }
        let r;
        open_local_invariant!(self.inv.borrow() => g => { r = self.cell.read(Tracked(&g)); });
        r
    }
    pub fn go(&self) { let mut w = mkw(); let d = mkdyn(&mut w); self.zap(d); }
    pub fn zap(&self, d: &mut dyn Tr) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            d.clear();
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(); }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#,
                &[],
            ),
        ],
    );
    match result {
        Err(err) => assert_any_vir_error_msg(
            err,
            "through a `dyn` value, which an imported crate may have made",
        ),
        Ok(_) => panic!("expected an error"),
    }
}

#[test]
fn dyn_vtable_made_in_imported_crate_control() {
    // the same with `W<u8>`
    let result = verify_crates_with_options(
        "dyn_vtable_made_in_imported_crate_control",
        vec![
            (
                "liba",
                None,
                r#"use vstd::prelude::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
pub trait Tr { fn clear(&mut self) opens_invariants none no_unwind; }
pub struct W<T> { pub v: Option<T> }
impl<T> Tr for W<T> { fn clear(&mut self) { self.v = None; } }
pub fn mkw() -> W<u8> { W { v: Some(1u8) } }
pub fn mkdyn(w: &mut W<u8>) -> &mut dyn Tr { w }
} // verus!
"#,
                &[],
            ),
            (
                "mainb",
                None,
                r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
use liba::*;
verus! {
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
impl Holder {
    #[verifier::type_invariant] spec fn wf(&self) -> bool { self.inv@.constant() == self.cell.id() }
    pub fn new() -> (h: Holder) {
        let (cell, Tracked(perm)) = PCell::new(1u32);
        let tracked inv = LocalInvariant::<vstd::cell::CellId, PointsTo<u32>, Pred>::new(cell.id(), perm, 0int);
        Holder { cell, inv: Tracked(inv) }
    }
    pub fn get(&self) -> (r: u32) ensures r > 0 {
        proof { use_type_invariant(self); }
        let r;
        open_local_invariant!(self.inv.borrow() => g => { r = self.cell.read(Tracked(&g)); });
        r
    }
    pub fn go(&self) { let mut w = mkw(); let d = mkdyn(&mut w); self.zap(d); }
    pub fn zap(&self, d: &mut dyn Tr) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            d.clear();
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(); }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#,
                &[],
            ),
        ],
    );
    assert!(result.is_ok(), "expected Ok: {:?}", result.err().map(|e| e.errors));
}

#[test]
fn dyn_call_in_imported_crate() {
    // the call through the `dyn` value is in an invariant block of the imported crate; the vtable of `W<PanickingDrop>` is made here
    let result = verify_crates_with_options(
        "dyn_call_in_imported_crate",
        vec![
            (
                "liba",
                None,
                r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
pub trait Tr { fn clear(&mut self) opens_invariants none no_unwind; }
pub struct W<T> { pub v: Option<T> }
impl<T> Tr for W<T> { fn clear(&mut self) { self.v = None; } }
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
impl Holder {
    #[verifier::type_invariant] spec fn wf(&self) -> bool { self.inv@.constant() == self.cell.id() }
    pub fn new() -> (h: Holder) {
        let (cell, Tracked(perm)) = PCell::new(1u32);
        let tracked inv = LocalInvariant::<vstd::cell::CellId, PointsTo<u32>, Pred>::new(cell.id(), perm, 0int);
        Holder { cell, inv: Tracked(inv) }
    }
    pub fn get(&self) -> (r: u32) ensures r > 0 {
        proof { use_type_invariant(self); }
        let r;
        open_local_invariant!(self.inv.borrow() => g => { r = self.cell.read(Tracked(&g)); });
        r
    }
    pub fn zap(&self, d: &mut dyn Tr) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            d.clear();
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
}
} // verus!
"#,
                &[],
            ),
            (
                "mainb",
                None,
                r#"use vstd::prelude::*;
use liba::*;
verus! {
pub fn go(h: &Holder) { let mut w = W { v: Some(mkp()) }; h.zap(&mut w); }
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { go(&h); }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#,
                &[],
            ),
        ],
    );
    match result {
        Err(err) => assert_any_vir_error_msg(
            err,
            "in the instance `<liba::W<liba::PanickingDrop> as liba::Tr>::clear`",
        ),
        Ok(_) => panic!("expected an error"),
    }
}

#[test]
fn dyn_call_in_imported_crate_control() {
    // the same with `W<u8>`
    let result = verify_crates_with_options(
        "dyn_call_in_imported_crate_control",
        vec![
            (
                "liba",
                None,
                r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
pub trait Tr { fn clear(&mut self) opens_invariants none no_unwind; }
pub struct W<T> { pub v: Option<T> }
impl<T> Tr for W<T> { fn clear(&mut self) { self.v = None; } }
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
impl Holder {
    #[verifier::type_invariant] spec fn wf(&self) -> bool { self.inv@.constant() == self.cell.id() }
    pub fn new() -> (h: Holder) {
        let (cell, Tracked(perm)) = PCell::new(1u32);
        let tracked inv = LocalInvariant::<vstd::cell::CellId, PointsTo<u32>, Pred>::new(cell.id(), perm, 0int);
        Holder { cell, inv: Tracked(inv) }
    }
    pub fn get(&self) -> (r: u32) ensures r > 0 {
        proof { use_type_invariant(self); }
        let r;
        open_local_invariant!(self.inv.borrow() => g => { r = self.cell.read(Tracked(&g)); });
        r
    }
    pub fn zap(&self, d: &mut dyn Tr) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            d.clear();
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
}
} // verus!
"#,
                &[],
            ),
            (
                "mainb",
                None,
                r#"use vstd::prelude::*;
use liba::*;
verus! {
pub fn go(h: &Holder) { let mut w = W { v: Some(1u8) }; h.zap(&mut w); }
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { go(&h); }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#,
                &[],
            ),
        ],
    );
    assert!(result.is_ok(), "expected Ok: {:?}", result.err().map(|e| e.errors));
}

#[test]
fn dyn_vtable_made_two_crates_up() {
    // three crates: the trait in `t_a`, the vtable made in `t_b`, the call in an invariant block in `t_c`
    let result = verify_crates_with_options(
        "dyn_vtable_made_two_crates_up",
        vec![
            (
                "t_a",
                None,
                r#"use vstd::prelude::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
pub trait Tr { fn clear(&mut self) opens_invariants none no_unwind; }
pub struct W<T> { pub v: Option<T> }
impl<T> Tr for W<T> { fn clear(&mut self) { self.v = None; } }
} // verus!
"#,
                &[],
            ),
            (
                "t_b",
                None,
                r#"use vstd::prelude::*;
use t_a::*;
verus! {
pub fn mkw() -> W<PanickingDrop> { W { v: Some(mkp()) } }
pub fn mkdyn(w: &mut W<PanickingDrop>) -> &mut dyn Tr { w }
} // verus!
"#,
                &[],
            ),
            (
                "t_c",
                None,
                r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
use t_a::*;
use t_b::*;
verus! {
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
impl Holder {
    #[verifier::type_invariant] spec fn wf(&self) -> bool { self.inv@.constant() == self.cell.id() }
    pub fn new() -> (h: Holder) {
        let (cell, Tracked(perm)) = PCell::new(1u32);
        let tracked inv = LocalInvariant::<vstd::cell::CellId, PointsTo<u32>, Pred>::new(cell.id(), perm, 0int);
        Holder { cell, inv: Tracked(inv) }
    }
    pub fn get(&self) -> (r: u32) ensures r > 0 {
        proof { use_type_invariant(self); }
        let r;
        open_local_invariant!(self.inv.borrow() => g => { r = self.cell.read(Tracked(&g)); });
        r
    }
    pub fn go(&self) { let mut w = mkw(); let d = mkdyn(&mut w); self.zap(d); }
    pub fn zap(&self, d: &mut dyn Tr) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            d.clear();
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(); }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#,
                &[],
            ),
        ],
    );
    match result {
        Err(err) => assert_any_vir_error_msg(
            err,
            "through a `dyn` value, which an imported crate may have made",
        ),
        Ok(_) => panic!("expected an error"),
    }
}

#[test]
fn dyn_vtable_made_three_crates_up() {
    // four crates: the trait in `t_a`, the vtable made in `t_b`, a wrapper in `t_m`; `t_d` imports `t_a` and `t_m` only and calls through the `dyn` value in an invariant block
    let result = verify_crates_with_options(
        "dyn_vtable_made_three_crates_up",
        vec![
            (
                "t_a",
                None,
                r#"use vstd::prelude::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
pub trait Tr { fn clear(&mut self) opens_invariants none no_unwind; }
pub struct W<T> { pub v: Option<T> }
impl<T> Tr for W<T> { fn clear(&mut self) { self.v = None; } }
} // verus!
"#,
                &[],
            ),
            (
                "t_b",
                None,
                r#"use vstd::prelude::*;
use t_a::*;
verus! {
pub fn mkw() -> W<PanickingDrop> { W { v: Some(mkp()) } }
pub fn mkdyn(w: &mut W<PanickingDrop>) -> &mut dyn Tr { w }
} // verus!
"#,
                &[],
            ),
            (
                "t_m",
                None,
                r#"use vstd::prelude::*;
use t_a::*;
verus! {
pub fn mkw2() -> W<PanickingDrop> { t_b::mkw() }
pub fn mkdyn2(w: &mut W<PanickingDrop>) -> &mut dyn Tr { t_b::mkdyn(w) }
} // verus!
"#,
                &[],
            ),
            (
                "t_d",
                Some(vec!["t_a", "t_m"]),
                r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
use t_a::*;
use t_m::*;
verus! {
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
impl Holder {
    #[verifier::type_invariant] spec fn wf(&self) -> bool { self.inv@.constant() == self.cell.id() }
    pub fn new() -> (h: Holder) {
        let (cell, Tracked(perm)) = PCell::new(1u32);
        let tracked inv = LocalInvariant::<vstd::cell::CellId, PointsTo<u32>, Pred>::new(cell.id(), perm, 0int);
        Holder { cell, inv: Tracked(inv) }
    }
    pub fn get(&self) -> (r: u32) ensures r > 0 {
        proof { use_type_invariant(self); }
        let r;
        open_local_invariant!(self.inv.borrow() => g => { r = self.cell.read(Tracked(&g)); });
        r
    }
    pub fn go(&self) { let mut w = mkw2(); let d = mkdyn2(&mut w); self.zap(d); }
    pub fn zap(&self, d: &mut dyn Tr) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            d.clear();
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(); }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#,
                &[],
            ),
        ],
    );
    match result {
        Err(err) => assert_any_vir_error_msg(
            err,
            "through a `dyn` value, which an imported crate may have made",
        ),
        Ok(_) => panic!("expected an error"),
    }
}

#[test]
fn dyn_call_two_crates_up() {
    // three crates: the trait in `s_a`, the call in an invariant block in `s_b`, the vtable made in `s_c`
    let result = verify_crates_with_options(
        "dyn_call_two_crates_up",
        vec![
            (
                "s_a",
                None,
                r#"use vstd::prelude::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
pub trait Tr { fn clear(&mut self) opens_invariants none no_unwind; }
pub struct W<T> { pub v: Option<T> }
impl<T> Tr for W<T> { fn clear(&mut self) { self.v = None; } }
} // verus!
"#,
                &[],
            ),
            (
                "s_b",
                None,
                r#"use vstd::prelude::*;
use s_a::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
verus! {
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
impl Holder {
    #[verifier::type_invariant] spec fn wf(&self) -> bool { self.inv@.constant() == self.cell.id() }
    pub fn new() -> (h: Holder) {
        let (cell, Tracked(perm)) = PCell::new(1u32);
        let tracked inv = LocalInvariant::<vstd::cell::CellId, PointsTo<u32>, Pred>::new(cell.id(), perm, 0int);
        Holder { cell, inv: Tracked(inv) }
    }
    pub fn get(&self) -> (r: u32) ensures r > 0 {
        proof { use_type_invariant(self); }
        let r;
        open_local_invariant!(self.inv.borrow() => g => { r = self.cell.read(Tracked(&g)); });
        r
    }
    pub fn zap(&self, d: &mut dyn Tr) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            d.clear();
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
}
} // verus!
"#,
                &[],
            ),
            (
                "s_c",
                None,
                r#"use vstd::prelude::*;
use s_a::*;
use s_b::*;
verus! {
pub fn go(h: &Holder) { let mut w = W { v: Some(mkp()) }; h.zap(&mut w); }
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { go(&h); }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#,
                &[],
            ),
        ],
    );
    match result {
        Err(err) => assert_any_vir_error_msg(
            err,
            "in the instance `<s_a::W<s_a::PanickingDrop> as s_a::Tr>::clear`",
        ),
        Ok(_) => panic!("expected an error"),
    }
}

#[test]
fn dyn_vtable_made_by_unverified_code() {
    // the vtable is made by an unverified function that the crate exports: its instances are in the list, as in one crate
    let result = verify_crates_with_options(
        "dyn_vtable_made_by_unverified_code",
        vec![
            (
                "liba",
                None,
                r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
pub trait Tr { fn clear(&mut self) opens_invariants none no_unwind; }
pub struct W<T> { pub v: Option<T> }
impl<T> Tr for W<T> { fn clear(&mut self) { self.v = None; } }
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
impl Holder {
    #[verifier::type_invariant] spec fn wf(&self) -> bool { self.inv@.constant() == self.cell.id() }
    pub fn new() -> (h: Holder) {
        let (cell, Tracked(perm)) = PCell::new(1u32);
        let tracked inv = LocalInvariant::<vstd::cell::CellId, PointsTo<u32>, Pred>::new(cell.id(), perm, 0int);
        Holder { cell, inv: Tracked(inv) }
    }
    pub fn get(&self) -> (r: u32) ensures r > 0 {
        proof { use_type_invariant(self); }
        let r;
        open_local_invariant!(self.inv.borrow() => g => { r = self.cell.read(Tracked(&g)); });
        r
    }
    pub fn zap(&self, d: &mut dyn Tr) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            d.clear();
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
}
} // verus!
"#,
                &[],
            ),
            (
                "mainb",
                None,
                r#"use vstd::prelude::*;
use liba::*;
verus! {
#[verifier::external] pub fn go(h: &Holder) { let mut w = W { v: Some(mkp()) }; h.zap(&mut w); }
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { go(&h); }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#,
                &[],
            ),
        ],
    );
    match result {
        Err(err) => assert_any_vir_error_msg(
            err,
            "in the instance `<liba::W<liba::PanickingDrop> as liba::Tr>::clear`",
        ),
        Ok(_) => panic!("expected an error"),
    }
}

#[test]
fn dyn_vtable_made_by_unused_unverified_code() {
    // the vtable is made by an unverified function that nothing reaches: trusted, as in one crate
    let result = verify_crates_with_options(
        "dyn_vtable_made_by_unused_unverified_code",
        vec![
            (
                "liba",
                None,
                r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
pub trait Tr { fn clear(&mut self) opens_invariants none no_unwind; }
pub struct W<T> { pub v: Option<T> }
impl<T> Tr for W<T> { fn clear(&mut self) { self.v = None; } }
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
impl Holder {
    #[verifier::type_invariant] spec fn wf(&self) -> bool { self.inv@.constant() == self.cell.id() }
    pub fn new() -> (h: Holder) {
        let (cell, Tracked(perm)) = PCell::new(1u32);
        let tracked inv = LocalInvariant::<vstd::cell::CellId, PointsTo<u32>, Pred>::new(cell.id(), perm, 0int);
        Holder { cell, inv: Tracked(inv) }
    }
    pub fn get(&self) -> (r: u32) ensures r > 0 {
        proof { use_type_invariant(self); }
        let r;
        open_local_invariant!(self.inv.borrow() => g => { r = self.cell.read(Tracked(&g)); });
        r
    }
    pub fn zap(&self, d: &mut dyn Tr) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            d.clear();
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
}
} // verus!
"#,
                &[],
            ),
            (
                "mainb",
                None,
                r#"use vstd::prelude::*;
use liba::*;
verus! {
#[verifier::external] fn go(h: &Holder) { let mut w = W { v: Some(mkp()) }; h.zap(&mut w); }
} // verus!
fn main_unused() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { go(&h); }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#,
                &[],
            ),
        ],
    );
    assert!(result.is_ok(), "expected Ok: {:?}", result.err().map(|e| e.errors));
}

#[test]
fn dyn_vtable_of_crate_without_drop_check() {
    // the drop check did not run on the imported crate (`--no-verify`, so that it records nothing): its vtables are not known
    let result = verify_crates_with_options(
        "dyn_vtable_of_crate_without_drop_check",
        vec![
            (
                "liba",
                None,
                r#"use vstd::prelude::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
pub trait Tr { fn clear(&mut self) opens_invariants none no_unwind; }
pub struct W<T> { pub v: Option<T> }
impl<T> Tr for W<T> { fn clear(&mut self) { self.v = None; } }
pub fn mkw() -> W<u8> { W { v: Some(1u8) } }
pub fn mkdyn(w: &mut W<u8>) -> &mut dyn Tr { w }
} // verus!
"#,
                &["--no-check-drops", "--no-verify"],
            ),
            (
                "mainb",
                None,
                r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
use liba::*;
verus! {
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
impl Holder {
    #[verifier::type_invariant] spec fn wf(&self) -> bool { self.inv@.constant() == self.cell.id() }
    pub fn new() -> (h: Holder) {
        let (cell, Tracked(perm)) = PCell::new(1u32);
        let tracked inv = LocalInvariant::<vstd::cell::CellId, PointsTo<u32>, Pred>::new(cell.id(), perm, 0int);
        Holder { cell, inv: Tracked(inv) }
    }
    pub fn get(&self) -> (r: u32) ensures r > 0 {
        proof { use_type_invariant(self); }
        let r;
        open_local_invariant!(self.inv.borrow() => g => { r = self.cell.read(Tracked(&g)); });
        r
    }
    pub fn go(&self) { let mut w = mkw(); let d = mkdyn(&mut w); self.zap(d); }
    pub fn zap(&self, d: &mut dyn Tr) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            d.clear();
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(); }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#,
                &[],
            ),
        ],
    );
    match result {
        Err(err) => assert_any_vir_error_msg(err, "the drop check did not run on that crate"),
        Ok(_) => panic!("expected an error"),
    }
}

#[test]
fn recorded_dyn_vtables_of_library_are_known() {
    // the library was built with `--no-check-drops` and runs the check: its vtables are known (`W<u8>`: no problem), and the call through `dyn` here is accepted
    let result = verify_crates_with_options(
        "recorded_dyn_vtables_of_library_are_known",
        vec![
            (
                "liba",
                None,
                r#"use vstd::prelude::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
pub trait Tr { fn clear(&mut self) opens_invariants none no_unwind; }
pub struct W<T> { pub v: Option<T> }
impl<T> Tr for W<T> { fn clear(&mut self) { self.v = None; } }
pub fn mkw() -> W<u8> { W { v: Some(1u8) } }
pub fn mkdyn(w: &mut W<u8>) -> &mut dyn Tr { w }
} // verus!
"#,
                &["--no-check-drops"],
            ),
            (
                "mainb",
                None,
                r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
use liba::*;
verus! {
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
impl Holder {
    #[verifier::type_invariant] spec fn wf(&self) -> bool { self.inv@.constant() == self.cell.id() }
    pub fn new() -> (h: Holder) {
        let (cell, Tracked(perm)) = PCell::new(1u32);
        let tracked inv = LocalInvariant::<vstd::cell::CellId, PointsTo<u32>, Pred>::new(cell.id(), perm, 0int);
        Holder { cell, inv: Tracked(inv) }
    }
    pub fn get(&self) -> (r: u32) ensures r > 0 {
        proof { use_type_invariant(self); }
        let r;
        open_local_invariant!(self.inv.borrow() => g => { r = self.cell.read(Tracked(&g)); });
        r
    }
    pub fn go(&self) { let mut w = mkw(); let d = mkdyn(&mut w); self.zap(d); }
    pub fn zap(&self, d: &mut dyn Tr) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            d.clear();
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(); }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#,
                &[],
            ),
        ],
    );
    assert!(result.is_ok(), "expected Ok: {:?}", result.err().map(|e| e.errors));
}

#[test]
fn recorded_dyn_vtable_problem_of_library_is_known() {
    // the same with `W<PanickingDrop>`: the library exports the problem of the vtable method, as a library with the check does, so the call through `dyn` here is rejected (the library has no reliance point of its own, so it records no error)
    let result = verify_crates_with_options(
        "recorded_dyn_vtable_problem_of_library_is_known",
        vec![
            (
                "liba",
                None,
                r#"use vstd::prelude::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
pub trait Tr { fn clear(&mut self) opens_invariants none no_unwind; }
pub struct W<T> { pub v: Option<T> }
impl<T> Tr for W<T> { fn clear(&mut self) { self.v = None; } }
pub fn mkw() -> W<PanickingDrop> { W { v: Some(mkp()) } }
pub fn mkdyn(w: &mut W<PanickingDrop>) -> &mut dyn Tr { w }
} // verus!
"#,
                &["--no-check-drops"],
            ),
            (
                "mainb",
                None,
                r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
use liba::*;
verus! {
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
impl Holder {
    #[verifier::type_invariant] spec fn wf(&self) -> bool { self.inv@.constant() == self.cell.id() }
    pub fn new() -> (h: Holder) {
        let (cell, Tracked(perm)) = PCell::new(1u32);
        let tracked inv = LocalInvariant::<vstd::cell::CellId, PointsTo<u32>, Pred>::new(cell.id(), perm, 0int);
        Holder { cell, inv: Tracked(inv) }
    }
    pub fn get(&self) -> (r: u32) ensures r > 0 {
        proof { use_type_invariant(self); }
        let r;
        open_local_invariant!(self.inv.borrow() => g => { r = self.cell.read(Tracked(&g)); });
        r
    }
    pub fn go(&self) { let mut w = mkw(); let d = mkdyn(&mut w); self.zap(d); }
    pub fn zap(&self, d: &mut dyn Tr) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            d.clear();
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(); }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#,
                &[],
            ),
        ],
    );
    match result {
        Err(err) => assert!(
            err.errors
                .iter()
                .any(|e| e.message.contains("of a vtable of that crate is not safe here")
                    && e.message.contains("<W<PanickingDrop> as Tr>::clear")),
            "{:?}",
            err.errors.iter().map(|e| e.message.clone()).collect::<Vec<_>>()
        ),
        Ok(_) => panic!("expected an error"),
    }
}

#[test]
fn dyn_vtable_drops_std_type() {
    // the impl method drops a `Vec<u8>` (std's `Drop` impl is trusted) in a local invariant block: the problem in an atomic context is not one here
    let result = verify_crates_with_options(
        "dyn_vtable_drops_std_type",
        vec![
            (
                "liba",
                None,
                r#"use vstd::prelude::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
pub trait Tr { fn clear(&mut self) opens_invariants none no_unwind; }
pub struct W<T> { pub v: Option<T> }
impl<T> Tr for W<T> { fn clear(&mut self) { self.v = None; } }
pub fn mkw() -> W<Vec<u8>> { W { v: Some(Vec::new()) } }
pub fn mkdyn(w: &mut W<Vec<u8>>) -> &mut dyn Tr { w }
} // verus!
"#,
                &[],
            ),
            (
                "mainb",
                None,
                r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
use liba::*;
verus! {
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
impl Holder {
    #[verifier::type_invariant] spec fn wf(&self) -> bool { self.inv@.constant() == self.cell.id() }
    pub fn new() -> (h: Holder) {
        let (cell, Tracked(perm)) = PCell::new(1u32);
        let tracked inv = LocalInvariant::<vstd::cell::CellId, PointsTo<u32>, Pred>::new(cell.id(), perm, 0int);
        Holder { cell, inv: Tracked(inv) }
    }
    pub fn get(&self) -> (r: u32) ensures r > 0 {
        proof { use_type_invariant(self); }
        let r;
        open_local_invariant!(self.inv.borrow() => g => { r = self.cell.read(Tracked(&g)); });
        r
    }
    pub fn go(&self) { let mut w = mkw(); let d = mkdyn(&mut w); self.zap(d); }
    pub fn zap(&self, d: &mut dyn Tr) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            d.clear();
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(); }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#,
                &[],
            ),
        ],
    );
    assert!(result.is_ok(), "expected Ok: {:?}", result.err().map(|e| e.errors));
}

#[test]
fn imported_block_drop_after_block() {
    // the generic imported function drops one argument after its invariant block
    let result = verify_crates_with_options(
        "imported_block_drop_after_block",
        vec![
            (
                "libb",
                None,
                r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
verus! {
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub trait Z {}
pub trait Tr2<X> { type A; }
impl Holder {
    #[verifier::type_invariant] closed spec fn wf(&self) -> bool { self.inv@.constant() == self.cell.id() }
    pub fn new() -> (h: Holder) {
        let (cell, Tracked(perm)) = PCell::new(1u32);
        let tracked inv = LocalInvariant::<vstd::cell::CellId, PointsTo<u32>, Pred>::new(cell.id(), perm, 0int);
        Holder { cell, inv: Tracked(inv) }
    }
    pub fn get(&self) -> (r: u32) ensures r > 0 {
        proof { use_type_invariant(self); }
        let r;
        open_local_invariant!(self.inv.borrow() => g => { r = self.cell.read(Tracked(&g)); });
        r
    }
    pub fn hi(&self, a: impl Sized, b: impl Sized) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(b);
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
    pub fn ha<S: Tr2<[u8; 2]>>(&self, d: S::A) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(d);
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
    pub fn hd<S: Tr2<Box<dyn Z>>>(&self, d: S::A) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(d);
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
}
} // verus!
"#,
                &[],
            ),
            (
                "liba",
                None,
                r#"use vstd::prelude::*;
use libb::*;
verus! {
pub fn via_i(h: &Holder, a: impl Sized, b: impl Sized) { h.hi(a, b); }
pub fn via_a<S: Tr2<[u8; 2]>>(h: &Holder, d: S::A) { h.ha::<S>(d); }
pub fn via_d<S: Tr2<Box<dyn Z>>>(h: &Holder, d: S::A) { h.hd::<S>(d); }
pub fn own_i(a: impl Sized, b: impl Sized) { let h = Holder::new(); h.hi(a, b); }
pub fn own_a<S: Tr2<[u8; 2]>>(d: S::A) { let h = Holder::new(); h.ha::<S>(d); }
pub fn own_d<S: Tr2<Box<dyn Z>>>(d: S::A) { let h = Holder::new(); h.hd::<S>(d); }
} // verus!
"#,
                &[],
            ),
            (
                "user",
                None,
                r#"use vstd::prelude::*;
use libb::*;
use liba::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Q; pub struct Q8;
impl Tr2<[u8; 2]> for Q { type A = PanickingDrop; }
impl Tr2<[u8; 2]> for Q8 { type A = u8; }
impl Tr2<Box<dyn Z>> for Q { type A = PanickingDrop; }
impl Tr2<Box<dyn Z>> for Q8 { type A = u8; }
pub fn go(h: &Holder, d: PanickingDrop) { via_i(h, d, 1u8); }
} // verus!
fn main() { let h = Holder::new(); let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { go(&h, PanickingDrop(1)); })); println!("caught panic: {} get() = {}", r.is_err(), h.get()); }
"#,
                &[],
            ),
        ],
    );
    assert!(result.is_ok(), "expected Ok: {:?}", result.err().map(|e| e.errors));
}

#[test]
fn imported_block_drop_after_block_own_holder() {
    // the same, through a function that makes the holder
    let result = verify_crates_with_options(
        "imported_block_drop_after_block_own_holder",
        vec![
            (
                "libb",
                None,
                r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
verus! {
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub trait Z {}
pub trait Tr2<X> { type A; }
impl Holder {
    #[verifier::type_invariant] closed spec fn wf(&self) -> bool { self.inv@.constant() == self.cell.id() }
    pub fn new() -> (h: Holder) {
        let (cell, Tracked(perm)) = PCell::new(1u32);
        let tracked inv = LocalInvariant::<vstd::cell::CellId, PointsTo<u32>, Pred>::new(cell.id(), perm, 0int);
        Holder { cell, inv: Tracked(inv) }
    }
    pub fn get(&self) -> (r: u32) ensures r > 0 {
        proof { use_type_invariant(self); }
        let r;
        open_local_invariant!(self.inv.borrow() => g => { r = self.cell.read(Tracked(&g)); });
        r
    }
    pub fn hi(&self, a: impl Sized, b: impl Sized) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(b);
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
    pub fn ha<S: Tr2<[u8; 2]>>(&self, d: S::A) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(d);
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
    pub fn hd<S: Tr2<Box<dyn Z>>>(&self, d: S::A) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(d);
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
}
} // verus!
"#,
                &[],
            ),
            (
                "liba",
                None,
                r#"use vstd::prelude::*;
use libb::*;
verus! {
pub fn via_i(h: &Holder, a: impl Sized, b: impl Sized) { h.hi(a, b); }
pub fn via_a<S: Tr2<[u8; 2]>>(h: &Holder, d: S::A) { h.ha::<S>(d); }
pub fn via_d<S: Tr2<Box<dyn Z>>>(h: &Holder, d: S::A) { h.hd::<S>(d); }
pub fn own_i(a: impl Sized, b: impl Sized) { let h = Holder::new(); h.hi(a, b); }
pub fn own_a<S: Tr2<[u8; 2]>>(d: S::A) { let h = Holder::new(); h.ha::<S>(d); }
pub fn own_d<S: Tr2<Box<dyn Z>>>(d: S::A) { let h = Holder::new(); h.hd::<S>(d); }
} // verus!
"#,
                &[],
            ),
            (
                "user",
                None,
                r#"use vstd::prelude::*;
use libb::*;
use liba::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Q; pub struct Q8;
impl Tr2<[u8; 2]> for Q { type A = PanickingDrop; }
impl Tr2<[u8; 2]> for Q8 { type A = u8; }
impl Tr2<Box<dyn Z>> for Q { type A = PanickingDrop; }
impl Tr2<Box<dyn Z>> for Q8 { type A = u8; }
pub fn go(h: &Holder, d: PanickingDrop) { own_i(d, 1u8); }
} // verus!
fn main() { let h = Holder::new(); let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { go(&h, PanickingDrop(1)); })); println!("caught panic: {} get() = {}", r.is_err(), h.get()); }
"#,
                &[],
            ),
        ],
    );
    assert!(result.is_ok(), "expected Ok: {:?}", result.err().map(|e| e.errors));
}

#[test]
fn imported_block_drop_in_block() {
    // the generic imported function drops the other argument in its invariant block
    let result = verify_crates_with_options(
        "imported_block_drop_in_block",
        vec![
            (
                "libb",
                None,
                r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
verus! {
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub trait Z {}
pub trait Tr2<X> { type A; }
impl Holder {
    #[verifier::type_invariant] closed spec fn wf(&self) -> bool { self.inv@.constant() == self.cell.id() }
    pub fn new() -> (h: Holder) {
        let (cell, Tracked(perm)) = PCell::new(1u32);
        let tracked inv = LocalInvariant::<vstd::cell::CellId, PointsTo<u32>, Pred>::new(cell.id(), perm, 0int);
        Holder { cell, inv: Tracked(inv) }
    }
    pub fn get(&self) -> (r: u32) ensures r > 0 {
        proof { use_type_invariant(self); }
        let r;
        open_local_invariant!(self.inv.borrow() => g => { r = self.cell.read(Tracked(&g)); });
        r
    }
    pub fn hi(&self, a: impl Sized, b: impl Sized) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(b);
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
    pub fn ha<S: Tr2<[u8; 2]>>(&self, d: S::A) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(d);
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
    pub fn hd<S: Tr2<Box<dyn Z>>>(&self, d: S::A) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(d);
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
}
} // verus!
"#,
                &[],
            ),
            (
                "liba",
                None,
                r#"use vstd::prelude::*;
use libb::*;
verus! {
pub fn via_i(h: &Holder, a: impl Sized, b: impl Sized) { h.hi(a, b); }
pub fn via_a<S: Tr2<[u8; 2]>>(h: &Holder, d: S::A) { h.ha::<S>(d); }
pub fn via_d<S: Tr2<Box<dyn Z>>>(h: &Holder, d: S::A) { h.hd::<S>(d); }
pub fn own_i(a: impl Sized, b: impl Sized) { let h = Holder::new(); h.hi(a, b); }
pub fn own_a<S: Tr2<[u8; 2]>>(d: S::A) { let h = Holder::new(); h.ha::<S>(d); }
pub fn own_d<S: Tr2<Box<dyn Z>>>(d: S::A) { let h = Holder::new(); h.hd::<S>(d); }
} // verus!
"#,
                &[],
            ),
            (
                "user",
                None,
                r#"use vstd::prelude::*;
use libb::*;
use liba::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Q; pub struct Q8;
impl Tr2<[u8; 2]> for Q { type A = PanickingDrop; }
impl Tr2<[u8; 2]> for Q8 { type A = u8; }
impl Tr2<Box<dyn Z>> for Q { type A = PanickingDrop; }
impl Tr2<Box<dyn Z>> for Q8 { type A = u8; }
pub fn go(h: &Holder, d: PanickingDrop) { via_i(h, 1u8, d); }
} // verus!
fn main() { let h = Holder::new(); let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { go(&h, PanickingDrop(1)); })); println!("caught panic: {} get() = {}", r.is_err(), h.get()); }
"#,
                &[],
            ),
        ],
    );
    match result {
        Err(err) => assert_any_vir_error_msg(
            err,
            "this may drop a `PanickingDrop`, whose `Drop` impl is not verified",
        ),
        Ok(_) => panic!("expected an error"),
    }
}

#[test]
fn imported_block_trait_method_drop_after_block() {
    // a generic method of a trait impl drops an argument after its invariant block
    let result = verify_crates_with_options(
        "imported_block_trait_method_drop_after_block",
        vec![
            (
                "libb",
                None,
                r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
verus! {
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub trait Z {}
pub trait Tr2<X: ?Sized> { type A; }
pub trait TrU<const C: u128> { type A; }
pub trait TrI<const C: i8> { type A; }
pub trait Hv<U, V> { fn h<T>(&self, t: T, u: U, v: V); }
pub trait Run<X: ?Sized> { fn run<T>(&self, d: T); }
impl Holder {
    #[verifier::type_invariant] closed spec fn wf(&self) -> bool { self.inv@.constant() == self.cell.id() }
    pub fn new() -> (h: Holder) {
        let (cell, Tracked(perm)) = PCell::new(1u32);
        let tracked inv = LocalInvariant::<vstd::cell::CellId, PointsTo<u32>, Pred>::new(cell.id(), perm, 0int);
        Holder { cell, inv: Tracked(inv) }
    }
    pub fn get(&self) -> (r: u32) ensures r > 0 {
        proof { use_type_invariant(self); }
        let r;
        open_local_invariant!(self.inv.borrow() => g => { r = self.cell.read(Tracked(&g)); });
        r
    }
    pub fn hu<S: TrU<{340282366920938463463374607431768211455u128}>>(&self, d: S::A) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(d);
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
    pub fn hi<S: TrI<{-1}>>(&self, d: S::A) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(d);
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
    pub fn ha<T, S: Tr2<[T; 1]>>(&self, d: S::A) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(d);
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
}
impl<U, V> Hv<U, V> for Holder { fn h<T>(&self, t: T, u: U, v: V) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(v);
            self.cell.write(Tracked(&mut g), 1u32);
        });
} }
impl Run<Box<dyn Z + Send>> for Holder { fn run<T>(&self, d: T) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(d);
            self.cell.write(Tracked(&mut g), 1u32);
        });
} }
} // verus!
"#,
                &[],
            ),
            (
                "liba",
                None,
                r#"use vstd::prelude::*;
use libb::*;
verus! {
pub fn via_u<S: TrU<{340282366920938463463374607431768211455u128}>>(h: &Holder, d: S::A) { h.hu::<S>(d); }
pub fn via_i<S: TrI<{-1}>>(h: &Holder, d: S::A) { h.hi::<S>(d); }
pub fn via_a<T, S: Tr2<[T; 1]>>(h: &Holder, d: S::A) { h.ha::<T, S>(d); }
pub fn via_hv<U, V, T>(h: &Holder, t: T, u: U, v: V) { Hv::<U, V>::h::<T>(h, t, u, v); }
pub fn via_run<R: Run<Box<dyn Z + Send>>, T>(r: &R, d: T) { r.run(d); }
} // verus!
"#,
                &[],
            ),
            (
                "user",
                None,
                r#"use vstd::prelude::*;
use libb::*;
use liba::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Q; pub struct Q8;

pub fn go(h: &Holder, d: PanickingDrop) { via_hv::<PanickingDrop, u8, u8>(h, 1u8, d, 3u8); }
} // verus!
fn main() { let h = Holder::new(); let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { go(&h, PanickingDrop(1)); })); println!("caught panic: {} get() = {}", r.is_err(), h.get()); }
"#,
                &[],
            ),
        ],
    );
    assert!(result.is_ok(), "expected Ok: {:?}", result.err().map(|e| e.errors));
}

#[test]
fn imported_block_trait_method_drop_in_block() {
    // the same method drops the other argument in its invariant block
    let result = verify_crates_with_options(
        "imported_block_trait_method_drop_in_block",
        vec![
            (
                "libb",
                None,
                r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
verus! {
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub trait Z {}
pub trait Tr2<X: ?Sized> { type A; }
pub trait TrU<const C: u128> { type A; }
pub trait TrI<const C: i8> { type A; }
pub trait Hv<U, V> { fn h<T>(&self, t: T, u: U, v: V); }
pub trait Run<X: ?Sized> { fn run<T>(&self, d: T); }
impl Holder {
    #[verifier::type_invariant] closed spec fn wf(&self) -> bool { self.inv@.constant() == self.cell.id() }
    pub fn new() -> (h: Holder) {
        let (cell, Tracked(perm)) = PCell::new(1u32);
        let tracked inv = LocalInvariant::<vstd::cell::CellId, PointsTo<u32>, Pred>::new(cell.id(), perm, 0int);
        Holder { cell, inv: Tracked(inv) }
    }
    pub fn get(&self) -> (r: u32) ensures r > 0 {
        proof { use_type_invariant(self); }
        let r;
        open_local_invariant!(self.inv.borrow() => g => { r = self.cell.read(Tracked(&g)); });
        r
    }
    pub fn hu<S: TrU<{340282366920938463463374607431768211455u128}>>(&self, d: S::A) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(d);
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
    pub fn hi<S: TrI<{-1}>>(&self, d: S::A) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(d);
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
    pub fn ha<T, S: Tr2<[T; 1]>>(&self, d: S::A) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(d);
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
}
impl<U, V> Hv<U, V> for Holder { fn h<T>(&self, t: T, u: U, v: V) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(v);
            self.cell.write(Tracked(&mut g), 1u32);
        });
} }
impl Run<Box<dyn Z + Send>> for Holder { fn run<T>(&self, d: T) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(d);
            self.cell.write(Tracked(&mut g), 1u32);
        });
} }
} // verus!
"#,
                &[],
            ),
            (
                "liba",
                None,
                r#"use vstd::prelude::*;
use libb::*;
verus! {
pub fn via_u<S: TrU<{340282366920938463463374607431768211455u128}>>(h: &Holder, d: S::A) { h.hu::<S>(d); }
pub fn via_i<S: TrI<{-1}>>(h: &Holder, d: S::A) { h.hi::<S>(d); }
pub fn via_a<T, S: Tr2<[T; 1]>>(h: &Holder, d: S::A) { h.ha::<T, S>(d); }
pub fn via_hv<U, V, T>(h: &Holder, t: T, u: U, v: V) { Hv::<U, V>::h::<T>(h, t, u, v); }
pub fn via_run<R: Run<Box<dyn Z + Send>>, T>(r: &R, d: T) { r.run(d); }
} // verus!
"#,
                &[],
            ),
            (
                "user",
                None,
                r#"use vstd::prelude::*;
use libb::*;
use liba::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Q; pub struct Q8;

pub fn go(h: &Holder, d: PanickingDrop) { via_hv::<u8, PanickingDrop, u8>(h, 1u8, 2u8, d); }
} // verus!
fn main() { let h = Holder::new(); let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { go(&h, PanickingDrop(1)); })); println!("caught panic: {} get() = {}", r.is_err(), h.get()); }
"#,
                &[],
            ),
        ],
    );
    match result {
        Err(err) => assert_any_vir_error_msg(
            err,
            "this may drop a `PanickingDrop`, whose `Drop` impl is not verified",
        ),
        Ok(_) => panic!("expected an error"),
    }
}

#[test]
fn imported_block_two_crates() {
    // the imported function drops its second argument in its invariant block
    let result = verify_crates_with_options(
        "imported_block_two_crates",
        vec![
            (
                "b6_lib",
                None,
                r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
verus! {
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub trait Z {}
pub trait Tr2<X> { type A; }
impl Holder {
    #[verifier::type_invariant] closed spec fn wf(&self) -> bool { self.inv@.constant() == self.cell.id() }
    pub fn new() -> (h: Holder) {
        let (cell, Tracked(perm)) = PCell::new(1u32);
        let tracked inv = LocalInvariant::<vstd::cell::CellId, PointsTo<u32>, Pred>::new(cell.id(), perm, 0int);
        Holder { cell, inv: Tracked(inv) }
    }
    pub fn get(&self) -> (r: u32) ensures r > 0 {
        proof { use_type_invariant(self); }
        let r;
        open_local_invariant!(self.inv.borrow() => g => { r = self.cell.read(Tracked(&g)); });
        r
    }
    pub fn hi(&self, a: impl Sized, b: impl Sized) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(b);
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
    pub fn ha<S: Tr2<[u8; 2]>>(&self, d: S::A) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(d);
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
    pub fn hd<S: Tr2<Box<dyn Z>>>(&self, d: S::A) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(d);
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
}
} // verus!
"#,
                &[],
            ),
            (
                "main",
                None,
                r#"use vstd::prelude::*;
use b6_lib::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Q; pub struct Q8;
impl Tr2<[u8; 2]> for Q { type A = PanickingDrop; }
impl Tr2<[u8; 2]> for Q8 { type A = u8; }
impl Tr2<Box<dyn Z>> for Q { type A = PanickingDrop; }
impl Tr2<Box<dyn Z>> for Q8 { type A = u8; }
pub fn go(h: &Holder, d: PanickingDrop) { h.hi(1u8, d); }
} // verus!
fn main() { let h = Holder::new(); let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { go(&h, PanickingDrop(1)); })); println!("caught panic: {} get() = {}", r.is_err(), h.get()); }
"#,
                &[],
            ),
        ],
    );
    match result {
        Err(err) => assert_any_vir_error_msg(
            err,
            "this may drop a `PanickingDrop`, whose `Drop` impl is not verified",
        ),
        Ok(_) => panic!("expected an error"),
    }
}

#[test]
fn imported_block_two_crates_control() {
    // the imported function drops its first argument after its invariant block
    let result = verify_crates_with_options(
        "imported_block_two_crates_control",
        vec![
            (
                "b6_lib",
                None,
                r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
verus! {
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub trait Z {}
pub trait Tr2<X> { type A; }
impl Holder {
    #[verifier::type_invariant] closed spec fn wf(&self) -> bool { self.inv@.constant() == self.cell.id() }
    pub fn new() -> (h: Holder) {
        let (cell, Tracked(perm)) = PCell::new(1u32);
        let tracked inv = LocalInvariant::<vstd::cell::CellId, PointsTo<u32>, Pred>::new(cell.id(), perm, 0int);
        Holder { cell, inv: Tracked(inv) }
    }
    pub fn get(&self) -> (r: u32) ensures r > 0 {
        proof { use_type_invariant(self); }
        let r;
        open_local_invariant!(self.inv.borrow() => g => { r = self.cell.read(Tracked(&g)); });
        r
    }
    pub fn hi(&self, a: impl Sized, b: impl Sized) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(b);
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
    pub fn ha<S: Tr2<[u8; 2]>>(&self, d: S::A) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(d);
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
    pub fn hd<S: Tr2<Box<dyn Z>>>(&self, d: S::A) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(d);
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
}
} // verus!
"#,
                &[],
            ),
            (
                "main",
                None,
                r#"use vstd::prelude::*;
use b6_lib::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Q; pub struct Q8;
impl Tr2<[u8; 2]> for Q { type A = PanickingDrop; }
impl Tr2<[u8; 2]> for Q8 { type A = u8; }
impl Tr2<Box<dyn Z>> for Q { type A = PanickingDrop; }
impl Tr2<Box<dyn Z>> for Q8 { type A = u8; }
pub fn go(h: &Holder, d: PanickingDrop) { h.hi(d, 1u8); }
} // verus!
fn main() { let h = Holder::new(); let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { go(&h, PanickingDrop(1)); })); println!("caught panic: {} get() = {}", r.is_err(), h.get()); }
"#,
                &[],
            ),
        ],
    );
    assert!(result.is_ok(), "expected Ok: {:?}", result.err().map(|e| e.errors));
}

#[test]
fn bottom_library_through_middle_only() {
    // the third crate imports only the middle library, whose generic function calls one of the bottom library
    let result = verify_crates_with_options(
        "bottom_library_through_middle_only",
        vec![
            (
                "libb",
                None,
                r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
verus! {
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub trait Tr { type A; }
impl Holder {
    #[verifier::type_invariant] closed spec fn wf(&self) -> bool { self.inv@.constant() == self.cell.id() }
    pub fn new() -> (h: Holder) {
        let (cell, Tracked(perm)) = PCell::new(1u32);
        let tracked inv = LocalInvariant::<vstd::cell::CellId, PointsTo<u32>, Pred>::new(cell.id(), perm, 0int);
        Holder { cell, inv: Tracked(inv) }
    }
    pub fn get(&self) -> (r: u32) ensures r > 0 {
        proof { use_type_invariant(self); }
        let r;
        open_local_invariant!(self.inv.borrow() => g => { r = self.cell.read(Tracked(&g)); });
        r
    }
    pub fn h<T>(&self, d: T) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(d);
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
    pub fn hp<S: Tr>(&self, d: S::A) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(d);
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
}
} // verus!
"#,
                &[],
            ),
            (
                "liba",
                None,
                r#"use vstd::prelude::*;
use libb::*;
verus! {
pub fn via<T>(h: &Holder, d: T) { h.h(d); }
pub fn viap<S: Tr>(h: &Holder, d: S::A) { h.hp::<S>(d); }
pub fn via_own<T>(d: T) { let h = Holder::new(); h.h(d); }
} // verus!
"#,
                &[],
            ),
            (
                "user",
                Some(vec!["liba"]),
                r#"use vstd::prelude::*;
use liba::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub fn go(d: PanickingDrop) { via_own(d); }
} // verus!
fn main() { let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { go(PanickingDrop(1)); })); println!("caught panic: {}", r.is_err()); }
"#,
                &[],
            ),
        ],
    );
    match result {
        Err(err) => assert_any_vir_error_msg(
            err,
            "this may drop a `PanickingDrop`, whose `Drop` impl is not verified",
        ),
        Ok(_) => panic!("expected an error"),
    }
}

#[test]
fn bottom_library_through_middle() {
    // the same, the third crate imports both libraries
    let result = verify_crates_with_options(
        "bottom_library_through_middle",
        vec![
            (
                "libb",
                None,
                r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
verus! {
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub trait Tr { type A; }
impl Holder {
    #[verifier::type_invariant] closed spec fn wf(&self) -> bool { self.inv@.constant() == self.cell.id() }
    pub fn new() -> (h: Holder) {
        let (cell, Tracked(perm)) = PCell::new(1u32);
        let tracked inv = LocalInvariant::<vstd::cell::CellId, PointsTo<u32>, Pred>::new(cell.id(), perm, 0int);
        Holder { cell, inv: Tracked(inv) }
    }
    pub fn get(&self) -> (r: u32) ensures r > 0 {
        proof { use_type_invariant(self); }
        let r;
        open_local_invariant!(self.inv.borrow() => g => { r = self.cell.read(Tracked(&g)); });
        r
    }
    pub fn h<T>(&self, d: T) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(d);
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
    pub fn hp<S: Tr>(&self, d: S::A) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(d);
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
}
} // verus!
"#,
                &[],
            ),
            (
                "liba",
                None,
                r#"use vstd::prelude::*;
use libb::*;
verus! {
pub fn via<T>(h: &Holder, d: T) { h.h(d); }
pub fn viap<S: Tr>(h: &Holder, d: S::A) { h.hp::<S>(d); }
pub fn via_own<T>(d: T) { let h = Holder::new(); h.h(d); }
} // verus!
"#,
                &[],
            ),
            (
                "user",
                None,
                r#"use vstd::prelude::*;
use liba::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub fn go(d: PanickingDrop) { via_own(d); }
} // verus!
fn main() { let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { go(PanickingDrop(1)); })); println!("caught panic: {}", r.is_err()); }
"#,
                &[],
            ),
        ],
    );
    match result {
        Err(err) => assert_any_vir_error_msg(
            err,
            "this may drop a `PanickingDrop`, whose `Drop` impl is not verified",
        ),
        Ok(_) => panic!("expected an error"),
    }
}

#[test]
fn function_of_crate_without_drop_check() {
    // a non-generic `no_unwind` function of a crate built without the drop check is followed, not trusted
    let result = verify_crates_with_options(
        "function_of_crate_without_drop_check",
        vec![
            (
                "n3_lib",
                None,
                r#"use vstd::prelude::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
pub fn eat_p(p: PanickingDrop) opens_invariants none no_unwind { }
} // verus!
"#,
                &["--no-check-drops"],
            ),
            (
                "main",
                None,
                r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
use n3_lib::*;
verus! {
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
impl Holder {
    #[verifier::type_invariant] spec fn wf(&self) -> bool { self.inv@.constant() == self.cell.id() }
    pub fn new() -> (h: Holder) {
        let (cell, Tracked(perm)) = PCell::new(1u32);
        let tracked inv = LocalInvariant::<vstd::cell::CellId, PointsTo<u32>, Pred>::new(cell.id(), perm, 0int);
        Holder { cell, inv: Tracked(inv) }
    }
    pub fn get(&self) -> (r: u32) ensures r > 0 {
        proof { use_type_invariant(self); }
        let r;
        open_local_invariant!(self.inv.borrow() => g => { r = self.cell.read(Tracked(&g)); });
        r
    }
    pub fn go(&self) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat_p(mkp());
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(); }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#,
                &[],
            ),
        ],
    );
    match result {
        Err(err) => assert_any_vir_error_msg(
            err,
            "this calls `n3_lib::eat_p`, which may drop a `n3_lib::PanickingDrop`",
        ),
        Ok(_) => panic!("expected an error"),
    }
}

#[test]
fn function_of_crate_without_lifetime_checks() {
    // the same, the crate built with `--no-lifetime`
    let result = verify_crates_with_options(
        "function_of_crate_without_lifetime_checks",
        vec![
            (
                "n3_lib",
                None,
                r#"use vstd::prelude::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
pub fn eat_p(p: PanickingDrop) opens_invariants none no_unwind { }
} // verus!
"#,
                &["--no-lifetime"],
            ),
            (
                "main",
                None,
                r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
use n3_lib::*;
verus! {
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
impl Holder {
    #[verifier::type_invariant] spec fn wf(&self) -> bool { self.inv@.constant() == self.cell.id() }
    pub fn new() -> (h: Holder) {
        let (cell, Tracked(perm)) = PCell::new(1u32);
        let tracked inv = LocalInvariant::<vstd::cell::CellId, PointsTo<u32>, Pred>::new(cell.id(), perm, 0int);
        Holder { cell, inv: Tracked(inv) }
    }
    pub fn get(&self) -> (r: u32) ensures r > 0 {
        proof { use_type_invariant(self); }
        let r;
        open_local_invariant!(self.inv.borrow() => g => { r = self.cell.read(Tracked(&g)); });
        r
    }
    pub fn go(&self) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat_p(mkp());
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(); }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#,
                &[],
            ),
        ],
    );
    match result {
        Err(err) => assert_any_vir_error_msg(
            err,
            "this calls `n3_lib::eat_p`, which may drop a `n3_lib::PanickingDrop`",
        ),
        Ok(_) => panic!("expected an error"),
    }
}

#[test]
fn function_of_crate_without_drop_check_control() {
    // the same with a `u8` argument
    let result = verify_crates_with_options(
        "function_of_crate_without_drop_check_control",
        vec![
            (
                "n3c_lib",
                None,
                r#"use vstd::prelude::*;
verus! {
pub fn eat_u(p: u8) opens_invariants none no_unwind { }
} // verus!
"#,
                &["--no-check-drops"],
            ),
            (
                "main",
                None,
                r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
use n3c_lib::*;
verus! {
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
impl Holder {
    #[verifier::type_invariant] spec fn wf(&self) -> bool { self.inv@.constant() == self.cell.id() }
    pub fn new() -> (h: Holder) {
        let (cell, Tracked(perm)) = PCell::new(1u32);
        let tracked inv = LocalInvariant::<vstd::cell::CellId, PointsTo<u32>, Pred>::new(cell.id(), perm, 0int);
        Holder { cell, inv: Tracked(inv) }
    }
    pub fn get(&self) -> (r: u32) ensures r > 0 {
        proof { use_type_invariant(self); }
        let r;
        open_local_invariant!(self.inv.borrow() => g => { r = self.cell.read(Tracked(&g)); });
        r
    }
    pub fn go(&self) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat_u(1u8);
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(); }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#,
                &[],
            ),
        ],
    );
    assert!(result.is_ok(), "expected Ok: {:?}", result.err().map(|e| e.errors));
}

#[test]
fn unverified_drop_impl_of_imported_crate_generic() {
    // an unverified `Drop` impl of a crate that Verus built is distrusted here too (dropped in an instance of a generic `no_unwind` function)
    let result = verify_crates_with_options(
        "unverified_drop_impl_of_imported_crate_generic",
        vec![
            (
                "ud_lib",
                None,
                r#"use vstd::prelude::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
} // verus!
"#,
                &[],
            ),
            (
                "main",
                None,
                r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
use ud_lib::*;
verus! {
pub fn eat<T>(t: T) opens_invariants none no_unwind { }
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
impl Holder {
    #[verifier::type_invariant] spec fn wf(&self) -> bool { self.inv@.constant() == self.cell.id() }
    pub fn new() -> (h: Holder) {
        let (cell, Tracked(perm)) = PCell::new(1u32);
        let tracked inv = LocalInvariant::<vstd::cell::CellId, PointsTo<u32>, Pred>::new(cell.id(), perm, 0int);
        Holder { cell, inv: Tracked(inv) }
    }
    pub fn get(&self) -> (r: u32) ensures r > 0 {
        proof { use_type_invariant(self); }
        let r;
        open_local_invariant!(self.inv.borrow() => g => { r = self.cell.read(Tracked(&g)); });
        r
    }
    pub fn go(&self) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(mkp());
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(); }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#,
                &[],
            ),
        ],
    );
    match result {
        Err(err) => assert_any_vir_error_msg(
            err,
            "this may drop a `ud_lib::PanickingDrop`, whose `Drop` impl is not verified",
        ),
        Ok(_) => panic!("expected an error"),
    }
}

#[test]
fn unverified_drop_impl_of_imported_crate() {
    // the same, dropped in the invariant block
    let result = verify_crates_with_options(
        "unverified_drop_impl_of_imported_crate",
        vec![
            (
                "ud_lib",
                None,
                r#"use vstd::prelude::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
} // verus!
"#,
                &[],
            ),
            (
                "main",
                None,
                r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
use ud_lib::*;
verus! {
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
impl Holder {
    #[verifier::type_invariant] spec fn wf(&self) -> bool { self.inv@.constant() == self.cell.id() }
    pub fn new() -> (h: Holder) {
        let (cell, Tracked(perm)) = PCell::new(1u32);
        let tracked inv = LocalInvariant::<vstd::cell::CellId, PointsTo<u32>, Pred>::new(cell.id(), perm, 0int);
        Holder { cell, inv: Tracked(inv) }
    }
    pub fn get(&self) -> (r: u32) ensures r > 0 {
        proof { use_type_invariant(self); }
        let r;
        open_local_invariant!(self.inv.borrow() => g => { r = self.cell.read(Tracked(&g)); });
        r
    }
    pub fn go(&self) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            { let p = mkp(); };
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(); }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#,
                &[],
            ),
        ],
    );
    match result {
        Err(err) => assert_any_vir_error_msg(
            err,
            "this may drop a `ud_lib::PanickingDrop`, whose `Drop` impl is not verified",
        ),
        Ok(_) => panic!("expected an error"),
    }
}

#[test]
fn unverified_drop_impl_of_imported_crate_control() {
    // the type of the imported crate has no `Drop` impl
    let result = verify_crates_with_options(
        "unverified_drop_impl_of_imported_crate_control",
        vec![
            (
                "udc_lib",
                None,
                r#"use vstd::prelude::*;
pub struct NoDrop(pub u8);
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExNoDrop(NoDrop);
#[verifier::external_body] pub fn mkp() -> (p: NoDrop) opens_invariants none no_unwind { NoDrop(1) }
} // verus!
"#,
                &[],
            ),
            (
                "main",
                None,
                r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
use udc_lib::*;
verus! {
pub fn eat<T>(t: T) opens_invariants none no_unwind { }
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
impl Holder {
    #[verifier::type_invariant] spec fn wf(&self) -> bool { self.inv@.constant() == self.cell.id() }
    pub fn new() -> (h: Holder) {
        let (cell, Tracked(perm)) = PCell::new(1u32);
        let tracked inv = LocalInvariant::<vstd::cell::CellId, PointsTo<u32>, Pred>::new(cell.id(), perm, 0int);
        Holder { cell, inv: Tracked(inv) }
    }
    pub fn get(&self) -> (r: u32) ensures r > 0 {
        proof { use_type_invariant(self); }
        let r;
        open_local_invariant!(self.inv.borrow() => g => { r = self.cell.read(Tracked(&g)); });
        r
    }
    pub fn go(&self) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(mkp());
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(); }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#,
                &[],
            ),
        ],
    );
    assert!(result.is_ok(), "expected Ok: {:?}", result.err().map(|e| e.errors));
}

#[test]
fn dyn_vtable_and_call_in_crates_that_do_not_import_each_other() {
    // four crates: the trait in `t_a`, a vtable made in a function of `t_b`, a call through `dyn` in an invariant block in `t_c`, and `y_d` imports all three; `t_b` and `t_c` do not import each other
    let result = verify_crates_with_options(
        "dyn_vtable_and_call_in_crates_that_do_not_import_each_other",
        vec![
            (
                "t_a",
                Some(vec![]),
                r#"use vstd::prelude::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
pub trait Tr { fn clear(&mut self) opens_invariants none no_unwind; }
pub struct W<T> { pub v: Option<T> }
impl<T> Tr for W<T> { fn clear(&mut self) { self.v = None; } }
} // verus!
"#,
                &[],
            ),
            (
                "t_b",
                Some(vec!["t_a"]),
                r#"use vstd::prelude::*;
use t_a::*;
verus! {
pub fn mkw() -> W<PanickingDrop> { W { v: Some(mkp()) } }
pub fn mkdyn(w: &mut W<PanickingDrop>) -> &mut dyn Tr { w }
} // verus!
"#,
                &[],
            ),
            (
                "t_c",
                Some(vec!["t_a"]),
                r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
use t_a::*;
verus! {
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
impl Holder {
    #[verifier::type_invariant] closed spec fn wf(&self) -> bool { self.inv@.constant() == self.cell.id() }
    pub fn new() -> (h: Holder) {
        let (cell, Tracked(perm)) = PCell::new(1u32);
        let tracked inv = LocalInvariant::<vstd::cell::CellId, PointsTo<u32>, Pred>::new(cell.id(), perm, 0int);
        Holder { cell, inv: Tracked(inv) }
    }
    pub fn get(&self) -> (r: u32) ensures r > 0 {
        proof { use_type_invariant(self); }
        let r;
        open_local_invariant!(self.inv.borrow() => g => { r = self.cell.read(Tracked(&g)); });
        r
    }
    pub fn zap(&self, d: &mut dyn Tr) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            d.clear();
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
}
} // verus!
"#,
                &[],
            ),
            (
                "y_d",
                None,
                r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
use t_a::*; use t_b::*; use t_c::*;
verus! {
pub fn go(h: &Holder) { let mut w = mkw(); let d = mkdyn(&mut w); h.zap(d); }
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { go(&h); }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#,
                &[],
            ),
        ],
    );
    match result {
        Err(err) => assert_any_vir_error_msg(err, "neither crate imports the other"),
        Ok(_) => panic!("expected an error"),
    }
}

#[test]
fn dyn_vtable_and_call_in_crates_that_do_not_import_each_other_indirect() {
    // as above, but `y_d` reaches the vtable crate only through `t_e`, which imports `t_b`
    let result = verify_crates_with_options(
        "dyn_vtable_and_call_in_crates_that_do_not_import_each_other_indirect",
        vec![
            (
                "t_a",
                Some(vec![]),
                r#"use vstd::prelude::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
pub trait Tr { fn clear(&mut self) opens_invariants none no_unwind; }
pub struct W<T> { pub v: Option<T> }
impl<T> Tr for W<T> { fn clear(&mut self) { self.v = None; } }
} // verus!
"#,
                &[],
            ),
            (
                "t_b",
                Some(vec!["t_a"]),
                r#"use vstd::prelude::*;
use t_a::*;
verus! {
pub fn mkw() -> W<PanickingDrop> { W { v: Some(mkp()) } }
pub fn mkdyn(w: &mut W<PanickingDrop>) -> &mut dyn Tr { w }
} // verus!
"#,
                &[],
            ),
            (
                "t_c",
                Some(vec!["t_a"]),
                r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
use t_a::*;
verus! {
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
impl Holder {
    #[verifier::type_invariant] closed spec fn wf(&self) -> bool { self.inv@.constant() == self.cell.id() }
    pub fn new() -> (h: Holder) {
        let (cell, Tracked(perm)) = PCell::new(1u32);
        let tracked inv = LocalInvariant::<vstd::cell::CellId, PointsTo<u32>, Pred>::new(cell.id(), perm, 0int);
        Holder { cell, inv: Tracked(inv) }
    }
    pub fn get(&self) -> (r: u32) ensures r > 0 {
        proof { use_type_invariant(self); }
        let r;
        open_local_invariant!(self.inv.borrow() => g => { r = self.cell.read(Tracked(&g)); });
        r
    }
    pub fn zap(&self, d: &mut dyn Tr) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            d.clear();
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
}
} // verus!
"#,
                &[],
            ),
            (
                "t_e",
                Some(vec!["t_a", "t_b"]),
                r#"use vstd::prelude::*;
use t_a::*;
use t_b::*;
verus! {
pub fn mkw2() -> W<PanickingDrop> { mkw() }
pub fn mkdyn2(w: &mut W<PanickingDrop>) -> &mut dyn Tr { mkdyn(w) }
} // verus!
"#,
                &[],
            ),
            (
                "y_d",
                Some(vec!["t_a", "t_c", "t_e"]),
                r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
use t_a::*; use t_c::*; use t_e::*;
verus! {
pub fn go(h: &Holder) { let mut w = mkw2(); let d = mkdyn2(&mut w); h.zap(d); }
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { go(&h); }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#,
                &[],
            ),
        ],
    );
    match result {
        Err(err) => assert_any_vir_error_msg(err, "neither crate imports the other"),
        Ok(_) => panic!("expected an error"),
    }
}

#[test]
fn dyn_vtable_and_call_in_crates_that_do_not_import_each_other_no_drop_check() {
    // as the first, the vtable crate built without the drop check (`--no-verify`): its vtables are not known
    let result = verify_crates_with_options(
        "dyn_vtable_and_call_in_crates_that_do_not_import_each_other_no_drop_check",
        vec![
            (
                "t_a",
                Some(vec![]),
                r#"use vstd::prelude::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
pub trait Tr { fn clear(&mut self) opens_invariants none no_unwind; }
pub struct W<T> { pub v: Option<T> }
impl<T> Tr for W<T> { fn clear(&mut self) { self.v = None; } }
} // verus!
"#,
                &[],
            ),
            (
                "t_b",
                Some(vec!["t_a"]),
                r#"use vstd::prelude::*;
use t_a::*;
verus! {
pub fn mkw() -> W<PanickingDrop> { W { v: Some(mkp()) } }
pub fn mkdyn(w: &mut W<PanickingDrop>) -> &mut dyn Tr { w }
} // verus!
"#,
                &["--no-check-drops", "--no-verify"],
            ),
            (
                "t_c",
                Some(vec!["t_a"]),
                r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
use t_a::*;
verus! {
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
impl Holder {
    #[verifier::type_invariant] closed spec fn wf(&self) -> bool { self.inv@.constant() == self.cell.id() }
    pub fn new() -> (h: Holder) {
        let (cell, Tracked(perm)) = PCell::new(1u32);
        let tracked inv = LocalInvariant::<vstd::cell::CellId, PointsTo<u32>, Pred>::new(cell.id(), perm, 0int);
        Holder { cell, inv: Tracked(inv) }
    }
    pub fn get(&self) -> (r: u32) ensures r > 0 {
        proof { use_type_invariant(self); }
        let r;
        open_local_invariant!(self.inv.borrow() => g => { r = self.cell.read(Tracked(&g)); });
        r
    }
    pub fn zap(&self, d: &mut dyn Tr) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            d.clear();
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
}
} // verus!
"#,
                &[],
            ),
            (
                "y_d",
                None,
                r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
use t_a::*; use t_b::*; use t_c::*;
verus! {
pub fn go(h: &Holder) { let mut w = mkw(); let d = mkdyn(&mut w); h.zap(d); }
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { go(&h); }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#,
                &[],
            ),
        ],
    );
    match result {
        Err(err) => assert_any_vir_error_msg(
            err,
            "the drop check did not run on another crate that is imported",
        ),
        Ok(_) => panic!("expected an error"),
    }
}

#[test]
fn dyn_vtable_and_call_in_crates_that_do_not_import_each_other_control() {
    // control: the vtable method of `t_b` is safe
    let result = verify_crates_with_options(
        "dyn_vtable_and_call_in_crates_that_do_not_import_each_other_control",
        vec![
            (
                "t_a",
                Some(vec![]),
                r#"use vstd::prelude::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
pub trait Tr { fn clear(&mut self) opens_invariants none no_unwind; }
pub struct W<T> { pub v: Option<T> }
impl<T> Tr for W<T> { fn clear(&mut self) { self.v = None; } }
} // verus!
"#,
                &[],
            ),
            (
                "t_b",
                Some(vec!["t_a"]),
                r#"use vstd::prelude::*;
use t_a::*;
verus! {
pub fn mkw() -> W<u8> { W { v: Some(1u8) } }
pub fn mkdyn(w: &mut W<u8>) -> &mut dyn Tr { w }
} // verus!
"#,
                &[],
            ),
            (
                "t_c",
                Some(vec!["t_a"]),
                r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
use t_a::*;
verus! {
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
impl Holder {
    #[verifier::type_invariant] closed spec fn wf(&self) -> bool { self.inv@.constant() == self.cell.id() }
    pub fn new() -> (h: Holder) {
        let (cell, Tracked(perm)) = PCell::new(1u32);
        let tracked inv = LocalInvariant::<vstd::cell::CellId, PointsTo<u32>, Pred>::new(cell.id(), perm, 0int);
        Holder { cell, inv: Tracked(inv) }
    }
    pub fn get(&self) -> (r: u32) ensures r > 0 {
        proof { use_type_invariant(self); }
        let r;
        open_local_invariant!(self.inv.borrow() => g => { r = self.cell.read(Tracked(&g)); });
        r
    }
    pub fn zap(&self, d: &mut dyn Tr) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            d.clear();
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
}
} // verus!
"#,
                &[],
            ),
            (
                "y_d",
                None,
                r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
use t_a::*; use t_b::*; use t_c::*;
verus! {
pub fn go(h: &Holder) { let mut w = mkw(); let d = mkdyn(&mut w); h.zap(d); }
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { go(&h); }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#,
                &[],
            ),
        ],
    );
    assert!(result.is_ok(), "expected Ok: {:?}", result.err().map(|e| e.errors));
}

#[test]
fn invariant_block_of_generic_function_of_crate_without_drop_check() {
    // the invariant block of a generic function of a crate built with `--no-check-drops` is checked in the instance that the importing crate makes
    let result = verify_crates_with_options(
        "invariant_block_of_generic_function_of_crate_without_drop_check",
        vec![
            (
                "xb_lib",
                Some(vec![]),
                r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
#[macro_export]
macro_rules! call_eat { ($x:expr) => { eat_x($x) } }
#[macro_export]
macro_rules! call_eat_g { ($x:expr) => { { let tmp = $x; eat_x(tmp) } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
#[verifier::external_body] #[inline(always)] #[track_caller] pub fn eat_x<T>(t: T) opens_invariants none no_unwind { drop(t) }
pub fn eat<T>(t: T) opens_invariants none no_unwind { }
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }

impl Holder {
    #[verifier::type_invariant] closed spec fn wf(&self) -> bool { self.inv@.constant() == self.cell.id() }
    pub fn new() -> (h: Holder) {
        let (cell, Tracked(perm)) = PCell::new(1u32);
        let tracked inv = LocalInvariant::<vstd::cell::CellId, PointsTo<u32>, Pred>::new(cell.id(), perm, 0int);
        Holder { cell, inv: Tracked(inv) }
    }
    pub fn get(&self) -> (r: u32) ensures r > 0 {
        proof { use_type_invariant(self); }
        let r;
        open_local_invariant!(self.inv.borrow() => g => { r = self.cell.read(Tracked(&g)); });
        r
    }
    pub fn hi(&self, b: impl Sized) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(b);
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
}
} // verus!
"#,
                &["--no-check-drops"],
            ),
            (
                "main",
                None,
                r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
use xb_lib::*;
verus! {
pub fn go(h: &Holder) { h.hi(mkp()) }
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { go(&h); }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#,
                &[],
            ),
        ],
    );
    match result {
        Err(err) => assert_any_vir_error_msg(
            err,
            "this calls `xb_lib::eat`, which may drop a `xb_lib::PanickingDrop`",
        ),
        Ok(_) => panic!("expected an error"),
    }
}

#[test]
fn invariant_block_of_generic_function_of_crate_without_lifetime_checks() {
    // the invariant block of a generic function of a crate built with `--no-lifetime` is checked in the instance that the importing crate makes
    let result = verify_crates_with_options(
        "invariant_block_of_generic_function_of_crate_without_lifetime_checks",
        vec![
            (
                "xb_lib",
                Some(vec![]),
                r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
#[macro_export]
macro_rules! call_eat { ($x:expr) => { eat_x($x) } }
#[macro_export]
macro_rules! call_eat_g { ($x:expr) => { { let tmp = $x; eat_x(tmp) } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
#[verifier::external_body] #[inline(always)] #[track_caller] pub fn eat_x<T>(t: T) opens_invariants none no_unwind { drop(t) }
pub fn eat<T>(t: T) opens_invariants none no_unwind { }
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }

impl Holder {
    #[verifier::type_invariant] closed spec fn wf(&self) -> bool { self.inv@.constant() == self.cell.id() }
    pub fn new() -> (h: Holder) {
        let (cell, Tracked(perm)) = PCell::new(1u32);
        let tracked inv = LocalInvariant::<vstd::cell::CellId, PointsTo<u32>, Pred>::new(cell.id(), perm, 0int);
        Holder { cell, inv: Tracked(inv) }
    }
    pub fn get(&self) -> (r: u32) ensures r > 0 {
        proof { use_type_invariant(self); }
        let r;
        open_local_invariant!(self.inv.borrow() => g => { r = self.cell.read(Tracked(&g)); });
        r
    }
    pub fn hi(&self, b: impl Sized) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(b);
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
}
} // verus!
"#,
                &["--no-lifetime"],
            ),
            (
                "main",
                None,
                r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
use xb_lib::*;
verus! {
pub fn go(h: &Holder) { h.hi(mkp()) }
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { go(&h); }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#,
                &[],
            ),
        ],
    );
    match result {
        Err(err) => assert_any_vir_error_msg(
            err,
            "this calls `xb_lib::eat`, which may drop a `xb_lib::PanickingDrop`",
        ),
        Ok(_) => panic!("expected an error"),
    }
}

#[test]
fn invariant_block_of_generic_function_of_crate_without_verification() {
    // the invariant block of a generic function of a crate built with `--no-verify` is checked in the instance that the importing crate makes
    let result = verify_crates_with_options(
        "invariant_block_of_generic_function_of_crate_without_verification",
        vec![
            (
                "xb_lib",
                Some(vec![]),
                r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
#[macro_export]
macro_rules! call_eat { ($x:expr) => { eat_x($x) } }
#[macro_export]
macro_rules! call_eat_g { ($x:expr) => { { let tmp = $x; eat_x(tmp) } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
#[verifier::external_body] #[inline(always)] #[track_caller] pub fn eat_x<T>(t: T) opens_invariants none no_unwind { drop(t) }
pub fn eat<T>(t: T) opens_invariants none no_unwind { }
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }

impl Holder {
    #[verifier::type_invariant] closed spec fn wf(&self) -> bool { self.inv@.constant() == self.cell.id() }
    pub fn new() -> (h: Holder) {
        let (cell, Tracked(perm)) = PCell::new(1u32);
        let tracked inv = LocalInvariant::<vstd::cell::CellId, PointsTo<u32>, Pred>::new(cell.id(), perm, 0int);
        Holder { cell, inv: Tracked(inv) }
    }
    pub fn get(&self) -> (r: u32) ensures r > 0 {
        proof { use_type_invariant(self); }
        let r;
        open_local_invariant!(self.inv.borrow() => g => { r = self.cell.read(Tracked(&g)); });
        r
    }
    pub fn hi(&self, b: impl Sized) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(b);
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
}
} // verus!
"#,
                &["--no-verify"],
            ),
            (
                "main",
                None,
                r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
use xb_lib::*;
verus! {
pub fn go(h: &Holder) { h.hi(mkp()) }
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { go(&h); }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#,
                &[],
            ),
        ],
    );
    match result {
        Err(err) => assert_any_vir_error_msg(
            err,
            "this calls `xb_lib::eat`, which may drop a `xb_lib::PanickingDrop`",
        ),
        Ok(_) => panic!("expected an error"),
    }
}

#[test]
fn invariant_block_of_generic_function_of_crate_without_drop_check_control() {
    // control: the drop comes after the block
    let result = verify_crates_with_options(
        "invariant_block_of_generic_function_of_crate_without_drop_check_control",
        vec![
            (
                "xb_lib",
                Some(vec![]),
                r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
#[macro_export]
macro_rules! call_eat { ($x:expr) => { eat_x($x) } }
#[macro_export]
macro_rules! call_eat_g { ($x:expr) => { { let tmp = $x; eat_x(tmp) } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
#[verifier::external_body] #[inline(always)] #[track_caller] pub fn eat_x<T>(t: T) opens_invariants none no_unwind { drop(t) }
pub fn eat<T>(t: T) opens_invariants none no_unwind { }
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }

impl Holder {
    #[verifier::type_invariant] closed spec fn wf(&self) -> bool { self.inv@.constant() == self.cell.id() }
    pub fn new() -> (h: Holder) {
        let (cell, Tracked(perm)) = PCell::new(1u32);
        let tracked inv = LocalInvariant::<vstd::cell::CellId, PointsTo<u32>, Pred>::new(cell.id(), perm, 0int);
        Holder { cell, inv: Tracked(inv) }
    }
    pub fn get(&self) -> (r: u32) ensures r > 0 {
        proof { use_type_invariant(self); }
        let r;
        open_local_invariant!(self.inv.borrow() => g => { r = self.cell.read(Tracked(&g)); });
        r
    }
    pub fn hi(&self, b: impl Sized) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
}
} // verus!
"#,
                &["--no-check-drops"],
            ),
            (
                "main",
                None,
                r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
use xb_lib::*;
verus! {
pub fn go(h: &Holder) { h.hi(mkp()) }
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { go(&h); }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#,
                &[],
            ),
        ],
    );
    assert!(result.is_ok(), "expected Ok: {:?}", result.err().map(|e| e.errors));
}

#[test]
fn non_generic_function_of_crate_without_drop_check_param() {
    // the library was built without the drop check, and the importing crate calls its non-generic function: a non-generic function that takes the value and has the invariant block (its blocks are checked in the importing crate)
    let result = verify_crates_with_options(
        "non_generic_function_of_crate_without_drop_check_param",
        vec![
            (
                "xb_lib",
                None,
                r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
#[verifier::external_body] #[inline(always)] #[track_caller] pub fn eat_x<T>(t: T) opens_invariants none no_unwind { drop(t) }
pub fn eat<T>(t: T) opens_invariants none no_unwind { }
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }

impl Holder {
    #[verifier::type_invariant] closed spec fn wf(&self) -> bool { self.inv@.constant() == self.cell.id() }
    pub fn new() -> (h: Holder) {
        let (cell, Tracked(perm)) = PCell::new(1u32);
        let tracked inv = LocalInvariant::<vstd::cell::CellId, PointsTo<u32>, Pred>::new(cell.id(), perm, 0int);
        Holder { cell, inv: Tracked(inv) }
    }
    pub fn get(&self) -> (r: u32) ensures r > 0 {
        proof { use_type_invariant(self); }
        let r;
        open_local_invariant!(self.inv.borrow() => g => { r = self.cell.read(Tracked(&g)); });
        r
    }
    pub fn hi(&self, b: PanickingDrop) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(b);
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
}
} // verus!
"#,
                &["--no-check-drops"],
            ),
            (
                "main",
                None,
                r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
use xb_lib::*;
verus! {
pub fn go(h: &Holder) { h.hi(mkp()) }
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { go(&h); }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#,
                &[],
            ),
        ],
    );
    match result {
        Err(err) => assert_any_vir_error_msg(
            err,
            "this calls `xb_lib::eat`, which may drop a `xb_lib::PanickingDrop`",
        ),
        Ok(_) => panic!("expected an error"),
    }
}

#[test]
fn non_generic_function_of_crate_without_drop_check_local() {
    // the library was built without the drop check, and the importing crate calls its non-generic function: a non-generic function that makes the value (its blocks are checked in the importing crate)
    let result = verify_crates_with_options(
        "non_generic_function_of_crate_without_drop_check_local",
        vec![
            (
                "xb_lib",
                None,
                r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
#[verifier::external_body] #[inline(always)] #[track_caller] pub fn eat_x<T>(t: T) opens_invariants none no_unwind { drop(t) }
pub fn eat<T>(t: T) opens_invariants none no_unwind { }
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }

impl Holder {
    #[verifier::type_invariant] closed spec fn wf(&self) -> bool { self.inv@.constant() == self.cell.id() }
    pub fn new() -> (h: Holder) {
        let (cell, Tracked(perm)) = PCell::new(1u32);
        let tracked inv = LocalInvariant::<vstd::cell::CellId, PointsTo<u32>, Pred>::new(cell.id(), perm, 0int);
        Holder { cell, inv: Tracked(inv) }
    }
    pub fn get(&self) -> (r: u32) ensures r > 0 {
        proof { use_type_invariant(self); }
        let r;
        open_local_invariant!(self.inv.borrow() => g => { r = self.cell.read(Tracked(&g)); });
        r
    }
    pub fn hi(&self, _u: u8) {
        let b = mkp();
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(b);
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
}
} // verus!
"#,
                &["--no-check-drops"],
            ),
            (
                "main",
                None,
                r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
use xb_lib::*;
verus! {
pub fn go(h: &Holder) { h.hi(0u8) }
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { go(&h); }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#,
                &[],
            ),
        ],
    );
    match result {
        Err(err) => assert_any_vir_error_msg(
            err,
            "this calls `xb_lib::eat`, which may drop a `xb_lib::PanickingDrop`",
        ),
        Ok(_) => panic!("expected an error"),
    }
}

#[test]
fn non_generic_function_of_crate_without_drop_check_via_generic() {
    // the library was built without the drop check, and the importing crate calls its non-generic function: a non-generic function without a block that calls a generic one with an instance that it makes (its blocks are checked in the importing crate)
    let result = verify_crates_with_options(
        "non_generic_function_of_crate_without_drop_check_via_generic",
        vec![
            (
                "xb_lib",
                None,
                r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
#[verifier::external_body] #[inline(always)] #[track_caller] pub fn eat_x<T>(t: T) opens_invariants none no_unwind { drop(t) }
pub fn eat<T>(t: T) opens_invariants none no_unwind { }
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }

impl Holder {
    #[verifier::type_invariant] closed spec fn wf(&self) -> bool { self.inv@.constant() == self.cell.id() }
    pub fn new() -> (h: Holder) {
        let (cell, Tracked(perm)) = PCell::new(1u32);
        let tracked inv = LocalInvariant::<vstd::cell::CellId, PointsTo<u32>, Pred>::new(cell.id(), perm, 0int);
        Holder { cell, inv: Tracked(inv) }
    }
    pub fn get(&self) -> (r: u32) ensures r > 0 {
        proof { use_type_invariant(self); }
        let r;
        open_local_invariant!(self.inv.borrow() => g => { r = self.cell.read(Tracked(&g)); });
        r
    }
    pub fn hi_g<B>(&self, b: B) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(b);
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
}
impl Holder { pub fn hi(&self, _u: u8) { self.hi_g(mkp()) } }
} // verus!
"#,
                &["--no-check-drops"],
            ),
            (
                "main",
                None,
                r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
use xb_lib::*;
verus! {
pub fn go(h: &Holder) { h.hi(0u8) }
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { go(&h); }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#,
                &[],
            ),
        ],
    );
    match result {
        Err(err) => assert_any_vir_error_msg(
            err,
            "in the instance `xb_lib::Holder::hi_g::<xb_lib::PanickingDrop>`",
        ),
        Ok(_) => panic!("expected an error"),
    }
}

#[test]
fn non_generic_function_of_crate_without_drop_check_control() {
    // the same crate with a normally built library: the function is rejected where it is checked, in the library
    let result = verify_crates_with_options(
        "non_generic_function_of_crate_without_drop_check_control",
        vec![
            (
                "xb_lib",
                None,
                r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
#[verifier::external_body] #[inline(always)] #[track_caller] pub fn eat_x<T>(t: T) opens_invariants none no_unwind { drop(t) }
pub fn eat<T>(t: T) opens_invariants none no_unwind { }
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }

impl Holder {
    #[verifier::type_invariant] closed spec fn wf(&self) -> bool { self.inv@.constant() == self.cell.id() }
    pub fn new() -> (h: Holder) {
        let (cell, Tracked(perm)) = PCell::new(1u32);
        let tracked inv = LocalInvariant::<vstd::cell::CellId, PointsTo<u32>, Pred>::new(cell.id(), perm, 0int);
        Holder { cell, inv: Tracked(inv) }
    }
    pub fn get(&self) -> (r: u32) ensures r > 0 {
        proof { use_type_invariant(self); }
        let r;
        open_local_invariant!(self.inv.borrow() => g => { r = self.cell.read(Tracked(&g)); });
        r
    }
    pub fn hi(&self, b: PanickingDrop) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(b);
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
}
} // verus!
"#,
                &[],
            ),
            (
                "main",
                None,
                r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
use xb_lib::*;
verus! {
pub fn go(h: &Holder) { h.hi(mkp()) }
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { go(&h); }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#,
                &[],
            ),
        ],
    );
    match result {
        Err(err) => assert_any_vir_error_msg(
            err,
            "this may drop a `PanickingDrop`, whose `Drop` impl is not verified",
        ),
        Ok(_) => panic!("expected an error"),
    }
}

#[test]
fn non_generic_function_of_crate_without_drop_check_control_u8() {
    // the same with a `u8` argument: nothing that may unwind is dropped
    let result = verify_crates_with_options(
        "non_generic_function_of_crate_without_drop_check_control_u8",
        vec![
            (
                "xb_lib",
                None,
                r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
#[verifier::external_body] #[inline(always)] #[track_caller] pub fn eat_x<T>(t: T) opens_invariants none no_unwind { drop(t) }
pub fn eat<T>(t: T) opens_invariants none no_unwind { }
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }

impl Holder {
    #[verifier::type_invariant] closed spec fn wf(&self) -> bool { self.inv@.constant() == self.cell.id() }
    pub fn new() -> (h: Holder) {
        let (cell, Tracked(perm)) = PCell::new(1u32);
        let tracked inv = LocalInvariant::<vstd::cell::CellId, PointsTo<u32>, Pred>::new(cell.id(), perm, 0int);
        Holder { cell, inv: Tracked(inv) }
    }
    pub fn get(&self) -> (r: u32) ensures r > 0 {
        proof { use_type_invariant(self); }
        let r;
        open_local_invariant!(self.inv.borrow() => g => { r = self.cell.read(Tracked(&g)); });
        r
    }
    pub fn hi(&self, b: u8) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(b);
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
}
} // verus!
"#,
                &["--no-check-drops"],
            ),
            (
                "main",
                None,
                r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
use xb_lib::*;
verus! {
pub fn go(h: &Holder) { h.hi(0u8) }
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { go(&h); }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#,
                &[],
            ),
        ],
    );
    assert!(result.is_ok(), "expected Ok: {:?}", result.err().map(|e| e.errors));
}

#[test]
fn dyn_call_in_non_generic_function_of_crate_without_drop_check() {
    // the reliance crate was built without the drop check (`--no-verify`), its function that calls through `dyn` is not generic, and another crate made the vtable
    let result = verify_crates_with_options(
        "dyn_call_in_non_generic_function_of_crate_without_drop_check",
        vec![
            (
                "t_a",
                None,
                r#"use vstd::prelude::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
pub trait Tr { fn clear(&mut self) opens_invariants none no_unwind; }
pub struct W<T> { pub v: Option<T> }
impl<T> Tr for W<T> { fn clear(&mut self) { self.v = None; } }
} // verus!
"#,
                &[],
            ),
            (
                "t_b",
                Some(vec!["t_a"]),
                r#"use vstd::prelude::*;
use t_a::*;
verus! {
pub fn mkw() -> W<PanickingDrop> { W { v: Some(mkp()) } }
pub fn mkdyn(w: &mut W<PanickingDrop>) -> &mut dyn Tr { w }
} // verus!
"#,
                &[],
            ),
            (
                "t_c",
                Some(vec!["t_a"]),
                r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
use t_a::*;
verus! {
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
impl Holder {
    #[verifier::type_invariant] closed spec fn wf(&self) -> bool { self.inv@.constant() == self.cell.id() }
    pub fn new() -> (h: Holder) {
        let (cell, Tracked(perm)) = PCell::new(1u32);
        let tracked inv = LocalInvariant::<vstd::cell::CellId, PointsTo<u32>, Pred>::new(cell.id(), perm, 0int);
        Holder { cell, inv: Tracked(inv) }
    }
    pub fn get(&self) -> (r: u32) ensures r > 0 {
        proof { use_type_invariant(self); }
        let r;
        open_local_invariant!(self.inv.borrow() => g => { r = self.cell.read(Tracked(&g)); });
        r
    }
    pub fn zap(&self, d: &mut dyn Tr) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            d.clear();
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
}
} // verus!
"#,
                &["--no-check-drops", "--no-verify"],
            ),
            (
                "y_d",
                None,
                r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
use t_a::*; use t_b::*; use t_c::*;
verus! {
pub fn go(h: &Holder) { let mut w = mkw(); let d = mkdyn(&mut w); h.zap(d); }
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { go(&h); }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#,
                &[],
            ),
        ],
    );
    match result {
        Err(err) => assert_any_vir_error_msg(err, "the drop check did not run on that crate"),
        Ok(_) => panic!("expected an error"),
    }
}

#[test]
fn non_generic_function_of_crate_without_drop_check_named_as_pointer() {
    // the importing crate names the library's function as a function pointer, in code that Verus does not verify
    let result = verify_crates_with_options(
        "non_generic_function_of_crate_without_drop_check_named_as_pointer",
        vec![
            (
                "xb_lib",
                None,
                r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
#[verifier::external_body] #[inline(always)] #[track_caller] pub fn eat_x<T>(t: T) opens_invariants none no_unwind { drop(t) }
pub fn eat<T>(t: T) opens_invariants none no_unwind { }
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }

impl Holder {
    #[verifier::type_invariant] closed spec fn wf(&self) -> bool { self.inv@.constant() == self.cell.id() }
    pub fn new() -> (h: Holder) {
        let (cell, Tracked(perm)) = PCell::new(1u32);
        let tracked inv = LocalInvariant::<vstd::cell::CellId, PointsTo<u32>, Pred>::new(cell.id(), perm, 0int);
        Holder { cell, inv: Tracked(inv) }
    }
    pub fn get(&self) -> (r: u32) ensures r > 0 {
        proof { use_type_invariant(self); }
        let r;
        open_local_invariant!(self.inv.borrow() => g => { r = self.cell.read(Tracked(&g)); });
        r
    }
    pub fn hi(&self, _u: u8) {
        let b = mkp();
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(b);
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
}
} // verus!
"#,
                &["--no-check-drops"],
            ),
            (
                "main",
                None,
                r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
use xb_lib::*;
pub fn named(h: &Holder) {
    let f: fn(&Holder, u8) = Holder::hi;
    f(h, 0u8);
}
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { named(&h); }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#,
                &[],
            ),
        ],
    );
    match result {
        Err(err) => assert_any_vir_error_msg(
            err,
            "this calls `xb_lib::eat`, which may drop a `xb_lib::PanickingDrop`",
        ),
        Ok(_) => panic!("expected an error"),
    }
}

// Drop glue where verified code relies on no unwinding: the `Drop` impl of a type of another
// crate counts like any function of that crate. If the crate did not run every check, nobody
// checked the code of its `Drop` impl, so it is followed through its code; if it did, the
// impl is checked in the instance that the importing crate lists.

fn drop_glue_lib(drop_body: &str) -> String {
    format!(
        r#"use vstd::prelude::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop {{ fn drop(&mut self) {{ if self.0 == 1 {{ panic!("unverified Drop panicked"); }} }} }}
verus! {{
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind {{ PanickingDrop(1) }}
pub fn eat<T>(t: T) opens_invariants none no_unwind {{ }}
pub struct G(pub u8);
impl Drop for G {{ fn drop(&mut self) opens_invariants none no_unwind {{ {drop_body} }} }}
pub struct W {{ pub g: G }}
pub struct P;
impl InvariantPredicate<int, u8> for P {{ open spec fn inv(k: int, v: u8) -> bool {{ true }} }}
}} // verus!
"#
    )
}

const DROP_GLUE_HOLDER: &str = r#"
pub struct Pred2;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred2 {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder2 { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred2>> }
impl Holder2 {
    #[verifier::type_invariant] closed spec fn wf(&self) -> bool { self.inv@.constant() == self.cell.id() }
    pub fn hg(&self) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            { let _x = G(0); }
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
}
"#;

fn drop_glue_importer(items: &str) -> String {
    format!(
        "use vstd::prelude::*;\nuse vstd::cell::pcell::*;\nuse vstd::invariant::*;\nuse xb_lib::*;\nverus! {{\n{items}}} // verus!\nfn main() {{}}\n"
    )
}

/// Builds `xb_lib` (with `lib_options`, a `Drop` impl of `G` that runs `drop_body`) and then a
/// crate with the items; `Err` has the diagnostics of the first crate that fails
fn drop_glue_case(
    name: &str,
    lib_options: &[&str],
    drop_body: &str,
    items: &str,
) -> Result<TestErr, TestErr> {
    let lib = drop_glue_lib(drop_body);
    let importer = drop_glue_importer(items);
    verify_crates_with_options(
        name,
        vec![("xb_lib", None, &lib, lib_options), ("main", None, &importer, &[])],
    )
}

const UNWINDING_DROP: &str = "eat(mkp());";
const DROP_GLUE_MSG: &str =
    "whose `Drop` impl runs code of the user's types that may drop a `xb_lib::PanickingDrop`";

macro_rules! drop_glue_rejected {
    ($test:ident, $options:expr, $items:expr, $msg:expr) => {
        #[test]
        fn $test() {
            match drop_glue_case(stringify!($test), $options, UNWINDING_DROP, $items) {
                Err(err) => assert_any_vir_error_msg(err, $msg),
                Ok(_) => panic!("expected an error"),
            }
        }
    };
}

macro_rules! drop_glue_accepted {
    ($test:ident, $options:expr, $items:expr) => {
        #[test]
        fn $test() {
            // (the `Drop` impl of `G` does nothing)
            assert!(drop_glue_case(stringify!($test), $options, "", $items).is_ok());
        }
    };
}

const NO_UNWIND_DROPS_G: &str =
    "pub fn useg() opens_invariants none no_unwind { let _g = G(0); }\n";
const BLOCK_DROPS_G: &str = DROP_GLUE_HOLDER;

drop_glue_rejected!(
    drop_glue_of_unchecked_crate_in_no_unwind_function,
    &["--no-check-drops"],
    NO_UNWIND_DROPS_G,
    "this may drop a `xb_lib::G`, whose `Drop` impl runs code of the user's types"
);
drop_glue_rejected!(
    drop_glue_of_crate_without_lifetime_check_in_no_unwind_function,
    &["--no-lifetime"],
    NO_UNWIND_DROPS_G,
    "this may drop a `xb_lib::G`, whose `Drop` impl runs code of the user's types"
);
drop_glue_rejected!(
    drop_glue_of_unchecked_crate_in_invariant_block,
    &["--no-check-drops"],
    BLOCK_DROPS_G,
    DROP_GLUE_MSG
);
drop_glue_rejected!(
    drop_glue_of_unchecked_crate_in_vec,
    &["--no-check-drops"],
    "pub fn useg(v: Vec<G>) opens_invariants none no_unwind { }\n",
    DROP_GLUE_MSG
);
drop_glue_rejected!(
    drop_glue_of_unchecked_crate_in_option,
    &["--no-check-drops"],
    "pub fn useg(v: Option<G>) opens_invariants none no_unwind { }\n",
    DROP_GLUE_MSG
);
drop_glue_rejected!(
    drop_glue_of_unchecked_crate_in_box,
    &["--no-check-drops"],
    "pub fn useg(v: Box<G>) opens_invariants none no_unwind { }\n",
    DROP_GLUE_MSG
);
drop_glue_rejected!(
    drop_glue_of_unchecked_crate_in_local_struct_field,
    &["--no-check-drops"],
    "pub struct S { pub a: u8, pub g: G }\npub fn useg(v: S) opens_invariants none no_unwind { }\n",
    DROP_GLUE_MSG
);
drop_glue_rejected!(
    drop_glue_of_unchecked_crate_in_struct_field_of_that_crate,
    &["--no-check-drops"],
    "pub fn useg(v: W) opens_invariants none no_unwind { }\n",
    DROP_GLUE_MSG
);
drop_glue_rejected!(
    drop_glue_of_unchecked_crate_in_atomic_block,
    &["--no-check-drops"],
    "pub fn go(Tracked(i): Tracked<&AtomicInvariant<int, u8, P>>) {\n    open_atomic_invariant!(i => inner => { let _g = G(0); });\n}\n",
    "running its `Drop` impl is not one atomic step"
);

drop_glue_accepted!(
    drop_glue_of_unchecked_crate_harmless_in_no_unwind_function,
    &["--no-check-drops"],
    NO_UNWIND_DROPS_G
);
drop_glue_accepted!(
    drop_glue_of_unchecked_crate_harmless_in_invariant_block,
    &["--no-check-drops"],
    BLOCK_DROPS_G
);
drop_glue_accepted!(
    drop_glue_of_unchecked_crate_harmless_in_vec,
    &["--no-check-drops"],
    "pub fn useg(v: Vec<G>) opens_invariants none no_unwind { }\n"
);
drop_glue_accepted!(
    drop_glue_of_checked_crate_harmless_in_no_unwind_function,
    &[],
    NO_UNWIND_DROPS_G
);
drop_glue_accepted!(drop_glue_of_checked_crate_harmless_in_invariant_block, &[], BLOCK_DROPS_G);

#[test]
fn drop_glue_of_checked_crate_that_unwinds_is_rejected_in_that_crate() {
    // (control: the library that ran the check reports it itself)
    match drop_glue_case(
        "drop_glue_of_checked_crate_that_unwinds_is_rejected_in_that_crate",
        &[],
        UNWINDING_DROP,
        NO_UNWIND_DROPS_G,
    ) {
        Err(err) => assert_any_vir_error_msg(
            err,
            "this may drop a `PanickingDrop`, whose `Drop` impl is not verified",
        ),
        Ok(_) => panic!("expected an error"),
    }
}

fn generic_drop_glue_case(
    assoc: &str,
    make: &str,
    lib_options: &[&str],
) -> Result<TestErr, TestErr> {
    generic_drop_glue_case_with(assoc, make, lib_options, &[])
}

fn generic_drop_glue_case_with(
    assoc: &str,
    make: &str,
    lib_options: &[&str],
    importer_options: &[&str],
) -> Result<TestErr, TestErr> {
    // the `Drop` impl of the library is generic, and drops a value of an associated type of its
    // parameter: the instance for `U` drops a `PanickingDrop`, which no type argument shows
    let lib = r#"use vstd::prelude::*;
use std::marker::PhantomData;
verus! {
pub trait Tr { type A; fn make() -> Self::A opens_invariants none no_unwind; }
pub struct W<T: Tr>(PhantomData<T>);
impl<T: Tr> Drop for W<T> { fn drop(&mut self) opens_invariants none no_unwind { let _x = T::make(); } }
pub fn new_w<T: Tr>() -> W<T> opens_invariants none no_unwind { W(PhantomData) }
} // verus!
"#;
    let importer = format!(
        r#"use vstd::prelude::*;
use xb_lib::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop {{ fn drop(&mut self) {{ if self.0 == 1 {{ panic!("unverified Drop panicked"); }} }} }}
verus! {{
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind {{ PanickingDrop(1) }}
pub struct U;
impl Tr for U {{ type A = {assoc}; fn make() -> {assoc} {{ {make} }} }}
pub fn useg() opens_invariants none no_unwind {{ let _w = new_w::<U>(); }}
}} // verus!
fn main() {{}}
"#
    );
    verify_crates_with_options(
        "generic_drop_glue_case",
        vec![("xb_lib", None, lib, lib_options), ("main", None, &importer, importer_options)],
    )
}

// The check of the body of each function rejects the library itself: it cannot see the glue of the
// projection `T::A`, whatever the importing crate makes of it.
#[test]
fn drop_glue_of_generic_impl_of_checked_crate_drops_unwinding_value() {
    match generic_drop_glue_case("PanickingDrop", "mkp()", &[]) {
        Err(err) => assert_any_vir_error_msg(
            err,
            "this may drop a `<T as Tr>::A` in a `no_unwind` function, whose drop glue is not known here",
        ),
        Ok(_) => panic!("expected an error"),
    }
}

#[test]
fn drop_glue_of_generic_impl_of_checked_crate_drops_harmless_value() {
    match generic_drop_glue_case("u8", "0u8", &[]) {
        Err(err) => assert_any_vir_error_msg(
            err,
            "this may drop a `<T as Tr>::A` in a `no_unwind` function, whose drop glue is not known here",
        ),
        Ok(_) => panic!("expected an error"),
    }
}

// The same library built with `--no-check-drops` and exported records the finding of the check of
// its bodies, and an importing crate that runs the check reports it, whatever it makes of the type
// (as for the library built with the check, which is rejected itself). An importing crate built
// with `--no-check-drops` accepts it.
#[test]
fn drop_glue_of_generic_impl_of_unchecked_crate_drops_unwinding_value() {
    match generic_drop_glue_case("PanickingDrop", "mkp()", &["--no-check-drops"]) {
        Err(err) => assert_any_vir_error_msg(
            err,
            "whose `Drop` impl runs code of the user's types that may drop a `PanickingDrop`, whose `Drop` impl is not verified",
        ),
        Ok(_) => panic!("expected an error"),
    }
}

#[test]
fn drop_glue_of_generic_impl_of_unchecked_crate_drops_harmless_value() {
    match generic_drop_glue_case("u8", "0u8", &["--no-check-drops"]) {
        Err(err) => assert!(
            err.errors.iter().any(|e| e.message.contains(RECORDED_MSG)
                && e.message.contains("this may drop a `<T as Tr>::A`")),
            "{:?}",
            err.errors.iter().map(|e| e.message.clone()).collect::<Vec<_>>()
        ),
        Ok(_) => panic!("expected an error"),
    }
}

#[test]
fn drop_glue_of_generic_impl_of_unchecked_crate_is_accepted_by_unchecked_importer() {
    assert!(
        generic_drop_glue_case_with("u8", "0u8", &["--no-check-drops"], &["--no-check-drops"])
            .is_ok()
    );
}

// Libraries built with `--no-check-drops` and exported: the library runs the drop check on its own
// instance list and records what it finds in its export, and a crate that imports it and runs the
// drop check reports each recorded problem. The library's verified functions that nothing in the
// importing crate calls or names are covered the same way.

/// The library of the cases below, up to the verified function `hi` (an invariant block that
/// drops a value whose unverified `Drop` impl may panic, in the call to a `no_unwind` function)
const RECORDED_LIB_HEAD: &str = r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
pub fn eat<T>(t: T) opens_invariants none no_unwind { }
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
impl Holder {
    #[verifier::type_invariant] closed spec fn wf(&self) -> bool { self.inv@.constant() == self.cell.id() }
    pub fn new() -> (h: Holder) {
        let (cell, Tracked(perm)) = PCell::new(1u32);
        let tracked inv = LocalInvariant::<vstd::cell::CellId, PointsTo<u32>, Pred>::new(cell.id(), perm, 0int);
        Holder { cell, inv: Tracked(inv) }
    }
    pub fn get(&self) -> (r: u32) ensures r > 0 {
        proof { use_type_invariant(self); }
        let r;
        open_local_invariant!(self.inv.borrow() => g => { r = self.cell.read(Tracked(&g)); });
        r
    }
"#;

/// `Holder::hi`, the verified function with the problem
const RECORDED_HI: &str = r#"    pub fn hi(&self, _u: u8) {
        let b = mkp();
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(b);
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
"#;

/// The same function without the problem (the value that is dropped is a `u8`)
const RECORDED_HI_HARMLESS: &str = r#"    pub fn hi(&self, _u: u8) {
        let b = 1u8;
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(b);
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
"#;

/// The library: the head, the end of `impl Holder`, and `tail` (items inside `verus!`, then
/// outside of it)
fn recorded_lib(hi: &str, inside: &str, outside: &str) -> String {
    format!("{RECORDED_LIB_HEAD}{hi}}}\n{inside}}} // verus!\n{outside}")
}

/// An importing crate whose `main` runs `body` in `catch_unwind` and reads the invariant after
fn recorded_importer(items: &str, body: &str) -> String {
    format!(
        "use vstd::prelude::*;\nuse vstd::cell::pcell::*;\nuse vstd::invariant::*;\nuse xb_lib::*;\n{items}fn main() {{\n    let h = Holder::new();\n    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {{ {body} }}));\n    println!(\"caught panic: {{}} get() = {{}}\", r.is_err(), h.get());\n}}\n"
    )
}

const RECORDED_MSG: &str = "the crate `xb_lib` was built with `--no-check-drops`";

fn recorded_two_crates(
    name: &str,
    lib: &str,
    lib_options: &[&str],
    importer: &str,
    importer_options: &[&str],
) -> Result<TestErr, TestErr> {
    verify_crates_with_options(
        name,
        vec![("xb_lib", None, lib, lib_options), ("main", None, importer, importer_options)],
    )
}

fn expect_recorded(result: Result<TestErr, TestErr>, function: &str) {
    match result {
        Err(err) => {
            assert!(
                err.errors.iter().any(|e| e.message.contains(RECORDED_MSG)
                    && e.message.contains(&format!("found a problem in `{function}`"))
                    && e.message.contains("may drop a `PanickingDrop`")
                    && e.message.contains("xb_lib.rs:")),
                "{:?}",
                err.errors.iter().map(|e| e.message.clone()).collect::<Vec<_>>()
            );
        }
        Ok(_) => panic!("expected an error"),
    }
}

#[test]
fn recorded_finding_is_reported_by_importer_that_does_not_call_the_function() {
    // nothing in the importing crate calls `hi`
    let lib = recorded_lib(RECORDED_HI, "", "");
    let importer = recorded_importer("", "");
    expect_recorded(
        recorded_two_crates(
            "recorded_finding_is_reported_by_importer_that_does_not_call_the_function",
            &lib,
            &["--no-check-drops"],
            &importer,
            &[],
        ),
        "eat::<PanickingDrop>",
    );
}

#[test]
fn recorded_finding_is_accepted_by_importer_without_the_check() {
    let lib = recorded_lib(RECORDED_HI, "", "");
    let importer = recorded_importer("", "");
    let result = recorded_two_crates(
        "recorded_finding_is_accepted_by_importer_without_the_check",
        &lib,
        &["--no-check-drops"],
        &importer,
        &["--no-check-drops"],
    );
    assert!(result.is_ok(), "expected Ok: {:?}", result.err().map(|e| e.errors));
}

#[test]
fn recorded_finding_of_library_built_normally_is_an_error_of_the_library() {
    // (control: with the check on, the library itself fails)
    let lib = recorded_lib(RECORDED_HI, "", "");
    match verify_crates_with_options(
        "recorded_finding_of_library_built_normally_is_an_error_of_the_library",
        vec![("xb_lib", None, &lib, &[])],
    ) {
        Err(err) => assert_any_vir_error_msg(err, "may drop a `PanickingDrop`"),
        Ok(_) => panic!("expected an error"),
    }
}

#[test]
fn recorded_no_finding_is_accepted_by_importer() {
    let lib = recorded_lib(RECORDED_HI_HARMLESS, "", "");
    let importer = recorded_importer("", "h.hi(0u8);");
    let result = recorded_two_crates(
        "recorded_no_finding_is_accepted_by_importer",
        &lib,
        &["--no-check-drops"],
        &importer,
        &[],
    );
    assert!(result.is_ok(), "expected Ok: {:?}", result.err().map(|e| e.errors));
}

#[test]
fn recorded_findings_are_warned_about_in_the_build_of_the_library() {
    let lib = recorded_lib(RECORDED_HI, "", "");
    let importer = recorded_importer("", "");
    let mut warnings = vec![];
    let _ = verify_crates_logging_warnings(
        "recorded_findings_are_warned_about_in_the_build_of_the_library",
        vec![
            ("xb_lib", None, &lib, &["--no-check-drops"][..]),
            ("main", None, &importer, &["--no-check-drops"][..]),
        ],
        &mut warnings,
    );
    let (_, lib_warnings) = warnings.iter().find(|(c, _)| c == "xb_lib").expect("library built");
    assert_eq!(
        lib_warnings.iter().filter(|w| w.contains("found 1 problem in it")).count(),
        1,
        "{lib_warnings:?}"
    );
    assert!(
        lib_warnings
            .iter()
            .any(|w| w
                .contains("crates that import this library and run the drop check will report it")),
        "{lib_warnings:?}"
    );
    // (no problem, no warning)
    let lib = recorded_lib(RECORDED_HI_HARMLESS, "", "");
    let mut warnings = vec![];
    let _ = verify_crates_logging_warnings(
        "recorded_findings_are_warned_about_in_the_build_of_the_library",
        vec![
            ("xb_lib", None, &lib, &["--no-check-drops"][..]),
            ("main", None, &importer, &["--no-check-drops"][..]),
        ],
        &mut warnings,
    );
    let (_, lib_warnings) = warnings.iter().find(|(c, _)| c == "xb_lib").expect("library built");
    assert!(!lib_warnings.iter().any(|w| w.contains("drop check")), "{lib_warnings:?}");
}

#[test]
fn recorded_finding_is_not_made_without_export() {
    // a crate built with `--no-check-drops` that is not exported: no check, no warning, as before
    let lib = recorded_lib(RECORDED_HI, "", "fn main() {}\n");
    let mut warnings = vec![];
    let result = verify_crates_logging_warnings(
        "recorded_finding_is_not_made_without_export",
        vec![("xb_lib", None, &lib, &["--no-check-drops"][..])],
        &mut warnings,
    );
    assert!(result.is_ok(), "expected Ok: {:?}", result.err().map(|e| e.errors));
    assert!(
        warnings.iter().all(|(_, w)| !w.iter().any(|m| m.contains("drop check"))),
        "{warnings:?}"
    );
}

#[test]
fn recorded_finding_is_passed_on_by_unchecked_middle_crate() {
    // lib (`--no-check-drops`, finding) <- mid (`--no-check-drops`, exports, accepts) <- main (check on, imports only mid)
    let lib = recorded_lib(RECORDED_HI, "", "");
    let mid = "use vstd::prelude::*;\nverus! { pub fn mid_fn() -> (r: u8) { 1 } }\n";
    let importer =
        "use vstd::prelude::*;\nuse mid::*;\nfn main() { println!(\"{}\", mid_fn()); }\n";
    expect_recorded(
        verify_crates_with_options(
            "recorded_finding_is_passed_on_by_unchecked_middle_crate",
            vec![
                ("xb_lib", None, &lib, &["--no-check-drops"][..]),
                ("mid", Some(vec!["xb_lib"]), mid, &["--no-check-drops"][..]),
                ("main", Some(vec!["mid"]), importer, &[][..]),
            ],
        ),
        "eat::<PanickingDrop>",
    );
}

#[test]
fn recorded_finding_is_reported_by_checked_middle_crate() {
    // the second crate runs the check and imports the library: it is the one that fails
    let lib = recorded_lib(RECORDED_HI, "", "");
    let mid = "use vstd::prelude::*;\nverus! { pub fn mid_fn() -> (r: u8) { 1 } }\n";
    let importer =
        "use vstd::prelude::*;\nuse mid::*;\nfn main() { println!(\"{}\", mid_fn()); }\n";
    expect_recorded(
        verify_crates_with_options(
            "recorded_finding_is_reported_by_checked_middle_crate",
            vec![
                ("xb_lib", None, &lib, &["--no-check-drops"][..]),
                ("mid", Some(vec!["xb_lib"]), mid, &[][..]),
                ("main", Some(vec!["mid"]), importer, &["--no-check-drops"][..]),
            ],
        ),
        "eat::<PanickingDrop>",
    );
}

#[test]
fn recorded_finding_is_accepted_through_unchecked_crates_by_unchecked_importer() {
    let lib = recorded_lib(RECORDED_HI, "", "");
    let mid = "use vstd::prelude::*;\nverus! { pub fn mid_fn() -> (r: u8) { 1 } }\n";
    let importer =
        "use vstd::prelude::*;\nuse mid::*;\nfn main() { println!(\"{}\", mid_fn()); }\n";
    let result = verify_crates_with_options(
        "recorded_finding_is_accepted_through_unchecked_crates_by_unchecked_importer",
        vec![
            ("xb_lib", None, &lib, &["--no-check-drops"][..]),
            ("mid", Some(vec!["xb_lib"]), mid, &["--no-check-drops"][..]),
            ("main", Some(vec!["mid"]), importer, &["--no-check-drops"][..]),
        ],
    );
    assert!(result.is_ok(), "expected Ok: {:?}", result.err().map(|e| e.errors));
}

#[test]
fn recorded_finding_is_not_made_for_library_without_verification() {
    // `--no-verify`: the functions are not verified, and nothing is recorded or relied on
    let lib = recorded_lib(RECORDED_HI, "", "");
    let importer = recorded_importer("", "");
    let result = recorded_two_crates(
        "recorded_finding_is_not_made_for_library_without_verification",
        &lib,
        &["--no-check-drops", "--no-verify"],
        &importer,
        &[],
    );
    assert!(result.is_ok(), "expected Ok: {:?}", result.err().map(|e| e.errors));
}

#[test]
fn recorded_generic_function_is_checked_on_the_instances_of_the_importer() {
    // the library has no problem of its own: its generic function is checked where the importer instantiates it
    let hi = r#"    pub fn hig<T>(&self, t: T) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(t);
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
"#;
    let lib = recorded_lib(hi, "", "");
    let harmless = recorded_importer(
        "verus! {\npub fn call_it(h: &Holder) { h.hig(1u8) }\n} // verus!\n",
        "call_it(&h);",
    );
    let result = recorded_two_crates(
        "recorded_generic_function_is_checked_on_the_instances_of_the_importer",
        &lib,
        &["--no-check-drops"],
        &harmless,
        &[],
    );
    assert!(result.is_ok(), "expected Ok: {:?}", result.err().map(|e| e.errors));
    let importer = recorded_importer(
        "verus! {\npub fn call_it(h: &Holder) { h.hig(mkp()) }\n} // verus!\n",
        "call_it(&h);",
    );
    match recorded_two_crates(
        "recorded_generic_function_is_checked_on_the_instances_of_the_importer",
        &lib,
        &["--no-check-drops"],
        &importer,
        &[],
    ) {
        Err(err) => {
            assert!(!err.errors.iter().any(|e| e.message.contains(RECORDED_MSG)));
            assert_any_vir_error_msg(err, "may drop a `xb_lib::PanickingDrop`");
        }
        Ok(_) => panic!("expected an error"),
    }
}

/// A route by which a verified function of an unchecked library that the importer's code does not
/// call (directly or by naming it) is run: the library's own check covers it. `inside` and
/// `outside` are added to the library (inside and outside of `verus!`), `items` and `body` to the
/// importer.
fn recorded_route(name: &str, inside: &str, outside: &str, items: &str, body: &str) {
    let lib = recorded_lib(RECORDED_HI, inside, outside);
    let importer = recorded_importer(items, body);
    expect_recorded(
        recorded_two_crates(name, &lib, &["--no-check-drops"], &importer, &[]),
        "eat::<PanickingDrop>",
    );
}

#[test]
fn recorded_route_public_function_outside_verus() {
    recorded_route(
        "recorded_route_public_function_outside_verus",
        "",
        "pub fn go_ext(h: &Holder) { h.hi(0u8) }\n",
        "",
        "go_ext(&h);",
    );
}

#[test]
fn recorded_route_function_pointer_returned_by_library() {
    recorded_route(
        "recorded_route_function_pointer_returned_by_library",
        "",
        "pub struct FP(pub fn(&Holder, u8));\npub fn mkfp() -> FP { FP(Holder::hi) }\n",
        "",
        "(mkfp().0)(&h, 0u8);",
    );
}

#[test]
fn recorded_route_function_pointer_in_static() {
    recorded_route(
        "recorded_route_function_pointer_in_static",
        "",
        "pub static HI: fn(&Holder, u8) = Holder::hi;\n",
        "",
        "(HI)(&h, 0u8);",
    );
}

#[test]
fn recorded_route_function_pointer_in_const() {
    recorded_route(
        "recorded_route_function_pointer_in_const",
        "",
        "pub const HIC: fn(&Holder, u8) = Holder::hi;\n",
        "",
        "(HIC)(&h, 0u8);",
    );
}

#[test]
fn recorded_route_unverified_trait_impl_method() {
    recorded_route(
        "recorded_route_unverified_trait_impl_method",
        "",
        "pub struct LI<'a>(pub &'a Holder);\nimpl<'a> Iterator for LI<'a> { type Item = u8; fn next(&mut self) -> Option<u8> { self.0.hi(0u8); None } }\n",
        "",
        "for _ in LI(&h) {}",
    );
}

#[test]
fn recorded_route_method_reached_through_vtable() {
    recorded_route(
        "recorded_route_method_reached_through_vtable",
        "pub trait Tr { fn m(&self, h: &Holder); }\npub struct LT;\nimpl Tr for LT { fn m(&self, h: &Holder) { h.hi(0u8) } }\n",
        "",
        "",
        "let d: &dyn Tr = &LT; d.m(&h);",
    );
}

#[test]
fn recorded_route_closure_made_by_unverified_function() {
    recorded_route(
        "recorded_route_closure_made_by_unverified_function",
        "",
        "pub fn mkc() -> impl Fn(&Holder) { |h: &Holder| h.hi(0u8) }\n",
        "",
        "mkc()(&h);",
    );
}

#[test]
fn recorded_route_trait_default_method() {
    recorded_route(
        "recorded_route_trait_default_method",
        "pub trait Tr3 { fn d(&self, h: &Holder) { h.hi(0u8) } }\npub struct LT2;\nimpl Tr3 for LT2 {}\n",
        "",
        "",
        "LT2.d(&h);",
    );
}

#[test]
fn recorded_route_trait_method_selected_for_generic_function_of_importer() {
    recorded_route(
        "recorded_route_trait_method_selected_for_generic_function_of_importer",
        "pub trait Tr2 { fn m2(&self, h: &Holder); }\npub struct LT;\nimpl Tr2 for LT { fn m2(&self, h: &Holder) { h.hi(0u8) } }\n",
        "",
        "verus! {\npub fn go<T: Tr2>(t: &T, h: &Holder) { t.m2(h) }\n} // verus!\n",
        "go(&LT, &h);",
    );
}

#[test]
fn recorded_route_verified_function_of_library_that_nothing_calls() {
    // a public function that neither the library nor the importer calls
    recorded_route(
        "recorded_route_verified_function_of_library_that_nothing_calls",
        "pub fn never_called(h: &Holder) { h.hi(0u8) }\n",
        "",
        "",
        "",
    );
}

#[test]
fn recorded_route_drop_impl_run_by_drop_glue_only() {
    // the problem is in a verified `Drop` impl of the library that only drop glue of the importer runs
    let lib = recorded_lib(
        "",
        "pub struct G(pub u8);\nimpl Drop for G { fn drop(&mut self) opens_invariants none no_unwind { eat(mkp()); } }\n",
        "",
    );
    let importer = "use vstd::prelude::*;\nuse xb_lib::*;\nverus! {\npub fn useg() opens_invariants none no_unwind { let _g = G(0); }\n} // verus!\nfn main() { useg(); }\n";
    expect_recorded(
        recorded_two_crates(
            "recorded_route_drop_impl_run_by_drop_glue_only",
            &lib,
            &["--no-check-drops"],
            importer,
            &[],
        ),
        "eat::<PanickingDrop>",
    );
}

// The check of the body of each function (it sees the drops of a generic function that no
// instance shows) in a library built with `--no-check-drops` and exported: its findings are
// recorded like those of the check on the instances.

/// A verified generic function that drops, in an invariant block, a value whose type does not
/// depend on the type parameter; nothing in the library instantiates it
const RECORDED_GO: &str = r#"    pub fn go<T>(&self) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            { let _p = mkp(); }
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
"#;

/// The type of the value that is dropped in the control (its verified `Drop` impl cannot unwind)
const RECORDED_QUIET: &str = "pub struct Quiet(pub u8);\nimpl Drop for Quiet { fn drop(&mut self) opens_invariants none no_unwind { } }\n";

/// The same function, where the value that is dropped cannot unwind
const RECORDED_GO_HARMLESS: &str = r#"    pub fn go<T>(&self) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            { let _p = Quiet(0); }
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
"#;

fn expect_recorded_body(result: Result<TestErr, TestErr>) {
    match result {
        Err(err) => {
            assert!(
                err.errors.iter().any(|e| e.message.contains(RECORDED_MSG)
                    && e.message.contains("found a problem in `Holder::go`")
                    && e.message.contains("may drop a `PanickingDrop`")
                    && e.message.contains("xb_lib.rs:")),
                "{:?}",
                err.errors.iter().map(|e| e.message.clone()).collect::<Vec<_>>()
            );
        }
        Ok(_) => panic!("expected an error"),
    }
}

#[test]
fn recorded_body_finding_is_reported_by_importer() {
    let lib = recorded_lib(RECORDED_GO, "", "");
    let importer = recorded_importer("", "");
    expect_recorded_body(recorded_two_crates(
        "recorded_body_finding_is_reported_by_importer",
        &lib,
        &["--no-check-drops"],
        &importer,
        &[],
    ));
}

#[test]
fn recorded_body_finding_is_accepted_by_importer_without_the_check() {
    let lib = recorded_lib(RECORDED_GO, "", "");
    let importer = recorded_importer("", "");
    let result = recorded_two_crates(
        "recorded_body_finding_is_accepted_by_importer_without_the_check",
        &lib,
        &["--no-check-drops"],
        &importer,
        &["--no-check-drops"],
    );
    assert!(result.is_ok(), "expected Ok: {:?}", result.err().map(|e| e.errors));
}

#[test]
fn recorded_body_finding_is_reported_in_the_last_crate_of_a_chain() {
    // lib (`--no-check-drops`, finding) <- mid (`--no-check-drops`) <- main (check on, imports only mid)
    let lib = recorded_lib(RECORDED_GO, "", "");
    let mid = "use vstd::prelude::*;\nverus! { pub fn mid_fn() -> (r: u8) { 1 } }\n";
    let importer =
        "use vstd::prelude::*;\nuse mid::*;\nfn main() { println!(\"{}\", mid_fn()); }\n";
    expect_recorded_body(verify_crates_with_options(
        "recorded_body_finding_is_reported_in_the_last_crate_of_a_chain",
        vec![
            ("xb_lib", None, &lib, &["--no-check-drops"][..]),
            ("mid", Some(vec!["xb_lib"]), mid, &["--no-check-drops"][..]),
            ("main", Some(vec!["mid"]), importer, &[][..]),
        ],
    ));
}

#[test]
fn recorded_body_finding_is_accepted_through_a_chain_by_unchecked_importer() {
    let lib = recorded_lib(RECORDED_GO, "", "");
    let mid = "use vstd::prelude::*;\nverus! { pub fn mid_fn() -> (r: u8) { 1 } }\n";
    let importer =
        "use vstd::prelude::*;\nuse mid::*;\nfn main() { println!(\"{}\", mid_fn()); }\n";
    let result = verify_crates_with_options(
        "recorded_body_finding_is_accepted_through_a_chain_by_unchecked_importer",
        vec![
            ("xb_lib", None, &lib, &["--no-check-drops"][..]),
            ("mid", Some(vec!["xb_lib"]), mid, &["--no-check-drops"][..]),
            ("main", Some(vec!["mid"]), importer, &["--no-check-drops"][..]),
        ],
    );
    assert!(result.is_ok(), "expected Ok: {:?}", result.err().map(|e| e.errors));
}

#[test]
fn recorded_body_finding_control_drop_that_cannot_unwind_is_accepted() {
    let lib = recorded_lib(RECORDED_GO_HARMLESS, RECORDED_QUIET, "");
    let importer = recorded_importer("", "");
    let result = recorded_two_crates(
        "recorded_body_finding_control_drop_that_cannot_unwind_is_accepted",
        &lib,
        &["--no-check-drops"],
        &importer,
        &[],
    );
    assert!(result.is_ok(), "expected Ok: {:?}", result.err().map(|e| e.errors));
}

#[test]
fn recorded_body_finding_control_library_built_normally_is_rejected() {
    let lib = recorded_lib(RECORDED_GO, "", "");
    match verify_crates_with_options(
        "recorded_body_finding_control_library_built_normally_is_rejected",
        vec![("xb_lib", None, &lib, &[])],
    ) {
        Err(err) => assert_any_vir_error_msg(err, "may drop a `PanickingDrop`"),
        Ok(_) => panic!("expected an error"),
    }
}

#[test]
fn recorded_body_finding_is_not_made_without_export() {
    // a crate built with `--no-check-drops` that is not exported: no check, no warning, as before
    let lib = recorded_lib(RECORDED_GO, "", "fn main() {}\n");
    let mut warnings = vec![];
    let result = verify_crates_logging_warnings(
        "recorded_body_finding_is_not_made_without_export",
        vec![("xb_lib", None, &lib, &["--no-check-drops"][..])],
        &mut warnings,
    );
    assert!(result.is_ok(), "expected Ok: {:?}", result.err().map(|e| e.errors));
    assert!(
        warnings.iter().all(|(_, w)| !w.iter().any(|m| m.contains("drop check"))),
        "{warnings:?}"
    );
}

#[test]
fn recorded_body_findings_are_warned_about_in_the_build_of_the_library() {
    let lib = recorded_lib(RECORDED_GO, "", "");
    let importer = recorded_importer("", "");
    let mut warnings = vec![];
    let _ = verify_crates_logging_warnings(
        "recorded_body_findings_are_warned_about_in_the_build_of_the_library",
        vec![
            ("xb_lib", None, &lib, &["--no-check-drops"][..]),
            ("main", None, &importer, &["--no-check-drops"][..]),
        ],
        &mut warnings,
    );
    let (_, lib_warnings) = warnings.iter().find(|(c, _)| c == "xb_lib").expect("library built");
    assert_eq!(
        lib_warnings.iter().filter(|w| w.contains("found 1 problem in it")).count(),
        1,
        "{lib_warnings:?}"
    );
}

// Calls through `dyn` values in a library built with `--no-check-drops` and exported: the library
// exports the trait methods that it calls through `dyn` where Verus relies on no unwinding (or on
// atomicity), so a crate that makes the vtable checks the impl method against it, as for a library
// built with the check. A crate between them that is built with `--no-check-drops` records the
// problem for the crates that import it.

/// The library: `Holder::call` calls `d.m()` through a `dyn` value in an invariant block; `go_ext`
/// (outside `verus!`) reaches it by a route that no importer follows
const RECORDED_DYN_LIB: &str = r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
verus! {
pub trait Tr { fn m(&self) opens_invariants none no_unwind; }
pub trait Mk: Sized { fn mk() -> (r: Self) opens_invariants none no_unwind; }
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
impl Holder {
    #[verifier::type_invariant] closed spec fn wf(&self) -> bool { self.inv@.constant() == self.cell.id() }
    pub fn new() -> (h: Holder) {
        let (cell, Tracked(perm)) = PCell::new(1u32);
        let tracked inv = LocalInvariant::<vstd::cell::CellId, PointsTo<u32>, Pred>::new(cell.id(), perm, 0int);
        Holder { cell, inv: Tracked(inv) }
    }
    pub fn get(&self) -> (r: u32) ensures r > 0 {
        proof { use_type_invariant(self); }
        let r;
        open_local_invariant!(self.inv.borrow() => g => { r = self.cell.read(Tracked(&g)); });
        r
    }
    pub fn call(&self, d: &dyn Tr) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            d.m();
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
}
} // verus!
pub fn go_ext(h: &Holder, d: &dyn Tr) { h.call(d) }
"#;

/// The same in an atomic invariant block, through a function that Verus is told is atomic
const RECORDED_DYN_ATOMIC_LIB: &str = r#"use vstd::prelude::*;
use vstd::invariant::*;
verus! {
pub trait Tr { fn m(&self) opens_invariants none no_unwind; }
pub trait Mk: Sized { fn mk() -> (r: Self) opens_invariants none no_unwind; }
pub struct P;
impl InvariantPredicate<int, u8> for P { open spec fn inv(k: int, v: u8) -> bool { true } }
#[verifier::atomic] #[verifier::external_body]
pub fn at(d: &dyn Tr) opens_invariants none no_unwind { d.m(); }
pub fn call(Tracked(i): Tracked<&AtomicInvariant<int, u8, P>>, d: &dyn Tr) {
    open_atomic_invariant!(i => inner => { at(d); });
}
} // verus!
pub fn go_ext(i: Tracked<&AtomicInvariant<int, u8, P>>, d: &dyn Tr) { call(i, d) }
"#;

/// A crate that makes the vtable `W<T> as Tr` for a type `T` (`Pd`: its unverified `Drop` impl may
/// panic; `Fine`: it has no `Drop` impl), where `m` makes a `T` and drops it. `m` is an ordinary
/// verified function: the instance is a problem where Verus relies on no unwinding.
fn recorded_dyn_maker(ty: &str, value: &str) -> String {
    format!(
        r#"use vstd::prelude::*;
use liba::*;
pub struct Pd(pub u8);
impl Drop for Pd {{ fn drop(&mut self) {{ if self.0 == 1 {{ panic!("Pd Drop panicked"); }} }} }}
verus! {{
pub struct Fine(pub u8);
#[verifier::external_type_specification] #[verifier::external_body] pub struct ExPd(Pd);
impl Mk for Pd {{ #[verifier::external_body] fn mk() -> (r: Self) {{ Pd(1) }} }}
impl Mk for Fine {{ fn mk() -> (r: Self) {{ Fine(1) }} }}
#[verifier::external_body] pub fn mkpd0() -> (r: Pd) opens_invariants none no_unwind {{ Pd(0) }}
pub struct W<T>(pub T);
impl<T: Mk> Tr for W<T> {{ fn m(&self) {{ let _x = T::mk(); }} }}
pub fn mkd() -> (r: Box<dyn Tr>) {{ Box::new(W::<{ty}>({value})) }}
}} // verus!
"#
    )
}

/// An importing crate that calls the library through `go_ext` (a route that it does not follow)
const RECORDED_DYN_MAIN: &str = r#"fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { let d = mkd(); go_ext(&h, &*d); }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#;

/// A library, and a crate that makes the vtable: the importer itself (`middle` is `None`) or a
/// crate between the library and the importer (`middle` has its options)
fn recorded_dyn_case(
    name: &str,
    lib: &str,
    lib_options: &[&str],
    middle: Option<&[&str]>,
    maker: &str,
    main_body: &str,
    main_options: &[&str],
) -> Result<TestErr, TestErr> {
    match middle {
        None => {
            let main_code = format!("{maker}{main_body}");
            verify_crates_with_options(
                name,
                vec![("liba", None, lib, lib_options), ("mainb", None, &main_code, main_options)],
            )
        }
        Some(middle_options) => {
            let importer =
                format!("use vstd::prelude::*;\nuse liba::*;\nuse midc::*;\n{main_body}");
            verify_crates_with_options(
                name,
                vec![
                    ("liba", None, lib, lib_options),
                    ("midc", Some(vec!["liba"]), maker, middle_options),
                    ("mainb", None, &importer, main_options),
                ],
            )
        }
    }
}

/// An error that has every text of `also`
fn expect_dyn_error(result: Result<TestErr, TestErr>, also: &[&str]) {
    match result {
        Err(err) => assert!(
            err.errors.iter().any(|e| also.iter().all(|a| e.message.contains(a))),
            "{:?}",
            err.errors.iter().map(|e| e.message.clone()).collect::<Vec<_>>()
        ),
        Ok(_) => panic!("expected an error"),
    }
}

/// (the error of an impl method that is not atomic, where an imported crate relies on atomicity)
const RECORDED_DYN_MSG: &str = "may be called through a `dyn` value by an imported crate";
const NO_CHECK: &[&str] = &["--no-check-drops"];

#[test]
fn recorded_dyn_vtable_made_in_importer() {
    let maker = recorded_dyn_maker("Pd", "mkpd0()");
    expect_dyn_error(
        recorded_dyn_case(
            "recorded_dyn_vtable_made_in_importer",
            RECORDED_DYN_LIB,
            NO_CHECK,
            None,
            &maker,
            RECORDED_DYN_MAIN,
            &[],
        ),
        &["in the instance `<W<Pd> as liba::Tr>::m`"],
    );
}

#[test]
fn recorded_dyn_vtable_made_in_importer_of_library_with_the_check() {
    // (the library built normally: the same error)
    let maker = recorded_dyn_maker("Pd", "mkpd0()");
    expect_dyn_error(
        recorded_dyn_case(
            "recorded_dyn_vtable_made_in_importer_of_library_with_the_check",
            RECORDED_DYN_LIB,
            &[],
            None,
            &maker,
            RECORDED_DYN_MAIN,
            &[],
        ),
        &["in the instance `<W<Pd> as liba::Tr>::m`"],
    );
}

#[test]
fn recorded_dyn_vtable_made_in_importer_control() {
    // the impl method cannot unwind
    let maker = recorded_dyn_maker("Fine", "Fine(0)");
    let result = recorded_dyn_case(
        "recorded_dyn_vtable_made_in_importer_control",
        RECORDED_DYN_LIB,
        NO_CHECK,
        None,
        &maker,
        RECORDED_DYN_MAIN,
        &[],
    );
    assert!(result.is_ok(), "expected Ok: {:?}", result.err().map(|e| e.errors));
}

#[test]
fn recorded_dyn_vtable_made_in_checked_middle_crate() {
    let maker = recorded_dyn_maker("Pd", "mkpd0()");
    expect_dyn_error(
        recorded_dyn_case(
            "recorded_dyn_vtable_made_in_checked_middle_crate",
            RECORDED_DYN_LIB,
            NO_CHECK,
            Some(&[]),
            &maker,
            RECORDED_DYN_MAIN,
            &[],
        ),
        &["in the instance `<W<Pd> as liba::Tr>::m`"],
    );
}

#[test]
fn recorded_dyn_vtable_made_in_checked_middle_crate_control() {
    let maker = recorded_dyn_maker("Fine", "Fine(0)");
    let result = recorded_dyn_case(
        "recorded_dyn_vtable_made_in_checked_middle_crate_control",
        RECORDED_DYN_LIB,
        NO_CHECK,
        Some(&[]),
        &maker,
        RECORDED_DYN_MAIN,
        &[],
    );
    assert!(result.is_ok(), "expected Ok: {:?}", result.err().map(|e| e.errors));
}

#[test]
fn recorded_dyn_vtable_made_in_unchecked_middle_crate() {
    // the middle crate records the problem; the importer reports it
    let maker = recorded_dyn_maker("Pd", "mkpd0()");
    expect_dyn_error(
        recorded_dyn_case(
            "recorded_dyn_vtable_made_in_unchecked_middle_crate",
            RECORDED_DYN_LIB,
            NO_CHECK,
            Some(NO_CHECK),
            &maker,
            RECORDED_DYN_MAIN,
            &[],
        ),
        &[
            "the crate `midc` was built with `--no-check-drops`",
            "in the instance `<W<Pd> as liba::Tr>::m`",
        ],
    );
}

#[test]
fn recorded_dyn_vtable_made_in_unchecked_middle_crate_control() {
    let maker = recorded_dyn_maker("Fine", "Fine(0)");
    let result = recorded_dyn_case(
        "recorded_dyn_vtable_made_in_unchecked_middle_crate_control",
        RECORDED_DYN_LIB,
        NO_CHECK,
        Some(NO_CHECK),
        &maker,
        RECORDED_DYN_MAIN,
        &[],
    );
    assert!(result.is_ok(), "expected Ok: {:?}", result.err().map(|e| e.errors));
}

#[test]
fn recorded_dyn_vtable_made_in_unchecked_middle_crate_with_unchecked_importer() {
    let maker = recorded_dyn_maker("Pd", "mkpd0()");
    let result = recorded_dyn_case(
        "recorded_dyn_vtable_made_in_unchecked_middle_crate_with_unchecked_importer",
        RECORDED_DYN_LIB,
        NO_CHECK,
        Some(NO_CHECK),
        &maker,
        RECORDED_DYN_MAIN,
        NO_CHECK,
    );
    assert!(result.is_ok(), "expected Ok: {:?}", result.err().map(|e| e.errors));
}

/// The atomic variant: `at` is atomic, and calls through `dyn`; the impl method (not verified, so
/// that it is the drop that is the problem) drops a value whose `Drop` impl is verified, which
/// is not one atomic step. It is no problem where Verus relies on no unwinding only.
fn recorded_dyn_atomic_maker(body: &str) -> String {
    format!(
        r#"use vstd::prelude::*;
use liba::*;
verus! {{
pub struct G(pub u8);
impl Drop for G {{ fn drop(&mut self) opens_invariants none no_unwind {{ }} }}
pub struct W(pub u8);
impl Tr for W {{ #[verifier::external_body] fn m(&self) {{ {body} }} }}
pub fn mkd() -> (r: Box<dyn Tr>) {{ Box::new(W(0)) }}
}} // verus!
"#
    )
}

const RECORDED_DYN_ATOMIC_MAIN: &str = "fn main() { let _d = mkd(); }\n";

#[test]
fn recorded_dyn_atomic_vtable_made_in_importer() {
    let maker = recorded_dyn_atomic_maker("let _g = G(0);");
    expect_dyn_error(
        recorded_dyn_case(
            "recorded_dyn_atomic_vtable_made_in_importer",
            RECORDED_DYN_ATOMIC_LIB,
            NO_CHECK,
            None,
            &maker,
            RECORDED_DYN_ATOMIC_MAIN,
            &[],
        ),
        &[RECORDED_DYN_MSG, "relies on atomicity"],
    );
}

#[test]
fn recorded_dyn_atomic_vtable_made_in_importer_of_library_with_the_check() {
    let maker = recorded_dyn_atomic_maker("let _g = G(0);");
    expect_dyn_error(
        recorded_dyn_case(
            "recorded_dyn_atomic_vtable_made_in_importer_of_library_with_the_check",
            RECORDED_DYN_ATOMIC_LIB,
            &[],
            None,
            &maker,
            RECORDED_DYN_ATOMIC_MAIN,
            &[],
        ),
        &[RECORDED_DYN_MSG, "relies on atomicity"],
    );
}

#[test]
fn recorded_dyn_atomic_vtable_made_in_importer_control() {
    let maker = recorded_dyn_atomic_maker("");
    let result = recorded_dyn_case(
        "recorded_dyn_atomic_vtable_made_in_importer_control",
        RECORDED_DYN_ATOMIC_LIB,
        NO_CHECK,
        None,
        &maker,
        RECORDED_DYN_ATOMIC_MAIN,
        &[],
    );
    assert!(result.is_ok(), "expected Ok: {:?}", result.err().map(|e| e.errors));
}

#[test]
fn recorded_dyn_atomic_vtable_made_in_checked_middle_crate() {
    let maker = recorded_dyn_atomic_maker("let _g = G(0);");
    expect_dyn_error(
        recorded_dyn_case(
            "recorded_dyn_atomic_vtable_made_in_checked_middle_crate",
            RECORDED_DYN_ATOMIC_LIB,
            NO_CHECK,
            Some(&[]),
            &maker,
            RECORDED_DYN_ATOMIC_MAIN,
            &[],
        ),
        &[RECORDED_DYN_MSG, "relies on atomicity"],
    );
}

#[test]
fn recorded_dyn_atomic_vtable_made_in_unchecked_middle_crate() {
    let maker = recorded_dyn_atomic_maker("let _g = G(0);");
    expect_dyn_error(
        recorded_dyn_case(
            "recorded_dyn_atomic_vtable_made_in_unchecked_middle_crate",
            RECORDED_DYN_ATOMIC_LIB,
            NO_CHECK,
            Some(NO_CHECK),
            &maker,
            RECORDED_DYN_ATOMIC_MAIN,
            &[],
        ),
        &["the crate `midc` was built with `--no-check-drops`", RECORDED_DYN_MSG],
    );
}

#[test]
fn recorded_dyn_atomic_vtable_made_in_unchecked_middle_crate_control() {
    let maker = recorded_dyn_atomic_maker("");
    let result = recorded_dyn_case(
        "recorded_dyn_atomic_vtable_made_in_unchecked_middle_crate_control",
        RECORDED_DYN_ATOMIC_LIB,
        NO_CHECK,
        Some(NO_CHECK),
        &maker,
        RECORDED_DYN_ATOMIC_MAIN,
        &[],
    );
    assert!(result.is_ok(), "expected Ok: {:?}", result.err().map(|e| e.errors));
}

/// The atomic library again, with an impl method that is verified (not `external_body`, no drop):
/// no trait method can be atomic, so Verus accepts it, and it is not one atomic step of a function
/// that relies on atomicity. `attr` and `body` make the control: an `external_body` impl method
/// with no drop.
fn recorded_dyn_atomic_verified_maker(attr: &str) -> String {
    format!(
        r#"use vstd::prelude::*;
use liba::*;
verus! {{
pub struct W(pub u8);
impl Tr for W {{ {attr} fn m(&self) {{ }} }}
pub fn mkd() -> (r: Box<dyn Tr>) {{ Box::new(W(0)) }}
}} // verus!
"#
    )
}

const RECORDED_DYN_ATOMIC_VERIFIED_MSG: &[&str] =
    &[RECORDED_DYN_MSG, "relies on atomicity", "calls a verified function that is not atomic"];

#[test]
fn recorded_dyn_atomic_verified_impl_made_in_importer() {
    let maker = recorded_dyn_atomic_verified_maker("");
    expect_dyn_error(
        recorded_dyn_case(
            "recorded_dyn_atomic_verified_impl_made_in_importer",
            RECORDED_DYN_ATOMIC_LIB,
            &[],
            None,
            &maker,
            RECORDED_DYN_ATOMIC_MAIN,
            &[],
        ),
        RECORDED_DYN_ATOMIC_VERIFIED_MSG,
    );
}

#[test]
fn recorded_dyn_atomic_verified_impl_made_in_importer_of_unchecked_library() {
    let maker = recorded_dyn_atomic_verified_maker("");
    expect_dyn_error(
        recorded_dyn_case(
            "recorded_dyn_atomic_verified_impl_made_in_importer_of_unchecked_library",
            RECORDED_DYN_ATOMIC_LIB,
            NO_CHECK,
            None,
            &maker,
            RECORDED_DYN_ATOMIC_MAIN,
            &[],
        ),
        RECORDED_DYN_ATOMIC_VERIFIED_MSG,
    );
}

#[test]
fn recorded_dyn_atomic_verified_impl_made_in_checked_middle_crate() {
    let maker = recorded_dyn_atomic_verified_maker("");
    expect_dyn_error(
        recorded_dyn_case(
            "recorded_dyn_atomic_verified_impl_made_in_checked_middle_crate",
            RECORDED_DYN_ATOMIC_LIB,
            NO_CHECK,
            Some(&[]),
            &maker,
            RECORDED_DYN_ATOMIC_MAIN,
            &[],
        ),
        RECORDED_DYN_ATOMIC_VERIFIED_MSG,
    );
}

#[test]
fn recorded_dyn_atomic_verified_impl_made_in_unchecked_middle_crate() {
    // recorded in the middle crate, reported by the importer
    let maker = recorded_dyn_atomic_verified_maker("");
    expect_dyn_error(
        recorded_dyn_case(
            "recorded_dyn_atomic_verified_impl_made_in_unchecked_middle_crate",
            RECORDED_DYN_ATOMIC_LIB,
            NO_CHECK,
            Some(NO_CHECK),
            &maker,
            RECORDED_DYN_ATOMIC_MAIN,
            &[],
        ),
        &["the crate `midc` was built with `--no-check-drops`", RECORDED_DYN_MSG],
    );
}

#[test]
fn recorded_dyn_atomic_external_impl_made_in_importer_control() {
    let maker = recorded_dyn_atomic_verified_maker("#[verifier::external_body]");
    for lib_options in [&[][..], NO_CHECK] {
        let result = recorded_dyn_case(
            "recorded_dyn_atomic_external_impl_made_in_importer_control",
            RECORDED_DYN_ATOMIC_LIB,
            lib_options,
            None,
            &maker,
            RECORDED_DYN_ATOMIC_MAIN,
            &[],
        );
        assert!(result.is_ok(), "expected Ok: {:?}", result.err().map(|e| e.errors));
    }
}

#[test]
fn recorded_dyn_atomic_external_impl_made_in_unchecked_middle_crate_control() {
    let maker = recorded_dyn_atomic_verified_maker("#[verifier::external_body]");
    let result = recorded_dyn_case(
        "recorded_dyn_atomic_external_impl_made_in_unchecked_middle_crate_control",
        RECORDED_DYN_ATOMIC_LIB,
        NO_CHECK,
        Some(NO_CHECK),
        &maker,
        RECORDED_DYN_ATOMIC_MAIN,
        &[],
    );
    assert!(result.is_ok(), "expected Ok: {:?}", result.err().map(|e| e.errors));
}

// A problem that the importer's own walk reaches again is reported once.

#[test]
fn recorded_finding_is_reported_once_where_the_importer_reaches_it() {
    let bad = r#"    pub fn bad(&self) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            { let _l = mkp(); }
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
"#;
    let lib = recorded_lib(bad, "", "");
    // (the importer calls the function from an exported function, so its own check reaches the
    // drop in `bad` as well)
    let importer = recorded_importer("", "h.bad();").replace("fn main", "pub fn main");
    match recorded_two_crates(
        "recorded_finding_is_reported_once_where_the_importer_reaches_it",
        &lib,
        NO_CHECK,
        &importer,
        &[],
    ) {
        Err(err) => {
            let messages: Vec<String> = err.errors.iter().map(|e| e.message.clone()).collect();
            let about_drop = |m: &&String| m.contains("may drop a");
            assert!(
                messages.iter().filter(|m| m.contains(RECORDED_MSG)).count() >= 1,
                "{messages:?}"
            );
            assert!(
                messages.iter().filter(about_drop).all(|m| m.contains(RECORDED_MSG)),
                "{messages:?}"
            );
            assert_eq!(messages.iter().filter(about_drop).count(), 1, "{messages:?}");
        }
        Ok(_) => panic!("expected an error"),
    }
}

#[test]
fn recorded_finding_does_not_hide_the_problem_of_another_instance() {
    // the library records the problem of `hig::<PanickingDrop>`; the importer's own instance
    // `hig::<Pd2>` is another problem (another message): it is reported as well
    let hi = r#"    pub fn hig<T>(&self, t: T) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(t);
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
    pub fn use_hig(&self) { self.hig(mkp()) }
"#;
    let lib = recorded_lib(hi, "", "");
    let importer = recorded_importer(
        "pub struct Pd2(pub u8);\nimpl Drop for Pd2 { fn drop(&mut self) { if self.0 == 1 { panic!(\"Pd2\"); } } }\nverus! {\n#[verifier::external_type_specification] #[verifier::external_body] pub struct ExPd2(Pd2);\n#[verifier::external_body] pub fn mkp2() -> (p: Pd2) opens_invariants none no_unwind { Pd2(1) }\npub fn call_it(h: &Holder) { h.hig(mkp2()) }\n} // verus!\n",
        "call_it(&h);",
    );
    match recorded_two_crates(
        "recorded_finding_does_not_hide_the_problem_of_another_instance",
        &lib,
        NO_CHECK,
        &importer,
        &[],
    ) {
        Err(err) => {
            let messages: Vec<String> = err.errors.iter().map(|e| e.message.clone()).collect();
            assert!(
                messages
                    .iter()
                    .any(|m| m.contains(RECORDED_MSG) && m.contains("eat::<PanickingDrop>")),
                "{messages:?}"
            );
            assert!(
                messages.iter().any(|m| !m.contains(RECORDED_MSG) && m.contains("Pd2")),
                "{messages:?}"
            );
        }
        Ok(_) => panic!("expected an error"),
    }
}

#[test]
fn recorded_findings_are_counted_by_place_in_the_warning() {
    // one generic function used with two types: two instances, one place
    let hi = r#"    pub fn hig<T>(&self, t: T) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(t);
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
    pub fn use_hig(&self) { self.hig(mkp()); self.hig(mkp3()); }
"#;
    let inside = "#[verifier::external_type_specification] #[verifier::external_body] pub struct ExPd3(Pd3);\n#[verifier::external_body] pub fn mkp3() -> (p: Pd3) opens_invariants none no_unwind { Pd3(1) }\n";
    let outside = "pub struct Pd3(pub u8);\nimpl Drop for Pd3 { fn drop(&mut self) { if self.0 == 1 { panic!(\"Pd3\"); } } }\n";
    let lib = recorded_lib(hi, inside, outside);
    let importer = recorded_importer("", "");
    let mut warnings = vec![];
    let _ = verify_crates_logging_warnings(
        "recorded_findings_are_counted_by_place_in_the_warning",
        vec![("xb_lib", None, &lib, NO_CHECK), ("main", None, &importer, NO_CHECK)],
        &mut warnings,
    );
    let (_, lib_warnings) = warnings.iter().find(|(c, _)| c == "xb_lib").expect("library built");
    assert!(lib_warnings.iter().any(|w| w.contains("found 1 problem in it")), "{lib_warnings:?}");
}

#[test]
fn dyn_impl_external_body_without_claim_normal() {
    let lib_code = r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct Pd(pub u8);
impl Drop for Pd { fn drop(&mut self) { if self.0 == 1 { panic!("Pd Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body] pub struct ExPd(Pd);
pub trait Tr2 { fn m(&self); }
#[verifier::external_body]
pub fn at2(d: &dyn Tr2) opens_invariants none no_unwind { d.m(); }
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
impl Holder {
    #[verifier::type_invariant] spec fn wf(&self) -> bool { self.inv@.constant() == self.cell.id() }
    pub fn new() -> (h: Holder) {
        let (cell, Tracked(perm)) = PCell::new(1u32);
        let tracked inv = LocalInvariant::<vstd::cell::CellId, PointsTo<u32>, Pred>::new(cell.id(), perm, 0int);
        Holder { cell, inv: Tracked(inv) }
    }
    pub fn get(&self) -> (r: u32) ensures r > 0 {
        proof { use_type_invariant(self); }
        let r;
        open_local_invariant!(self.inv.borrow() => g => { r = self.cell.read(Tracked(&g)); });
        r
    }
    pub fn call(&self, d: &dyn Tr2) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            at2(d);
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
}
} // verus!
"#;
    let importer = r#"use vstd::prelude::*;
use xn_lib::*;
pub struct Pd(pub u8);
impl Drop for Pd { fn drop(&mut self) { if self.0 == 1 { panic!("Pd Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body] pub struct ExPd(Pd);
pub struct W(pub u8);
impl Tr2 for W { #[verifier::external_body] fn m(&self) { let _x = Pd(1); } }
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { let d = W(0); h.call(&d); }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#;
    let result = verify_crates_with_options(
        "dyn_impl_external_body_without_claim_normal",
        vec![("xn_lib", None, lib_code, &[]), ("main", None, &importer, &[])],
    );
    match result {
        Err(err) => {
            assert_any_vir_error_msg(err, "where Verus relies on no unwinding; it may drop a `Pd`")
        }
        Ok(_) => panic!("expected an error"),
    }
}

#[test]
fn dyn_impl_external_body_without_claim_recorded() {
    let lib_code = r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct Pd(pub u8);
impl Drop for Pd { fn drop(&mut self) { if self.0 == 1 { panic!("Pd Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body] pub struct ExPd(Pd);
pub trait Tr2 { fn m(&self); }
#[verifier::external_body]
pub fn at2(d: &dyn Tr2) opens_invariants none no_unwind { d.m(); }
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
impl Holder {
    #[verifier::type_invariant] spec fn wf(&self) -> bool { self.inv@.constant() == self.cell.id() }
    pub fn new() -> (h: Holder) {
        let (cell, Tracked(perm)) = PCell::new(1u32);
        let tracked inv = LocalInvariant::<vstd::cell::CellId, PointsTo<u32>, Pred>::new(cell.id(), perm, 0int);
        Holder { cell, inv: Tracked(inv) }
    }
    pub fn get(&self) -> (r: u32) ensures r > 0 {
        proof { use_type_invariant(self); }
        let r;
        open_local_invariant!(self.inv.borrow() => g => { r = self.cell.read(Tracked(&g)); });
        r
    }
    pub fn call(&self, d: &dyn Tr2) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            at2(d);
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
}
} // verus!
"#;
    let importer = r#"use vstd::prelude::*;
use xn_lib::*;
pub struct Pd(pub u8);
impl Drop for Pd { fn drop(&mut self) { if self.0 == 1 { panic!("Pd Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body] pub struct ExPd(Pd);
pub struct W(pub u8);
impl Tr2 for W { #[verifier::external_body] fn m(&self) { let _x = Pd(1); } }
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { let d = W(0); h.call(&d); }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#;
    let result = verify_crates_with_options(
        "dyn_impl_external_body_without_claim_recorded",
        vec![("xn_lib", None, lib_code, &["--no-check-drops"]), ("main", None, &importer, &[])],
    );
    match result {
        Err(err) => {
            assert_any_vir_error_msg(err, "where Verus relies on no unwinding; it may drop a `Pd`")
        }
        Ok(_) => panic!("expected an error"),
    }
}

#[test]
fn dyn_impl_external_body_with_claim_normal() {
    let lib_code = r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct Pd(pub u8);
impl Drop for Pd { fn drop(&mut self) { if self.0 == 1 { panic!("Pd Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body] pub struct ExPd(Pd);
pub trait Tr2 { fn m(&self) opens_invariants none no_unwind; }
#[verifier::external_body]
pub fn at2(d: &dyn Tr2) opens_invariants none no_unwind { d.m(); }
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
impl Holder {
    #[verifier::type_invariant] spec fn wf(&self) -> bool { self.inv@.constant() == self.cell.id() }
    pub fn new() -> (h: Holder) {
        let (cell, Tracked(perm)) = PCell::new(1u32);
        let tracked inv = LocalInvariant::<vstd::cell::CellId, PointsTo<u32>, Pred>::new(cell.id(), perm, 0int);
        Holder { cell, inv: Tracked(inv) }
    }
    pub fn get(&self) -> (r: u32) ensures r > 0 {
        proof { use_type_invariant(self); }
        let r;
        open_local_invariant!(self.inv.borrow() => g => { r = self.cell.read(Tracked(&g)); });
        r
    }
    pub fn call(&self, d: &dyn Tr2) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            at2(d);
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
}
} // verus!
"#;
    let importer = r#"use vstd::prelude::*;
use xn_lib::*;
pub struct Pd(pub u8);
impl Drop for Pd { fn drop(&mut self) { if self.0 == 1 { panic!("Pd Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body] pub struct ExPd(Pd);
pub struct W(pub u8);
impl Tr2 for W { #[verifier::external_body] fn m(&self) { let _x = Pd(1); } }
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { let d = W(0); h.call(&d); }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#;
    let result = verify_crates_with_options(
        "dyn_impl_external_body_with_claim_normal",
        vec![("xn_lib", None, lib_code, &[]), ("main", None, &importer, &[])],
    );
    result.expect("the stated trust is accepted");
}

#[test]
fn dyn_impl_external_body_with_claim_recorded() {
    let lib_code = r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct Pd(pub u8);
impl Drop for Pd { fn drop(&mut self) { if self.0 == 1 { panic!("Pd Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body] pub struct ExPd(Pd);
pub trait Tr2 { fn m(&self) opens_invariants none no_unwind; }
#[verifier::external_body]
pub fn at2(d: &dyn Tr2) opens_invariants none no_unwind { d.m(); }
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
impl Holder {
    #[verifier::type_invariant] spec fn wf(&self) -> bool { self.inv@.constant() == self.cell.id() }
    pub fn new() -> (h: Holder) {
        let (cell, Tracked(perm)) = PCell::new(1u32);
        let tracked inv = LocalInvariant::<vstd::cell::CellId, PointsTo<u32>, Pred>::new(cell.id(), perm, 0int);
        Holder { cell, inv: Tracked(inv) }
    }
    pub fn get(&self) -> (r: u32) ensures r > 0 {
        proof { use_type_invariant(self); }
        let r;
        open_local_invariant!(self.inv.borrow() => g => { r = self.cell.read(Tracked(&g)); });
        r
    }
    pub fn call(&self, d: &dyn Tr2) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            at2(d);
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
}
} // verus!
"#;
    let importer = r#"use vstd::prelude::*;
use xn_lib::*;
pub struct Pd(pub u8);
impl Drop for Pd { fn drop(&mut self) { if self.0 == 1 { panic!("Pd Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body] pub struct ExPd(Pd);
pub struct W(pub u8);
impl Tr2 for W { #[verifier::external_body] fn m(&self) { let _x = Pd(1); } }
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { let d = W(0); h.call(&d); }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#;
    let result = verify_crates_with_options(
        "dyn_impl_external_body_with_claim_recorded",
        vec![("xn_lib", None, lib_code, &["--no-check-drops"]), ("main", None, &importer, &[])],
    );
    result.expect("the stated trust is accepted");
}

#[test]
fn dyn_impl_verified_with_claim_normal() {
    let lib_code = r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct Pd(pub u8);
impl Drop for Pd { fn drop(&mut self) { if self.0 == 1 { panic!("Pd Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body] pub struct ExPd(Pd);
pub trait Tr2 { fn m(&self) opens_invariants none no_unwind; }
#[verifier::external_body]
pub fn at2(d: &dyn Tr2) opens_invariants none no_unwind { d.m(); }
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
impl Holder {
    #[verifier::type_invariant] spec fn wf(&self) -> bool { self.inv@.constant() == self.cell.id() }
    pub fn new() -> (h: Holder) {
        let (cell, Tracked(perm)) = PCell::new(1u32);
        let tracked inv = LocalInvariant::<vstd::cell::CellId, PointsTo<u32>, Pred>::new(cell.id(), perm, 0int);
        Holder { cell, inv: Tracked(inv) }
    }
    pub fn get(&self) -> (r: u32) ensures r > 0 {
        proof { use_type_invariant(self); }
        let r;
        open_local_invariant!(self.inv.borrow() => g => { r = self.cell.read(Tracked(&g)); });
        r
    }
    pub fn call(&self, d: &dyn Tr2) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            at2(d);
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
}
} // verus!
"#;
    let importer = r#"use vstd::prelude::*;
use xn_lib::*;
pub struct Pd(pub u8);
impl Drop for Pd { fn drop(&mut self) { if self.0 == 1 { panic!("Pd Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body] pub struct ExPd(Pd);
pub struct W(pub u8);
impl Tr2 for W { fn m(&self) { } }
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { let d = W(0); h.call(&d); }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#;
    let result = verify_crates_with_options(
        "dyn_impl_verified_with_claim_normal",
        vec![("xn_lib", None, lib_code, &[]), ("main", None, &importer, &[])],
    );
    result.expect("the stated trust is accepted");
}

#[test]
fn dyn_impl_verified_with_claim_recorded() {
    let lib_code = r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct Pd(pub u8);
impl Drop for Pd { fn drop(&mut self) { if self.0 == 1 { panic!("Pd Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body] pub struct ExPd(Pd);
pub trait Tr2 { fn m(&self) opens_invariants none no_unwind; }
#[verifier::external_body]
pub fn at2(d: &dyn Tr2) opens_invariants none no_unwind { d.m(); }
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
impl Holder {
    #[verifier::type_invariant] spec fn wf(&self) -> bool { self.inv@.constant() == self.cell.id() }
    pub fn new() -> (h: Holder) {
        let (cell, Tracked(perm)) = PCell::new(1u32);
        let tracked inv = LocalInvariant::<vstd::cell::CellId, PointsTo<u32>, Pred>::new(cell.id(), perm, 0int);
        Holder { cell, inv: Tracked(inv) }
    }
    pub fn get(&self) -> (r: u32) ensures r > 0 {
        proof { use_type_invariant(self); }
        let r;
        open_local_invariant!(self.inv.borrow() => g => { r = self.cell.read(Tracked(&g)); });
        r
    }
    pub fn call(&self, d: &dyn Tr2) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            at2(d);
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
}
} // verus!
"#;
    let importer = r#"use vstd::prelude::*;
use xn_lib::*;
pub struct Pd(pub u8);
impl Drop for Pd { fn drop(&mut self) { if self.0 == 1 { panic!("Pd Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body] pub struct ExPd(Pd);
pub struct W(pub u8);
impl Tr2 for W { fn m(&self) { } }
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { let d = W(0); h.call(&d); }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#;
    let result = verify_crates_with_options(
        "dyn_impl_verified_with_claim_recorded",
        vec![("xn_lib", None, lib_code, &["--no-check-drops"]), ("main", None, &importer, &[])],
    );
    result.expect("the stated trust is accepted");
}

#[test]
fn dyn_impl_external_body_calls_helper_that_may_unwind_normal() {
    let lib_code = r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct Pd(pub u8);
impl Drop for Pd { fn drop(&mut self) { if self.0 == 1 { panic!("Pd Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body] pub struct ExPd(Pd);
pub trait Tr2 { fn m(&self); }
#[verifier::external_body]
pub fn at2(d: &dyn Tr2) opens_invariants none no_unwind { d.m(); }
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
impl Holder {
    #[verifier::type_invariant] spec fn wf(&self) -> bool { self.inv@.constant() == self.cell.id() }
    pub fn new() -> (h: Holder) {
        let (cell, Tracked(perm)) = PCell::new(1u32);
        let tracked inv = LocalInvariant::<vstd::cell::CellId, PointsTo<u32>, Pred>::new(cell.id(), perm, 0int);
        Holder { cell, inv: Tracked(inv) }
    }
    pub fn get(&self) -> (r: u32) ensures r > 0 {
        proof { use_type_invariant(self); }
        let r;
        open_local_invariant!(self.inv.borrow() => g => { r = self.cell.read(Tracked(&g)); });
        r
    }
    pub fn call(&self, d: &dyn Tr2) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            at2(d);
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
}
} // verus!
"#;
    let importer = r#"use vstd::prelude::*;
use xn_lib::*;
pub struct Pd(pub u8);
impl Drop for Pd { fn drop(&mut self) { if self.0 == 1 { panic!("Pd Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body] pub struct ExPd(Pd);
#[verifier::external_body] pub fn boom() { panic!("boom"); }
pub fn helper() { boom(); }
pub struct W(pub u8);
impl Tr2 for W { #[verifier::external_body] fn m(&self) { helper(); } }
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { let d = W(0); h.call(&d); }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#;
    let result = verify_crates_with_options(
        "dyn_impl_external_body_calls_helper_that_may_unwind_normal",
        vec![("xn_lib", None, lib_code, &[]), ("main", None, &importer, &[])],
    );
    match result {
        Err(err) => assert_any_vir_error_msg(
            err,
            "where Verus relies on no unwinding; it calls a verified function that may unwind",
        ),
        Ok(_) => panic!("expected an error"),
    }
}

#[test]
fn dyn_impl_external_body_calls_helper_that_may_unwind_recorded() {
    let lib_code = r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct Pd(pub u8);
impl Drop for Pd { fn drop(&mut self) { if self.0 == 1 { panic!("Pd Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body] pub struct ExPd(Pd);
pub trait Tr2 { fn m(&self); }
#[verifier::external_body]
pub fn at2(d: &dyn Tr2) opens_invariants none no_unwind { d.m(); }
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
impl Holder {
    #[verifier::type_invariant] spec fn wf(&self) -> bool { self.inv@.constant() == self.cell.id() }
    pub fn new() -> (h: Holder) {
        let (cell, Tracked(perm)) = PCell::new(1u32);
        let tracked inv = LocalInvariant::<vstd::cell::CellId, PointsTo<u32>, Pred>::new(cell.id(), perm, 0int);
        Holder { cell, inv: Tracked(inv) }
    }
    pub fn get(&self) -> (r: u32) ensures r > 0 {
        proof { use_type_invariant(self); }
        let r;
        open_local_invariant!(self.inv.borrow() => g => { r = self.cell.read(Tracked(&g)); });
        r
    }
    pub fn call(&self, d: &dyn Tr2) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            at2(d);
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
}
} // verus!
"#;
    let importer = r#"use vstd::prelude::*;
use xn_lib::*;
pub struct Pd(pub u8);
impl Drop for Pd { fn drop(&mut self) { if self.0 == 1 { panic!("Pd Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body] pub struct ExPd(Pd);
#[verifier::external_body] pub fn boom() { panic!("boom"); }
pub fn helper() { boom(); }
pub struct W(pub u8);
impl Tr2 for W { #[verifier::external_body] fn m(&self) { helper(); } }
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { let d = W(0); h.call(&d); }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#;
    let result = verify_crates_with_options(
        "dyn_impl_external_body_calls_helper_that_may_unwind_recorded",
        vec![("xn_lib", None, lib_code, &["--no-check-drops"]), ("main", None, &importer, &[])],
    );
    match result {
        Err(err) => assert_any_vir_error_msg(
            err,
            "where Verus relies on no unwinding; it calls a verified function that may unwind",
        ),
        Ok(_) => panic!("expected an error"),
    }
}

// Which plain callee a `no_unwind` claim covers: the claim of a trusted function covers the code
// that the function names itself, to any depth of directly named calls, and nothing that is
// reached through a value of its caller.

/// Builds `dep_code` as a library with plain `rustc` (as cargo builds a dependency: the MIR of
/// generic and `#[inline]` functions is encoded, that of other functions is not unless
/// `encode_mir`) and verifies `main_code`, which uses it as `dep`
fn verify_with_plain_dependency(
    name: &str,
    dep_code: &str,
    encode_mir: bool,
    main_code: &str,
) -> Result<TestErr, TestErr> {
    let dir = tempfile::TempDir::new().expect("temporary directory");
    let src = dir.path().join("dep.rs");
    std::fs::write(&src, dep_code).expect("write the dependency");
    let lib = dir.path().join("libdep.rlib");
    let mut cmd = std::process::Command::new(std::env::var("RUSTC").unwrap_or("rustc".into()));
    cmd.args(["--crate-type=lib", "--crate-name=dep", "--edition=2021", "-o"]).arg(&lib).arg(&src);
    if encode_mir {
        cmd.arg("-Zalways-encode-mir").env("RUSTC_BOOTSTRAP", "1");
    }
    let run = cmd.output().expect("run rustc");
    assert!(run.status.success(), "rustc failed:\n{}", String::from_utf8_lossy(&run.stderr));
    let entry = dir.path().join("main.rs");
    std::fs::write(&entry, format!("{}{}\n{}", FEATURE_PRELUDE, USE_PRELUDE, main_code))
        .expect("write the crate");
    let crate_args = CrateArgs { externs: vec![("dep".to_string(), lib)], ..Default::default() };
    let run = run_verus_with_crate_args(
        &["--crate-name=main"],
        dir.path(),
        &entry,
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
        eprintln!("{name}: failed:\n{rust_output}");
        Err(result)
    } else {
        Ok(result)
    }
}

const COVER_DEP: &str = r#"pub fn helper(n: u32) -> u32 { n.wrapping_add(1) }
pub fn gen<T>(_x: &T) -> u32 { helper(1) }
"#;

const COVER_MAIN: &str = r#"use vstd::prelude::*;
pub struct U(pub u8);
impl Drop for U { fn drop(&mut self) { if self.0 == 1 { panic!("U Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body] pub struct ExU(U);
pub assume_specification<T>[ dep::gen::<T> ](x: &T) -> (r: u32) opens_invariants none no_unwind;
pub fn call(u: &U) -> (r: u32) opens_invariants none no_unwind { dep::gen(u) }
} // verus!
fn main() { let u = U(0); println!("{}", call(&u)); }
"#;

#[test]
fn claimed_generic_names_helper_of_plain_dependency_without_mir() {
    // `gen` is generic, so its MIR is in the library; `helper` is not generic and not
    // `#[inline]`, so its MIR is not. The claim of `gen` covers its helper, which it names itself
    verify_with_plain_dependency(
        "claimed_generic_names_helper_of_plain_dependency_without_mir",
        COVER_DEP,
        false,
        COVER_MAIN,
    )
    .expect("the claim of the specification covers the helper that the code names");
}

#[test]
fn claimed_generic_names_helper_of_plain_dependency_with_mir() {
    // control: the same with the MIR of `helper` available (it is read, and does not unwind)
    verify_with_plain_dependency(
        "claimed_generic_names_helper_of_plain_dependency_with_mir",
        COVER_DEP,
        true,
        COVER_MAIN,
    )
    .expect("accepted");
}

#[test]
fn claimed_generic_names_helper_of_verus_crate() {
    // the helper is an unverified function of a crate that Verus built
    let result = verify_crates_with_options(
        "claimed_generic_names_helper_of_verus_crate",
        vec![
            (
                "cov_lib",
                None,
                r#"use vstd::prelude::*;
verus! {
#[verifier::external]
pub fn helper(n: u32) -> u32 { n.wrapping_add(1) }
#[verifier::external_body]
pub fn gen<T>(_x: &T) -> (r: u32) opens_invariants none no_unwind { helper(1) }
} // verus!
"#,
                &[],
            ),
            (
                "main",
                None,
                r#"use vstd::prelude::*;
use cov_lib::*;
pub struct U(pub u8);
impl Drop for U { fn drop(&mut self) { if self.0 == 1 { panic!("U Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body] pub struct ExU(U);
pub fn call(u: &U) -> (r: u32) opens_invariants none no_unwind { gen(u) }
} // verus!
fn main() { let u = U(0); println!("{}", call(&u)); }
"#,
                &[],
            ),
        ],
    );
    result.expect("the claim of the specification covers the helper that the code names");
}

#[test]
fn claimed_generic_trait_method_of_caller_type_in_verus_crate() {
    // the claimed function calls a trait method on its caller's type: the impl is not its own
    // code, so what the impl names is read, and the helper there drops a `U`
    let result = verify_crates_with_options(
        "claimed_generic_trait_method_of_caller_type_in_verus_crate",
        vec![
            (
                "cov_lib2",
                None,
                r#"use vstd::prelude::*;
verus! {
pub trait Tr { fn m(&self); }
#[verifier::external_body]
pub fn gen<T: Tr>(x: &T) opens_invariants none no_unwind { x.m(); }
} // verus!
"#,
                &[],
            ),
            (
                "main",
                None,
                r#"use vstd::prelude::*;
use cov_lib2::*;
pub struct U(pub u8);
impl Drop for U { fn drop(&mut self) { if self.0 == 1 { panic!("U Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body] pub struct ExU(U);
#[verifier::external_body]
pub fn boom() { let _x = U(1); }
impl Tr for U { #[verifier::external_body] fn m(&self) { boom(); } }
pub fn call(u: &U) opens_invariants none no_unwind { gen(u) }
} // verus!
fn main() { let u = U(0); call(&u); }
"#,
                &[],
            ),
        ],
    );
    match result {
        Err(err) => assert_any_vir_error_msg(err, "may drop a `U`"),
        Ok(_) => panic!("expected an error"),
    }
}

#[test]
fn inert_user_type_trait_impl_in_imported_generic_normal() {
    // (`cs` drops nothing here: the library is built with the check, which rejects a `cs` that drops a `Pd` in
    // `go_s` for every type argument, see `marker_bound_user_type_in_imported_generic`)
    // an imported generic function calls a claimed generic function; the importer instantiates it with a user type that has no `Drop` impl whose trait impl makes a value with an unverified `Drop`
    let lib_code = r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct Pd(pub u8);
impl Drop for Pd { fn drop(&mut self) { if self.0 == 1 { panic!("Pd drop"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body] pub struct ExPd(Pd);
#[verifier::external_body] pub fn mkp() -> (p: Pd) opens_invariants none no_unwind { Pd(1) }
pub trait Mk { type Out; fn mk() -> Self::Out; }
#[verifier::external_body] pub fn cg<T: Mk>() opens_invariants none no_unwind { let _x = T::mk(); }
#[verifier::external_body] pub fn cs<T: Send>() opens_invariants none no_unwind { }
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
impl Holder {
    #[verifier::type_invariant] closed spec fn wf(&self) -> bool { self.inv@.constant() == self.cell.id() }
    pub fn new() -> (h: Holder) {
        let (cell, Tracked(perm)) = PCell::new(1u32);
        let tracked inv = LocalInvariant::<vstd::cell::CellId, PointsTo<u32>, Pred>::new(cell.id(), perm, 0int);
        Holder { cell, inv: Tracked(inv) }
    }
    pub fn get(&self) -> (r: u32) ensures r > 0 {
        proof { use_type_invariant(self); }
        let r;
        open_local_invariant!(self.inv.borrow() => g => { r = self.cell.read(Tracked(&g)); });
        r
    }
    pub fn go<T: Mk>(&self) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            cg::<T>();
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
    pub fn go_s<T: Send>(&self) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            cs::<T>();
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
}
} // verus!
"#;
    let importer = r#"use vstd::prelude::*;
use xl_lib::*;
verus! {
pub struct W(pub u8);
impl Mk for W { type Out = Pd; fn mk() -> Pd { mkp() } }
pub fn run(h: &Holder) { h.go::<W>(); }
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { run(&h); }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#;
    let result = verify_crates_with_options(
        "inert_user_type_trait_impl_in_imported_generic_normal",
        vec![("xl_lib", None, lib_code, &[]), ("main", None, importer, &[])],
    );
    match result {
        Err(err) => assert_any_vir_error_msg(err, "may drop a `xl_lib::Pd`"),
        Ok(_) => panic!("expected an error"),
    }
}

#[test]
fn inert_user_type_trait_impl_in_imported_generic_recorded() {
    // the same with a library built with `--no-check-drops`
    let lib_code = r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct Pd(pub u8);
impl Drop for Pd { fn drop(&mut self) { if self.0 == 1 { panic!("Pd drop"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body] pub struct ExPd(Pd);
#[verifier::external_body] pub fn mkp() -> (p: Pd) opens_invariants none no_unwind { Pd(1) }
pub trait Mk { type Out; fn mk() -> Self::Out; }
#[verifier::external_body] pub fn cg<T: Mk>() opens_invariants none no_unwind { let _x = T::mk(); }
#[verifier::external_body] pub fn cs<T: Send>() opens_invariants none no_unwind { let _x = mkp(); }
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
impl Holder {
    #[verifier::type_invariant] closed spec fn wf(&self) -> bool { self.inv@.constant() == self.cell.id() }
    pub fn new() -> (h: Holder) {
        let (cell, Tracked(perm)) = PCell::new(1u32);
        let tracked inv = LocalInvariant::<vstd::cell::CellId, PointsTo<u32>, Pred>::new(cell.id(), perm, 0int);
        Holder { cell, inv: Tracked(inv) }
    }
    pub fn get(&self) -> (r: u32) ensures r > 0 {
        proof { use_type_invariant(self); }
        let r;
        open_local_invariant!(self.inv.borrow() => g => { r = self.cell.read(Tracked(&g)); });
        r
    }
    pub fn go<T: Mk>(&self) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            cg::<T>();
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
    pub fn go_s<T: Send>(&self) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            cs::<T>();
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
}
} // verus!
"#;
    let importer = r#"use vstd::prelude::*;
use xl_lib::*;
verus! {
pub struct W(pub u8);
impl Mk for W { type Out = Pd; fn mk() -> Pd { mkp() } }
pub fn run(h: &Holder) { h.go::<W>(); }
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { run(&h); }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#;
    let result = verify_crates_with_options(
        "inert_user_type_trait_impl_in_imported_generic_recorded",
        vec![("xl_lib", None, lib_code, &["--no-check-drops"]), ("main", None, importer, &[])],
    );
    match result {
        Err(err) => assert_any_vir_error_msg(err, "may drop a `xl_lib::Pd`"),
        Ok(_) => panic!("expected an error"),
    }
}

#[test]
fn marker_bound_user_type_in_imported_generic() {
    // the claimed function has only a `Send` bound on its type parameter; it is read like every generic claimed function, and its body drops a value with an unverified `Drop` impl (its claim is false)
    // (the recorded variant: `inert_user_type_trait_impl_in_imported_generic_recorded`)
    let lib_code = r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct Pd(pub u8);
impl Drop for Pd { fn drop(&mut self) { if self.0 == 1 { panic!("Pd drop"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body] pub struct ExPd(Pd);
#[verifier::external_body] pub fn mkp() -> (p: Pd) opens_invariants none no_unwind { Pd(1) }
pub trait Mk { type Out; fn mk() -> Self::Out; }
#[verifier::external_body] pub fn cg<T: Mk>() opens_invariants none no_unwind { let _x = T::mk(); }
#[verifier::external_body] pub fn cs<T: Send>() opens_invariants none no_unwind { let _x = mkp(); }
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
impl Holder {
    #[verifier::type_invariant] closed spec fn wf(&self) -> bool { self.inv@.constant() == self.cell.id() }
    pub fn new() -> (h: Holder) {
        let (cell, Tracked(perm)) = PCell::new(1u32);
        let tracked inv = LocalInvariant::<vstd::cell::CellId, PointsTo<u32>, Pred>::new(cell.id(), perm, 0int);
        Holder { cell, inv: Tracked(inv) }
    }
    pub fn get(&self) -> (r: u32) ensures r > 0 {
        proof { use_type_invariant(self); }
        let r;
        open_local_invariant!(self.inv.borrow() => g => { r = self.cell.read(Tracked(&g)); });
        r
    }
    pub fn go<T: Mk>(&self) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            cg::<T>();
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
    pub fn go_s<T: Send>(&self) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            cs::<T>();
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
}
} // verus!
"#;
    let importer = r#"use vstd::prelude::*;
use xl_lib::*;
verus! {
pub struct W(pub u8);
impl Mk for W { type Out = Pd; fn mk() -> Pd { mkp() } }
pub fn run(h: &Holder) { h.go_s::<W>(); }
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { run(&h); }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#;
    let result = verify_crates_with_options(
        "marker_bound_user_type_in_imported_generic",
        vec![("xl_lib", None, lib_code, &[]), ("main", None, importer, &[])],
    );
    // (`cs::<T>` is selected without knowing `T` and drops a `Pd` whatever `T` is: the library, which is built
    // with the check, is rejected for `go_s` whether or not anything instantiates it)
    match result {
        Err(err) => assert_vir_error_msg(
            err,
            "this calls `cs`, which may drop a `Pd`, whose `Drop` impl is not verified",
        ),
        Ok(_) => panic!("expected an error"),
    }
}

#[test]
fn conditional_claim_helper_of_library_in_importer_impl_normal() {
    // the importer's impl method calls a library function with `no_unwind when b` with `false`: the function is read, the condition is not checked there
    let lib_code = r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct Pd(pub u8);
impl Drop for Pd { fn drop(&mut self) { if self.0 == 1 { panic!("Pd drop"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body] pub struct ExPd(Pd);
pub trait Tr2 { fn m(&self); }
#[verifier::external_body] pub fn lhelper(b: bool) opens_invariants none no_unwind when b { let _x = Pd(1); }
#[verifier::external_body]
pub fn at2(d: &dyn Tr2) opens_invariants none no_unwind { d.m(); }
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
impl Holder {
    #[verifier::type_invariant] closed spec fn wf(&self) -> bool { self.inv@.constant() == self.cell.id() }
    pub fn new() -> (h: Holder) {
        let (cell, Tracked(perm)) = PCell::new(1u32);
        let tracked inv = LocalInvariant::<vstd::cell::CellId, PointsTo<u32>, Pred>::new(cell.id(), perm, 0int);
        Holder { cell, inv: Tracked(inv) }
    }
    pub fn get(&self) -> (r: u32) ensures r > 0 {
        proof { use_type_invariant(self); }
        let r;
        open_local_invariant!(self.inv.borrow() => g => { r = self.cell.read(Tracked(&g)); });
        r
    }
    pub fn call(&self, d: &dyn Tr2) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            at2(d);
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
}
} // verus!
"#;
    let importer = r#"use vstd::prelude::*;
use xl_lib::*;
verus! {
pub struct W(pub u8);
impl Tr2 for W { #[verifier::external_body] fn m(&self) { lhelper(false); } }
} // verus!
#[allow(dead_code)] fn plain_drop() { let _x = Pd(1); }
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { let d = W(0); h.call(&d); }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#;
    let result = verify_crates_with_options(
        "conditional_claim_helper_of_library_in_importer_impl_normal",
        vec![("xl_lib", None, lib_code, &[]), ("main", None, importer, &[])],
    );
    match result {
        Err(err) => assert_any_vir_error_msg(err, "may drop a `xl_lib::Pd`"),
        Ok(_) => panic!("expected an error"),
    }
}

#[test]
fn conditional_claim_helper_of_library_in_importer_impl_recorded() {
    // the same with a library built with `--no-check-drops`
    let lib_code = r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct Pd(pub u8);
impl Drop for Pd { fn drop(&mut self) { if self.0 == 1 { panic!("Pd drop"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body] pub struct ExPd(Pd);
pub trait Tr2 { fn m(&self); }
#[verifier::external_body] pub fn lhelper(b: bool) opens_invariants none no_unwind when b { let _x = Pd(1); }
#[verifier::external_body]
pub fn at2(d: &dyn Tr2) opens_invariants none no_unwind { d.m(); }
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
impl Holder {
    #[verifier::type_invariant] closed spec fn wf(&self) -> bool { self.inv@.constant() == self.cell.id() }
    pub fn new() -> (h: Holder) {
        let (cell, Tracked(perm)) = PCell::new(1u32);
        let tracked inv = LocalInvariant::<vstd::cell::CellId, PointsTo<u32>, Pred>::new(cell.id(), perm, 0int);
        Holder { cell, inv: Tracked(inv) }
    }
    pub fn get(&self) -> (r: u32) ensures r > 0 {
        proof { use_type_invariant(self); }
        let r;
        open_local_invariant!(self.inv.borrow() => g => { r = self.cell.read(Tracked(&g)); });
        r
    }
    pub fn call(&self, d: &dyn Tr2) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            at2(d);
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
}
} // verus!
"#;
    let importer = r#"use vstd::prelude::*;
use xl_lib::*;
verus! {
pub struct W(pub u8);
impl Tr2 for W { #[verifier::external_body] fn m(&self) { lhelper(false); } }
} // verus!
#[allow(dead_code)] fn plain_drop() { let _x = Pd(1); }
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { let d = W(0); h.call(&d); }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#;
    let result = verify_crates_with_options(
        "conditional_claim_helper_of_library_in_importer_impl_recorded",
        vec![("xl_lib", None, lib_code, &["--no-check-drops"]), ("main", None, importer, &[])],
    );
    match result {
        Err(err) => assert_any_vir_error_msg(err, "may drop a `xl_lib::Pd`"),
        Ok(_) => panic!("expected an error"),
    }
}

#[test]
fn user_trait_on_u8_in_imported_generic_normal() {
    // (`cs` drops nothing here, as in `inert_user_type_trait_impl_in_imported_generic_normal`)
    // the library implements its trait for `u8`; the importer instantiates a generic function of the library, which calls a claimed generic function, with it
    let lib_code = r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct Pd(pub u8);
impl Drop for Pd { fn drop(&mut self) { if self.0 == 1 { panic!("Pd drop"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body] pub struct ExPd(Pd);
#[verifier::external_body] pub fn mkp() -> (p: Pd) opens_invariants none no_unwind { Pd(1) }
pub trait Mk { type Out; fn mk() -> Self::Out; }
impl Mk for u8 { type Out = Pd; fn mk() -> Pd { mkp() } }
#[verifier::external_body] pub fn cg<T: Mk>() opens_invariants none no_unwind { let _x = T::mk(); }
#[verifier::external_body] pub fn cs<T: Send>() opens_invariants none no_unwind { }
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
impl Holder {
    #[verifier::type_invariant] closed spec fn wf(&self) -> bool { self.inv@.constant() == self.cell.id() }
    pub fn new() -> (h: Holder) {
        let (cell, Tracked(perm)) = PCell::new(1u32);
        let tracked inv = LocalInvariant::<vstd::cell::CellId, PointsTo<u32>, Pred>::new(cell.id(), perm, 0int);
        Holder { cell, inv: Tracked(inv) }
    }
    pub fn get(&self) -> (r: u32) ensures r > 0 {
        proof { use_type_invariant(self); }
        let r;
        open_local_invariant!(self.inv.borrow() => g => { r = self.cell.read(Tracked(&g)); });
        r
    }
    pub fn go<T: Mk>(&self) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            cg::<T>();
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
    pub fn go_s<T: Send>(&self) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            cs::<T>();
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
}
} // verus!
"#;
    let importer = r#"use vstd::prelude::*;
use xl_lib::*;
verus! {
pub fn run(h: &Holder) { h.go::<u8>(); }
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { run(&h); }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#;
    let result = verify_crates_with_options(
        "user_trait_on_u8_in_imported_generic_normal",
        vec![("xl_lib", None, lib_code, &[]), ("main", None, importer, &[])],
    );
    match result {
        Err(err) => assert_any_vir_error_msg(err, "may drop a `xl_lib::Pd`"),
        Ok(_) => panic!("expected an error"),
    }
}

#[test]
fn user_trait_on_u8_in_imported_generic_recorded() {
    // the same with a library built with `--no-check-drops`
    let lib_code = r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct Pd(pub u8);
impl Drop for Pd { fn drop(&mut self) { if self.0 == 1 { panic!("Pd drop"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body] pub struct ExPd(Pd);
#[verifier::external_body] pub fn mkp() -> (p: Pd) opens_invariants none no_unwind { Pd(1) }
pub trait Mk { type Out; fn mk() -> Self::Out; }
impl Mk for u8 { type Out = Pd; fn mk() -> Pd { mkp() } }
#[verifier::external_body] pub fn cg<T: Mk>() opens_invariants none no_unwind { let _x = T::mk(); }
#[verifier::external_body] pub fn cs<T: Send>() opens_invariants none no_unwind { let _x = mkp(); }
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
impl Holder {
    #[verifier::type_invariant] closed spec fn wf(&self) -> bool { self.inv@.constant() == self.cell.id() }
    pub fn new() -> (h: Holder) {
        let (cell, Tracked(perm)) = PCell::new(1u32);
        let tracked inv = LocalInvariant::<vstd::cell::CellId, PointsTo<u32>, Pred>::new(cell.id(), perm, 0int);
        Holder { cell, inv: Tracked(inv) }
    }
    pub fn get(&self) -> (r: u32) ensures r > 0 {
        proof { use_type_invariant(self); }
        let r;
        open_local_invariant!(self.inv.borrow() => g => { r = self.cell.read(Tracked(&g)); });
        r
    }
    pub fn go<T: Mk>(&self) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            cg::<T>();
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
    pub fn go_s<T: Send>(&self) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            cs::<T>();
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
}
} // verus!
"#;
    let importer = r#"use vstd::prelude::*;
use xl_lib::*;
verus! {
pub fn run(h: &Holder) { h.go::<u8>(); }
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { run(&h); }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#;
    let result = verify_crates_with_options(
        "user_trait_on_u8_in_imported_generic_recorded",
        vec![("xl_lib", None, lib_code, &["--no-check-drops"]), ("main", None, importer, &[])],
    );
    match result {
        Err(err) => assert_any_vir_error_msg(err, "may drop a `xl_lib::Pd`"),
        Ok(_) => panic!("expected an error"),
    }
}

#[test]
fn user_trait_on_u8_marker_bound_in_imported_generic() {
    // control: the same impl, but the claimed function of the library has only a `Send` bound
    let lib_code = r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct Pd(pub u8);
impl Drop for Pd { fn drop(&mut self) { if self.0 == 1 { panic!("Pd drop"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body] pub struct ExPd(Pd);
#[verifier::external_body] pub fn mkp() -> (p: Pd) opens_invariants none no_unwind { Pd(1) }
pub trait Mk { type Out; fn mk() -> Self::Out; }
impl Mk for u8 { type Out = Pd; fn mk() -> Pd { mkp() } }
#[verifier::external_body] pub fn cg<T: Mk>() opens_invariants none no_unwind { let _x = T::mk(); }
#[verifier::external_body] pub fn cs<T: Send>() opens_invariants none no_unwind { }
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
impl Holder {
    #[verifier::type_invariant] closed spec fn wf(&self) -> bool { self.inv@.constant() == self.cell.id() }
    pub fn new() -> (h: Holder) {
        let (cell, Tracked(perm)) = PCell::new(1u32);
        let tracked inv = LocalInvariant::<vstd::cell::CellId, PointsTo<u32>, Pred>::new(cell.id(), perm, 0int);
        Holder { cell, inv: Tracked(inv) }
    }
    pub fn get(&self) -> (r: u32) ensures r > 0 {
        proof { use_type_invariant(self); }
        let r;
        open_local_invariant!(self.inv.borrow() => g => { r = self.cell.read(Tracked(&g)); });
        r
    }
    pub fn go<T: Mk>(&self) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            cg::<T>();
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
    pub fn go_s<T: Send>(&self) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            cs::<T>();
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
}
} // verus!
"#;
    let importer = r#"use vstd::prelude::*;
use xl_lib::*;
verus! {
pub fn run(h: &Holder) { h.go_s::<u8>(); }
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { run(&h); }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#;
    let result = verify_crates_with_options(
        "user_trait_on_u8_marker_bound_in_imported_generic",
        vec![("xl_lib", None, lib_code, &[]), ("main", None, importer, &[])],
    );
    match result {
        Ok(_) => {}
        Err(err) => panic!("expected no error, got {err:?}"),
    }
}

#[test]
fn std_callee_user_hash_impl_in_imported_generic() {
    // the library has a claimed generic function that calls `HashMap::insert`; the importer gives it a key type of its own whose `Hash` impl drops a value of the library's `Pd`
    let lib_code = r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct Pd(pub u8);
impl Drop for Pd { fn drop(&mut self) { if self.0 == 1 { panic!("Pd drop"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body] pub struct ExPd(Pd);
#[verifier::external_body] pub fn mkp() -> (p: Pd) opens_invariants none no_unwind { Pd(1) }
#[verifier::external_body] pub fn hm<K: std::hash::Hash + Eq>(m: &mut std::collections::HashMap<K, u8>, k: K) opens_invariants none no_unwind { m.insert(k, 1); }
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
impl Holder {
    #[verifier::type_invariant] closed spec fn wf(&self) -> bool { self.inv@.constant() == self.cell.id() }
    pub fn new() -> (h: Holder) {
        let (cell, Tracked(perm)) = PCell::new(1u32);
        let tracked inv = LocalInvariant::<vstd::cell::CellId, PointsTo<u32>, Pred>::new(cell.id(), perm, 0int);
        Holder { cell, inv: Tracked(inv) }
    }
    pub fn get(&self) -> (r: u32) ensures r > 0 {
        proof { use_type_invariant(self); }
        let r;
        open_local_invariant!(self.inv.borrow() => g => { r = self.cell.read(Tracked(&g)); });
        r
    }
    pub fn go<K: std::hash::Hash + Eq>(&self, m: &mut std::collections::HashMap<K, u8>, k: K) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            hm(m, k);
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
}
} // verus!
"#;
    let importer = r#"use vstd::prelude::*;
use xl_lib::*;
#[derive(PartialEq, Eq)]
pub struct W(pub u8);
impl std::hash::Hash for W { fn hash<H: std::hash::Hasher>(&self, h: &mut H) { let _x = Pd(1); self.0.hash(h); } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body] pub struct ExW(W);
#[verifier::external_body] pub fn mkw() -> W { W(0) }
#[verifier::external_body] pub fn mkm() -> std::collections::HashMap<W, u8> { std::collections::HashMap::new() }
pub fn run(h: &Holder) { let mut m = mkm(); let k = mkw(); h.go(&mut m, k); }
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { run(&h); }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#;
    let result = verify_crates_with_options(
        "std_callee_user_hash_impl_in_imported_generic",
        vec![("xl_lib", None, lib_code, &[]), ("main", None, importer, &[])],
    );
    match result {
        Err(err) => assert_any_vir_error_msg(err, "may drop a `xl_lib::Pd`"),
        Ok(_) => panic!("expected an error"),
    }
}

// A verified generic function that nothing in the library instantiates, whose invariant block passes a
// value of a type that does not depend on the type parameter to a callee that drops it: the check of the
// function with its own parameters finds it, in the library built normally and as a recorded finding.

/// A callee that Verus does not verify, and that drops what it is given
const RECORDED_CALLEE_ITEMS: &str =
    "#[verifier::external_body] pub fn eat_ext<T>(t: T) opens_invariants none no_unwind { }\n";

const RECORDED_GO_CALLEE: &str = r#"    pub fn go<T>(&self) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat_ext(mkp());
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
"#;

/// The control: the callee drops a value of the type parameter
const RECORDED_GO_CALLEE_PARAM: &str = r#"    pub fn go<T>(&self, d: T) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat_ext(d);
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
"#;

#[test]
fn callee_finding_of_generic_function_is_an_error_of_the_library() {
    let lib = recorded_lib(RECORDED_GO_CALLEE, RECORDED_CALLEE_ITEMS, "");
    match verify_crates_with_options(
        "callee_finding_of_generic_function_is_an_error_of_the_library",
        vec![("xb_lib", None, &lib, &[])],
    ) {
        Err(err) => assert_vir_error_msg(
            err,
            "this calls `eat_ext`, which may drop a `PanickingDrop`, whose `Drop` impl is not verified",
        ),
        Ok(_) => panic!("expected an error"),
    }
}

#[test]
fn callee_finding_of_generic_function_is_recorded_and_reported_by_importer() {
    let lib = recorded_lib(RECORDED_GO_CALLEE, RECORDED_CALLEE_ITEMS, "");
    let importer = recorded_importer("", "");
    let mut warnings = vec![];
    let result = verify_crates_logging_warnings(
        "callee_finding_of_generic_function_is_recorded_and_reported_by_importer",
        vec![("xb_lib", None, &lib, &["--no-check-drops"][..]), ("main", None, &importer, &[][..])],
        &mut warnings,
    );
    let (_, lib_warnings) = warnings.iter().find(|(c, _)| c == "xb_lib").expect("library built");
    assert!(lib_warnings.iter().any(|w| w.contains("found 1 problem in it")), "{lib_warnings:?}");
    match result {
        Err(err) => assert!(
            err.errors.len() == 1
                && err.errors[0].message.contains(RECORDED_MSG)
                && err.errors[0].message.contains("found a problem in `Holder::go`")
                && err.errors[0]
                    .message
                    .contains("this calls `eat_ext`, which may drop a `PanickingDrop`"),
            "{:?}",
            err.errors.iter().map(|e| e.message.clone()).collect::<Vec<_>>()
        ),
        Ok(_) => panic!("expected an error"),
    }
}

#[test]
fn callee_finding_of_generic_function_is_accepted_by_importer_without_the_check() {
    let lib = recorded_lib(RECORDED_GO_CALLEE, RECORDED_CALLEE_ITEMS, "");
    let importer = recorded_importer("", "");
    let result = recorded_two_crates(
        "callee_finding_of_generic_function_is_accepted_by_importer_without_the_check",
        &lib,
        &["--no-check-drops"],
        &importer,
        &["--no-check-drops"],
    );
    assert!(result.is_ok(), "expected Ok: {:?}", result.err().map(|e| e.errors));
}

#[test]
fn callee_finding_control_value_of_the_parameter_type_is_accepted() {
    let lib = recorded_lib(RECORDED_GO_CALLEE_PARAM, RECORDED_CALLEE_ITEMS, "");
    let importer = recorded_importer("", "");
    let result = recorded_two_crates(
        "callee_finding_control_value_of_the_parameter_type_is_accepted",
        &lib,
        &["--no-check-drops"],
        &importer,
        &[],
    );
    assert!(result.is_ok(), "expected Ok: {:?}", result.err().map(|e| e.errors));
}

/// The importing crate instantiates `Holder::go` in verified code (the instances that code which Verus does not
/// verify makes are not checked, and in a library crate `main` is not an entry point, so a call there would
/// leave the crate without an instance of `go`, and the recorded finding would be the only one)
const RECORDED_INSTANTIATES_GO: &str = "verus! { pub fn run(h: &Holder) { h.go::<u8>(); } }\n";

// A recorded finding and the importing crate's own finding of the same drop, in a generic function
// that the importer instantiates, are one error

#[test]
fn recorded_callee_finding_and_own_finding_of_instance_are_one_error() {
    let lib = recorded_lib(RECORDED_GO_CALLEE, RECORDED_CALLEE_ITEMS, "");
    let importer = recorded_importer(RECORDED_INSTANTIATES_GO, "");
    match recorded_two_crates(
        "recorded_callee_finding_and_own_finding_of_instance_are_one_error",
        &lib,
        &["--no-check-drops"],
        &importer,
        &[],
    ) {
        Err(err) => assert!(
            err.errors.len() == 1 && err.errors[0].message.contains(RECORDED_MSG),
            "{:?}",
            err.errors.iter().map(|e| e.message.clone()).collect::<Vec<_>>()
        ),
        Ok(_) => panic!("expected an error"),
    }
}

#[test]
fn recorded_body_finding_and_own_finding_of_instance_are_one_error() {
    let lib = recorded_lib(RECORDED_GO, "", "");
    let importer = recorded_importer(RECORDED_INSTANTIATES_GO, "");
    match recorded_two_crates(
        "recorded_body_finding_and_own_finding_of_instance_are_one_error",
        &lib,
        &["--no-check-drops"],
        &importer,
        &[],
    ) {
        Err(err) => assert!(
            err.errors.len() == 1 && err.errors[0].message.contains(RECORDED_MSG),
            "{:?}",
            err.errors.iter().map(|e| e.message.clone()).collect::<Vec<_>>()
        ),
        Ok(_) => panic!("expected an error"),
    }
}

// A verified generic function that nothing in the library instantiates, whose invariant block passes a tuple of a
// value of the type parameter and a value of a type that does not depend on it to a callee that drops it: the
// check of the function with its own parameters finds the part that does not depend on the parameter.

/// A callee that Verus does not verify, and that drops what it is given
const RECORDED_MIXED_ITEMS: &str =
    "#[verifier::external_body] pub fn eat_ext<T>(t: T) opens_invariants none no_unwind { }\n";

const RECORDED_GO_MIXED: &str = r#"    pub fn go<T>(&self, d: T) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat_ext((d, mkp()));
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
"#;

/// The control: the tuple holds a `u8`
const RECORDED_GO_MIXED_HARMLESS: &str = r#"    pub fn go<T>(&self, d: T) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat_ext((d, 1u8));
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
"#;

#[test]
fn mixed_value_finding_of_generic_function_is_recorded_and_reported_by_importer() {
    let lib = recorded_lib(RECORDED_GO_MIXED, RECORDED_MIXED_ITEMS, "");
    let importer = recorded_importer("", "");
    let mut warnings = vec![];
    let result = verify_crates_logging_warnings(
        "mixed_value_finding_of_generic_function_is_recorded_and_reported_by_importer",
        vec![("xb_lib", None, &lib, &["--no-check-drops"][..]), ("main", None, &importer, &[][..])],
        &mut warnings,
    );
    let (_, lib_warnings) = warnings.iter().find(|(c, _)| c == "xb_lib").expect("library built");
    assert!(lib_warnings.iter().any(|w| w.contains("found 1 problem in it")), "{lib_warnings:?}");
    match result {
        Err(err) => assert!(
            err.errors.len() == 1
                && err.errors[0].message.contains(RECORDED_MSG)
                && err.errors[0].message.contains("found a problem in `Holder::go`")
                && err.errors[0]
                    .message
                    .contains("this calls `eat_ext`, which may drop a `PanickingDrop`"),
            "{:?}",
            err.errors.iter().map(|e| e.message.clone()).collect::<Vec<_>>()
        ),
        Ok(_) => panic!("expected an error"),
    }
}

#[test]
fn mixed_value_finding_of_generic_function_is_an_error_of_the_library() {
    let lib = recorded_lib(RECORDED_GO_MIXED, RECORDED_MIXED_ITEMS, "");
    match verify_crates_with_options(
        "mixed_value_finding_of_generic_function_is_an_error_of_the_library",
        vec![("xb_lib", None, &lib, &[])],
    ) {
        Err(err) => assert_vir_error_msg(
            err,
            "this calls `eat_ext`, which may drop a `PanickingDrop`, whose `Drop` impl is not verified",
        ),
        Ok(_) => panic!("expected an error"),
    }
}

#[test]
fn mixed_value_control_tuple_with_a_u8_is_accepted() {
    let lib = recorded_lib(RECORDED_GO_MIXED_HARMLESS, RECORDED_MIXED_ITEMS, "");
    let importer = recorded_importer("", "");
    let result = recorded_two_crates(
        "mixed_value_control_tuple_with_a_u8_is_accepted",
        &lib,
        &["--no-check-drops"],
        &importer,
        &[],
    );
    assert!(result.is_ok(), "expected Ok: {:?}", result.err().map(|e| e.errors));
}

// A library built with `--no-check-drops` records a finding in a generic function; a crate in the middle re-exports the
// library, and the importer at the end instantiates the function with the check on. The importer's own finding of
// the same drop names the paths through the middle crate, and the recorded one the library's: one error.

#[test]
fn recorded_finding_of_generic_function_is_one_error_through_a_reexporting_crate() {
    let lib = recorded_lib(RECORDED_GO_MIXED, RECORDED_MIXED_ITEMS, "");
    let mid =
        "use vstd::prelude::*;\npub use xb_lib::*;\nverus! { pub fn mid_fn() -> (r: u8) { 1 } }\n";
    let importer = "use vstd::prelude::*;\nuse mid::*;\nfn main() {\n    let h = Holder::new();\n    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go::<u8>(1u8); }));\n    println!(\"caught panic: {} get() = {}\", r.is_err(), h.get());\n}\n";
    let result = verify_crates_with_options(
        "recorded_finding_of_generic_function_is_one_error_through_a_reexporting_crate",
        vec![
            ("xb_lib", None, &lib, &["--no-check-drops"][..]),
            ("mid", Some(vec!["xb_lib"]), mid, &["--no-check-drops"][..]),
            ("main", Some(vec!["mid"]), importer, &[][..]),
        ],
    );
    match result {
        Err(err) => assert!(
            err.errors.len() == 1
                && err.errors[0].message.contains(RECORDED_MSG)
                && err.errors[0].message.contains("found a problem in `Holder::go`"),
            "{:?}",
            err.errors.iter().map(|e| e.message.clone()).collect::<Vec<_>>()
        ),
        Ok(_) => panic!("expected an error"),
    }
}

#[test]
fn recorded_finding_of_generic_function_is_accepted_through_a_reexporting_crate_by_unchecked_importer()
 {
    let lib = recorded_lib(RECORDED_GO_MIXED, RECORDED_MIXED_ITEMS, "");
    let mid =
        "use vstd::prelude::*;\npub use xb_lib::*;\nverus! { pub fn mid_fn() -> (r: u8) { 1 } }\n";
    let importer = "use vstd::prelude::*;\nuse mid::*;\nfn main() {\n    let h = Holder::new();\n    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go::<u8>(1u8); }));\n    println!(\"caught panic: {} get() = {}\", r.is_err(), h.get());\n}\n";
    let result = verify_crates_with_options(
        "recorded_finding_of_generic_function_is_accepted_through_a_reexporting_crate_by_unchecked_importer",
        vec![
            ("xb_lib", None, &lib, &["--no-check-drops"][..]),
            ("mid", Some(vec!["xb_lib"]), mid, &["--no-check-drops"][..]),
            ("main", Some(vec!["mid"]), importer, &["--no-check-drops"][..]),
        ],
    );
    assert!(result.is_ok(), "expected Ok: {:?}", result.err().map(|e| e.errors));
}

// A verified generic function that nothing in the library instantiates makes a `dyn` value from a type that mentions its
// type parameter (`Sd<T>`) and calls a method of it in an invariant block: the impl `impl<T> Dy for Sd<T>` is selected
// without knowing `T`, and its method drops an unverified type, in every instance.

const RECORDED_DYN_ITEMS: &str = "pub trait Dy { fn m(&self) opens_invariants none no_unwind; }\npub struct Sd<T>(pub T);\nimpl<T> Dy for Sd<T> { #[verifier::external_body] fn m(&self) { let _p = PanickingDrop(1); } }\n";

const RECORDED_GO_DYN: &str = r#"    pub fn go<T>(&self, d: T) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            let s = Sd(d); let r: &dyn Dy = &s; r.m();
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
"#;

#[test]
fn dyn_from_type_that_mentions_parameter_is_recorded_and_reported_by_importer() {
    let lib = recorded_lib(RECORDED_GO_DYN, RECORDED_DYN_ITEMS, "");
    let importer = recorded_importer("", "");
    expect_recorded(
        recorded_two_crates(
            "dyn_from_type_that_mentions_parameter_is_recorded_and_reported_by_importer",
            &lib,
            &["--no-check-drops"],
            &importer,
            &[],
        ),
        "Holder::go",
    );
}

#[test]
fn dyn_from_type_that_mentions_parameter_is_an_error_of_the_library() {
    let lib = recorded_lib(RECORDED_GO_DYN, RECORDED_DYN_ITEMS, "");
    match verify_crates_with_options(
        "dyn_from_type_that_mentions_parameter_is_an_error_of_the_library",
        vec![("xb_lib", None, &lib, &[])],
    ) {
        Err(err) => assert_vir_error_msg(
            err,
            "this calls `Dy::m`, which may drop a `PanickingDrop`, whose `Drop` impl is not verified",
        ),
        Ok(_) => panic!("expected an error"),
    }
}

/// An export that the build before the vtable facts of generic functions wrote has facts of
/// the older version: the importer refuses it and says to rebuild the library.
#[test]
fn export_with_older_facts_version_is_refused() {
    let dir = tempfile::TempDir::new().expect("temporary directory");
    let (rlib, vir) = (dir.path().join("libold_lib.rlib"), dir.path().join("old_lib.vir"));
    let write = |name: &str, code: &str| {
        let entry = dir.path().join(format!("{name}.rs"));
        std::fs::write(&entry, format!("{}{}\n{}", FEATURE_PRELUDE, USE_PRELUDE, code))
            .expect("write the crate");
        entry
    };
    let lib = write("old_lib", "verus! { pub struct S { pub x: u8 } } // verus!\n");
    let run = run_verus_with_crate_args(
        &["--crate-name=old_lib"],
        dir.path(),
        &lib,
        true,
        true,
        &CrateArgs { export: Some((rlib.clone(), vir.clone())), ..Default::default() },
    );
    assert!(run.status.success(), "{}", String::from_utf8_lossy(&run.stderr));
    // The facts start with their version (a number of 4 bytes) and the number of functions that
    // they list (8 bytes): that is the one place in the file where the new version is followed by
    // a small number of 8 bytes.
    let mut bytes = std::fs::read(&vir).expect("read the export");
    let at: Vec<usize> = (0..bytes.len() - 12)
        .filter(|&i| {
            bytes[i..i + 4] == 7u32.to_le_bytes()
                && u64::from_le_bytes(
                    std::convert::TryInto::try_into(&bytes[i + 4..i + 12]).unwrap(),
                ) < 100_000
        })
        .collect();
    assert_eq!(at.len(), 1, "the version is where the test expects it: {at:?}");
    bytes[at[0]..at[0] + 4].copy_from_slice(&6u32.to_le_bytes());
    std::fs::write(&vir, bytes).expect("write the export");
    let main = write("main", "fn main() {}\n");
    let run = run_verus_with_crate_args(
        &["--crate-name=main"],
        dir.path(),
        &main,
        true,
        true,
        &CrateArgs { deps: vec![("old_lib".to_string(), rlib, vir)], ..Default::default() },
    );
    assert!(!run.status.success());
    let stderr = String::from_utf8_lossy(&run.stderr);
    assert!(
        stderr.contains("has facts of version 6, expected 7")
            && stderr.contains("it may need to be rebuilt by Verus"),
        "{stderr}"
    );
}

#[test]
fn dyn_vtables_of_unread_constant_in_imported_crate() {
    // a constant of the imported crate that depends on a parameter holds a `dyn Tr` value that its check could not read (a chain of constants deeper than it reads): the crate exports that its vtables are not known for any trait, and a call of `Tr::clear` through `dyn` in an invariant block here fails
    let result = verify_crates_with_options(
        "dyn_vtables_of_unread_constant_in_imported_crate",
        vec![
            (
                "liba",
                None,
                r#"use vstd::prelude::*;
use std::marker::PhantomData;
verus! {
pub trait Tr { fn clear(&self) opens_invariants none no_unwind; }
pub trait Tr2 { fn clear2(&self) opens_invariants none no_unwind; }
pub struct Q<U>(pub PhantomData<U>);
impl<U> Tr for Q<U> { #[verifier::external_body] fn clear(&self) { } }
pub struct Q2<U>(pub PhantomData<U>);
impl<U> Tr2 for Q2<U> { #[verifier::external_body] fn clear2(&self) { } }
pub struct Z;
impl Tr for Z { #[verifier::external_body] fn clear(&self) { } }
impl Tr2 for Z { #[verifier::external_body] fn clear2(&self) { } }
#[verifier::external_body] pub fn mk<U: 'static>() -> &'static dyn Tr { Gd::<U>::C0 }
pub fn lib_go<U: 'static>() { let _d = mk::<U>(); }
} // verus!
pub struct Gd<U>(pub PhantomData<U>);
impl<U: 'static> Gd<U> {
    const C0: &'static dyn Tr = Self::C1;
    const C1: &'static dyn Tr = Self::C2;
    const C2: &'static dyn Tr = Self::C3;
    const C3: &'static dyn Tr = Self::C4;
    const C4: &'static dyn Tr = Self::C5;
    const C5: &'static dyn Tr = Self::C6;
    const C6: &'static dyn Tr = Self::C7;
    const C7: &'static dyn Tr = Self::C8;
    const C8: &'static dyn Tr = Self::C9;
    const C9: &'static dyn Tr = Self::C10;
    const C10: &'static dyn Tr = Self::C11;
    const C11: &'static dyn Tr = Self::C12;
    const C12: &'static dyn Tr = Self::C13;
    const C13: &'static dyn Tr = Self::C14;
    const C14: &'static dyn Tr = Self::C15;
    const C15: &'static dyn Tr = Self::C16;
    const C16: &'static dyn Tr = Self::C17;
    const C17: &'static dyn Tr = Self::C18;
    const C18: &'static dyn Tr = Self::C19;
    const C19: &'static dyn Tr = Self::C20;
    const C20: &'static dyn Tr = &Q(PhantomData::<U>);
}
"#,
                &[],
            ),
            (
                "mainb",
                None,
                r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
use liba::*;
verus! {
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
impl Holder {
    #[verifier::type_invariant] spec fn wf(&self) -> bool { self.inv@.constant() == self.cell.id() }
    pub fn new() -> (h: Holder) {
        let (cell, Tracked(perm)) = PCell::new(1u32);
        let tracked inv = LocalInvariant::<vstd::cell::CellId, PointsTo<u32>, Pred>::new(cell.id(), perm, 0int);
        Holder { cell, inv: Tracked(inv) }
    }
    pub fn zap(&self, d: &dyn Tr) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            d.clear();
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
}
pub fn go(h: &Holder) { h.zap(&Z); }
} // verus!
fn main() {}
"#,
                &[],
            ),
        ],
    );
    match result {
        Err(err) => assert_any_vir_error_msg(
            err,
            "or could not read all of it, so its vtables are not known",
        ),
        Ok(_) => panic!("expected an error"),
    }
}

#[test]
fn dyn_vtables_of_unread_constant_in_imported_crate_other_trait_is_rejected() {
    // the same constant holds a `dyn Tr2`, and the call here is of `Tr::clear`: a constant that is not read counts for every trait, whatever its type
    let result = verify_crates_with_options(
        "dyn_vtables_of_unread_constant_in_imported_crate_other_trait_is_rejected",
        vec![
            (
                "liba",
                None,
                r#"use vstd::prelude::*;
use std::marker::PhantomData;
verus! {
pub trait Tr { fn clear(&self) opens_invariants none no_unwind; }
pub trait Tr2 { fn clear2(&self) opens_invariants none no_unwind; }
pub struct Q<U>(pub PhantomData<U>);
impl<U> Tr for Q<U> { #[verifier::external_body] fn clear(&self) { } }
pub struct Q2<U>(pub PhantomData<U>);
impl<U> Tr2 for Q2<U> { #[verifier::external_body] fn clear2(&self) { } }
pub struct Z;
impl Tr for Z { #[verifier::external_body] fn clear(&self) { } }
impl Tr2 for Z { #[verifier::external_body] fn clear2(&self) { } }
#[verifier::external_body] pub fn mk<U: 'static>() -> &'static dyn Tr2 { Gd::<U>::C0 }
pub fn lib_go<U: 'static>() { let _d = mk::<U>(); }
} // verus!
pub struct Gd<U>(pub PhantomData<U>);
impl<U: 'static> Gd<U> {
    const C0: &'static dyn Tr2 = Self::C1;
    const C1: &'static dyn Tr2 = Self::C2;
    const C2: &'static dyn Tr2 = Self::C3;
    const C3: &'static dyn Tr2 = Self::C4;
    const C4: &'static dyn Tr2 = Self::C5;
    const C5: &'static dyn Tr2 = Self::C6;
    const C6: &'static dyn Tr2 = Self::C7;
    const C7: &'static dyn Tr2 = Self::C8;
    const C8: &'static dyn Tr2 = Self::C9;
    const C9: &'static dyn Tr2 = Self::C10;
    const C10: &'static dyn Tr2 = Self::C11;
    const C11: &'static dyn Tr2 = Self::C12;
    const C12: &'static dyn Tr2 = Self::C13;
    const C13: &'static dyn Tr2 = Self::C14;
    const C14: &'static dyn Tr2 = Self::C15;
    const C15: &'static dyn Tr2 = Self::C16;
    const C16: &'static dyn Tr2 = Self::C17;
    const C17: &'static dyn Tr2 = Self::C18;
    const C18: &'static dyn Tr2 = Self::C19;
    const C19: &'static dyn Tr2 = Self::C20;
    const C20: &'static dyn Tr2 = &Q2(PhantomData::<U>);
}
"#,
                &[],
            ),
            (
                "mainb",
                None,
                r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
use liba::*;
verus! {
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
impl Holder {
    #[verifier::type_invariant] spec fn wf(&self) -> bool { self.inv@.constant() == self.cell.id() }
    pub fn new() -> (h: Holder) {
        let (cell, Tracked(perm)) = PCell::new(1u32);
        let tracked inv = LocalInvariant::<vstd::cell::CellId, PointsTo<u32>, Pred>::new(cell.id(), perm, 0int);
        Holder { cell, inv: Tracked(inv) }
    }
    pub fn zap(&self, d: &dyn Tr) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            d.clear();
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
}
pub fn go(h: &Holder) { h.zap(&Z); }
} // verus!
fn main() {}
"#,
                &[],
            ),
        ],
    );
    match result {
        Err(err) => assert_any_vir_error_msg(
            err,
            "or could not read all of it, so its vtables are not known",
        ),
        Ok(_) => panic!("expected an error"),
    }
}
