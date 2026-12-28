// Programs for the drop check of `no_unwind` functions and invariant blocks. Each
// program that is rejected here verifies without the check and, compiled with a `main` that
// catches the panic of an unverified `Drop` impl, leaves a type invariant broken (the program
// then prints `get() = 0` against `ensures r > 0`). The programs that are accepted are their
// controls (the same shape with a type whose `Drop` impl does not panic where Verus relies on
// it, or with no reliance on no unwinding).

#![feature(rustc_private)]
#[macro_use]
mod common;
use common::*;

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] all_b01_chain r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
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
    pub fn h2<T>(&self, d: T) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(d);
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
    pub fn h1<P>(&self, d: P) { self.h2(d); }
    pub fn go(&self, d: PanickingDrop) { self.h1(d); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(PanickingDrop(1)); }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // control
    #[test] all_b01_chain_ok r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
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
    pub fn h2<T>(&self, d: T) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(d);
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
    pub fn h1<P>(&self, d: P) { self.h2(d); }
    pub fn go(&self, d: PanickingDrop) { self.h1(5u32); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(PanickingDrop(1)); }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] all_b02_recursion r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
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
    pub fn h<T>(&self, d: T, n: u32)
        decreases n,
    {
        proof { use_type_invariant(self); }
        if n == 0 {
            open_local_invariant!(self.inv.borrow() => g => {
                self.cell.write(Tracked(&mut g), 0u32);
                eat(d);
                self.cell.write(Tracked(&mut g), 1u32);
            });
        } else {
            self.h(d, n - 1);
        }
    }
    pub fn go(&self, d: PanickingDrop) { self.h(d, 2); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(PanickingDrop(1)); }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] all_b03_trait_method r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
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
    pub fn go(&self, d: PanickingDrop) { call(self, d); }
}
pub trait Run { fn run<T>(&self, d: T); }
impl Run for Holder {
    fn run<T>(&self, d: T) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(d);
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
}
pub fn call<R: Run, T>(r: &R, d: T) { r.run(d); }
impl Holder {
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(PanickingDrop(1)); }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] all_b04_closure r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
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
    pub fn mk<T>(&self, d: T) {
        proof { use_type_invariant(self); }
        let c = move || {
            open_local_invariant!(self.inv.borrow() => g => {
                self.cell.write(Tracked(&mut g), 0u32);
                eat(d);
                self.cell.write(Tracked(&mut g), 1u32);
            });
        };
        c();
    }
    pub fn go(&self, d: PanickingDrop) { self.mk(d); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(PanickingDrop(1)); }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] all_b05_drop_impl r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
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
    pub fn go(&self, d: PanickingDrop) {
        let w = W { t: Some(d) };
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(w);
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
}
pub struct W<T> { t: Option<T> }
impl<T> Drop for W<T> { fn drop(&mut self) opens_invariants none no_unwind { self.t = None; } }
impl Holder {
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(PanickingDrop(1)); }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // control
    #[test] all_b05_drop_impl_ok r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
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
    pub fn go(&self, d: PanickingDrop) {
        let w = W { t: Some(5u32) };
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(w);
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
}
pub struct W<T> { t: Option<T> }
impl<T> Drop for W<T> { fn drop(&mut self) opens_invariants none no_unwind { self.t = None; } }
impl Holder {
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(PanickingDrop(1)); }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] all_b06_nounwind_caller r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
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
    pub fn h<T>(&self, d: T) no_unwind {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(d);
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
    pub fn n<T>(&self, d: T) no_unwind { self.h(d); }
    pub fn go(&self, d: PanickingDrop) { self.n(d); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(PanickingDrop(1)); }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] all_b07_assoc r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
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
    pub fn h<S: Tr>(&self, d: S::A) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(d);
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
    pub fn go(&self, d: PanickingDrop) { self.h::<Q>(d); }
}
pub trait Tr { type A; }
pub struct Q;
impl Tr for Q { type A = PanickingDrop; }
impl Holder {
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(PanickingDrop(1)); }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // breaks the invariant without the check when it is a binary.
    // Here it is a library: the `dyn Tr` value is made only in `main`, which is unverified code
    // that nothing in the library runs; instances that unverified code makes are trusted (the
    // program, compiled as a binary with `main` as its entry point, is rejected)
    #[test] all_d01_dyn_generic_impl r#"use vstd::prelude::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct B { x: u32 }
impl B {
    #[verifier::type_invariant] spec fn inv(&self) -> bool { self.x > 0 }
    pub fn new() -> (b: B) { B { x: 1 } }
    pub fn get(&self) -> (r: u32) ensures r > 0, { proof { use_type_invariant(self); } self.x }
}
pub trait Tr { fn clear(&mut self) ensures no_unwind; }
pub struct W<T> { pub v: Option<T> }
// a generic impl: the drop of the old `Option<T>` is a drop of a type parameter's value
impl<T> Tr for W<T> { fn clear(&mut self) { self.v = None; } }
impl B { pub fn go(&mut self, d: &mut dyn Tr) { helper(&mut self.x, d) } }
fn helper(x: &mut u32, d: &mut dyn Tr) ensures *final(x) > 0, no_unwind { *x = 0; d.clear(); *x = 1; }
fn mk(p: PanickingDrop) -> W<PanickingDrop> { W { v: Some(p) } }
} // verus!
fn main() {
    let mut b = B::new();
    let mut w = mk(PanickingDrop(1));
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { b.go(&mut w); }));
    println!("caught panic: {} get() = {}", r.is_err(), b.get());
    std::mem::forget(w);
}
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // control
    #[test] all_d01c_control_u32 r#"use vstd::prelude::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct B { x: u32 }
impl B {
    #[verifier::type_invariant] spec fn inv(&self) -> bool { self.x > 0 }
    pub fn new() -> (b: B) { B { x: 1 } }
    pub fn get(&self) -> (r: u32) ensures r > 0, { proof { use_type_invariant(self); } self.x }
}
pub trait Tr { fn clear(&mut self) ensures no_unwind; }
pub struct W<T> { pub v: Option<T> }
// a generic impl: the drop of the old `Option<T>` is a drop of a type parameter's value
impl<T> Tr for W<T> { fn clear(&mut self) { self.v = None; } }
impl B { pub fn go(&mut self, d: &mut dyn Tr) { helper(&mut self.x, d) } }
fn helper(x: &mut u32, d: &mut dyn Tr) ensures *final(x) > 0, no_unwind { *x = 0; d.clear(); *x = 1; }
pub fn coerce(b: &mut B, w: &mut W<u32>) { b.go(w) }

} // verus!
fn main() {
    let mut b = B::new();
    let mut w = W { v: Some(1u32) };
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { coerce(&mut b, &mut w); }));
    println!("caught panic: {} get() = {}", r.is_err(), b.get());
    std::mem::forget(w);
}
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] all_d01v_coercion_in_verified_code r#"use vstd::prelude::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct B { x: u32 }
impl B {
    #[verifier::type_invariant] spec fn inv(&self) -> bool { self.x > 0 }
    pub fn new() -> (b: B) { B { x: 1 } }
    pub fn get(&self) -> (r: u32) ensures r > 0, { proof { use_type_invariant(self); } self.x }
}
pub trait Tr { fn clear(&mut self) ensures no_unwind; }
pub struct W<T> { pub v: Option<T> }
// a generic impl: the drop of the old `Option<T>` is a drop of a type parameter's value
impl<T> Tr for W<T> { fn clear(&mut self) { self.v = None; } }
impl B { pub fn go(&mut self, d: &mut dyn Tr) { helper(&mut self.x, d) } }
fn helper(x: &mut u32, d: &mut dyn Tr) ensures *final(x) > 0, no_unwind { *x = 0; d.clear(); *x = 1; }
pub fn coerce(b: &mut B, w: &mut W<PanickingDrop>) { b.go(w) }
fn mk(p: PanickingDrop) -> W<PanickingDrop> { W { v: Some(p) } }
} // verus!
fn main() {
    let mut b = B::new();
    let mut w = mk(PanickingDrop(1));
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { coerce(&mut b, &mut w); }));
    println!("caught panic: {} get() = {}", r.is_err(), b.get());
    std::mem::forget(w);
}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] all_d02_concrete_control r#"use vstd::prelude::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct B { x: u32 }
impl B {
    #[verifier::type_invariant] spec fn inv(&self) -> bool { self.x > 0 }
    pub fn new() -> (b: B) { B { x: 1 } }
    pub fn get(&self) -> (r: u32) ensures r > 0, { proof { use_type_invariant(self); } self.x }
}
pub trait Tr { fn clear(&mut self) ensures no_unwind; }
pub struct W<T> { pub v: Option<T> }
// a generic impl: the drop of the old `Option<T>` is a drop of a type parameter's value
impl<T> Tr for W<T> { fn clear(&mut self) { self.v = None; } }
impl B { pub fn go(&mut self, d: &mut W<PanickingDrop>) { helper(&mut self.x, d) } }
fn helper(x: &mut u32, d: &mut W<PanickingDrop>) ensures *final(x) > 0, no_unwind { *x = 0; d.clear(); *x = 1; }
fn mk(p: PanickingDrop) -> W<PanickingDrop> { W { v: Some(p) } }
} // verus!
fn main() {
    let mut b = B::new();
    let mut w = mk(PanickingDrop(1));
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { b.go(&mut w); }));
    println!("caught panic: {} get() = {}", r.is_err(), b.get());
    std::mem::forget(w);
}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] all_p10_box_slice_unsized r#"use vstd::prelude::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct B { x: u32 }
impl B {
    #[verifier::type_invariant] spec fn inv(&self) -> bool { self.x > 0 }
    pub fn new() -> (b: B) { B { x: 1 } }
    pub fn get(&self) -> (r: u32) ensures r > 0, { proof { use_type_invariant(self); } self.x }
}
impl B { pub fn go(&mut self, d: Box<[PanickingDrop]>) { helper(&mut self.x, d) } }
fn eat<T: ?Sized>(d: Box<T>) ensures no_unwind { }
fn helper(x: &mut u32, d: Box<[PanickingDrop]>) ensures *final(x) > 0, no_unwind { *x = 0; eat::<[PanickingDrop]>(d); *x = 1; }
} // verus!
fn main() { let mut b = B::new(); let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { let bx: Box<[PanickingDrop]> = vec![PanickingDrop(1)].into_boxed_slice(); b.go(bx); })); println!("caught panic: {} get() = {}", r.is_err(), b.get()); }
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] all_p12_box_dyn r#"use vstd::prelude::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct B { x: u32 }
impl B {
    #[verifier::type_invariant] spec fn inv(&self) -> bool { self.x > 0 }
    pub fn new() -> (b: B) { B { x: 1 } }
    pub fn get(&self) -> (r: u32) ensures r > 0, { proof { use_type_invariant(self); } self.x }
}
pub trait Tr { }
impl Tr for PanickingDrop { }
impl B { pub fn go(&mut self, d: Box<dyn Tr>) { helper(&mut self.x, d) } }
fn eat<T: ?Sized>(d: Box<T>) ensures no_unwind { }
fn helper(x: &mut u32, d: Box<dyn Tr>) ensures *final(x) > 0, no_unwind { *x = 0; eat::<dyn Tr>(d); *x = 1; }
} // verus!
fn main() { let mut b = B::new(); let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { b.go(Box::new(PanickingDrop(1))); })); println!("caught panic: {} get() = {}", r.is_err(), b.get()); }
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `dyn Tr` in a `no_unwind` function, whose drop glue is not known here")
}

test_verify_one_file! {
    // relies on a drop that may unwind, or on an atomic step
    #[test] all_p13_invblock_unsized r#"use vstd::prelude::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct B { x: u32 }
impl B {
    #[verifier::type_invariant] spec fn inv(&self) -> bool { self.x > 0 }
    pub fn new() -> (b: B) { B { x: 1 } }
    pub fn get(&self) -> (r: u32) ensures r > 0, { proof { use_type_invariant(self); } self.x }
}
struct Pred; impl vstd::invariant::InvariantPredicate<(), u8> for Pred { closed spec fn inv(k: (), v: u8) -> bool { true } }
fn eat<T: ?Sized>(d: Box<T>) opens_invariants none no_unwind { }
impl B { pub fn go(&mut self, d: Box<[PanickingDrop]>) {
  let tracked inv = vstd::invariant::LocalInvariant::<(), u8, Pred>::new((), 0u8, 0int);
  vstd::invariant::open_local_invariant!(&inv => g => { eat::<[PanickingDrop]>(d); });
  } }
} // verus!
fn main() { let mut b = B::new(); let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { let bx: Box<[PanickingDrop]> = vec![PanickingDrop(1)].into_boxed_slice(); b.go(bx); })); println!("caught panic: {} get() = {}", r.is_err(), b.get()); }
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // control
    #[test] all_p20_false_rejections r#"use vstd::prelude::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct B { x: u32 }
impl B {
    #[verifier::type_invariant] spec fn inv(&self) -> bool { self.x > 0 }
    pub fn new() -> (b: B) { B { x: 1 } }
    pub fn get(&self) -> (r: u32) ensures r > 0, { proof { use_type_invariant(self); } self.x }
}
impl B { pub fn go(&mut self, a: &mut Option<PanickingDrop>, c: &mut Option<PanickingDrop>, v: &mut Vec<PanickingDrop>) -> Option<PanickingDrop> { helper(&mut self.x, a, c, v) } }
fn helper(x: &mut u32, a: &mut Option<PanickingDrop>, c: &mut Option<PanickingDrop>, v: &mut Vec<PanickingDrop>) -> (r: Option<PanickingDrop>) ensures *final(x) > 0, no_unwind
{ *x = 0;
  std::mem::swap(a, c);
  let t = a.take();
  let _n = v.len();
  let _e = v.is_empty();
  let _s = v.as_mut_slice();
  let _p = a.is_some();
  *x = 1; t }
} // verus!
fn main() { let mut b = B::new(); let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { let mut a=None; let mut c=Some(PanickingDrop(0)); std::mem::forget(b.go(&mut a,&mut c, &mut vec![PanickingDrop(0), PanickingDrop(0)])); })); println!("caught panic: {} get() = {}", r.is_err(), b.get()); }
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // control
    #[test] all_p22_false_rejection_identity r#"use vstd::prelude::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct B { x: u32 }
impl B {
    #[verifier::type_invariant] spec fn inv(&self) -> bool { self.x > 0 }
    pub fn new() -> (b: B) { B { x: 1 } }
    pub fn get(&self) -> (r: u32) ensures r > 0, { proof { use_type_invariant(self); } self.x }
}
fn id<T>(x: T) -> (r: T) ensures r == x, no_unwind { x }
impl B { pub fn go(&mut self, d: PanickingDrop) -> PanickingDrop { helper(&mut self.x, d) } }
fn helper(x: &mut u32, d: PanickingDrop) -> (r: PanickingDrop) ensures *final(x) > 0, no_unwind { *x = 0; let r = id(d); *x = 1; r }
} // verus!
fn main() { let mut b = B::new(); let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { std::mem::forget(b.go(PanickingDrop(0))); })); println!("caught panic: {} get() = {}", r.is_err(), b.get()); }
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // relies on a drop that may unwind, or on an atomic step
    #[test] all_p24_generic_fn_invblock r#"use vstd::prelude::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct B { x: u32 }
impl B {
    #[verifier::type_invariant] spec fn inv(&self) -> bool { self.x > 0 }
    pub fn new() -> (b: B) { B { x: 1 } }
    pub fn get(&self) -> (r: u32) ensures r > 0, { proof { use_type_invariant(self); } self.x }
}
struct Pred; impl vstd::invariant::InvariantPredicate<(), u8> for Pred { closed spec fn inv(k: (), v: u8) -> bool { true } }
fn eat<T>(d: T) opens_invariants none no_unwind { }
fn h<T>(d: T) {
  let tracked inv = vstd::invariant::LocalInvariant::<(), u8, Pred>::new((), 0u8, 0int);
  vstd::invariant::open_local_invariant!(&inv => g => { eat(d); }); }
impl B { pub fn go(&mut self, d: PanickingDrop) { h(d); } }
} // verus!
fn main() { let mut b = B::new(); let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { b.go(PanickingDrop(1)); })); println!("caught panic: {} get() = {}", r.is_err(), b.get()); }
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] all_p30_exploit_invblock_generic r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
fn eat<T>(d: T) opens_invariants none no_unwind { }
impl Holder {
    #[verifier::type_invariant] spec fn wf(&self) -> bool { self.inv@.constant() == self.cell.id() }
    pub fn new() -> (h: Holder) {
        let (cell, Tracked(perm)) = PCell::new(1u32);
        let tracked inv = LocalInvariant::<vstd::cell::CellId, PointsTo<u32>, Pred>::new(cell.id(), perm, 0int);
        Holder { cell, inv: Tracked(inv) }
    }
    pub fn h<T>(&self, d: T) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(d);
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
    pub fn go(&self, d: PanickingDrop) { self.h(d); }
    pub fn get(&self) -> (r: u32) ensures r > 0 {
        proof { use_type_invariant(self); }
        let r;
        open_local_invariant!(self.inv.borrow() => g => { r = self.cell.read(Tracked(&g)); });
        r
    }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(PanickingDrop(1)); }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] all_p31_control_concrete r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
fn eat<T>(d: T) opens_invariants none no_unwind { }
impl Holder {
    #[verifier::type_invariant] spec fn wf(&self) -> bool { self.inv@.constant() == self.cell.id() }
    pub fn new() -> (h: Holder) {
        let (cell, Tracked(perm)) = PCell::new(1u32);
        let tracked inv = LocalInvariant::<vstd::cell::CellId, PointsTo<u32>, Pred>::new(cell.id(), perm, 0int);
        Holder { cell, inv: Tracked(inv) }
    }
    pub fn h(&self, d: PanickingDrop) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(d);
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
    pub fn go(&self, d: PanickingDrop) { self.h(d); }
    pub fn get(&self) -> (r: u32) ensures r > 0 {
        proof { use_type_invariant(self); }
        let r;
        open_local_invariant!(self.inv.borrow() => g => { r = self.cell.read(Tracked(&g)); });
        r
    }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(PanickingDrop(1)); }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] all_pa01_proj_trait_args r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub trait Tr2<X> { type A; }
pub struct Q; pub struct Q8;
impl Tr2<u8> for Q { type A = PanickingDrop; }
impl Tr2<u8> for Q8 { type A = u8; }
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
    pub fn h<S: Tr2<u8>>(&self, d: S::A) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(d);
            self.cell.write(Tracked(&mut g), 1u32);
        }); }
    pub fn go(&self, d: PanickingDrop) { self.h::<Q>(d); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(PanickingDrop(1)); }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // control
    #[test] all_pa01c_proj_trait_args_ctl r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub trait Tr2<X> { type A; }
pub struct Q; pub struct Q8;
impl Tr2<u8> for Q { type A = PanickingDrop; }
impl Tr2<u8> for Q8 { type A = u8; }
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
    pub fn h<S: Tr2<u8>>(&self, d: S::A) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(d);
            self.cell.write(Tracked(&mut g), 1u32);
        }); }
    pub fn go(&self, d: PanickingDrop) { self.h::<Q8>(5u8); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(PanickingDrop(1)); }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] all_pa02_proj_adt_arg r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub trait Tr3<X> { type A; }
pub struct Q; pub struct Q8;
impl Tr3<Vec<u8>> for Q { type A = PanickingDrop; }
impl Tr3<Vec<u8>> for Q8 { type A = u8; }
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
    pub fn h<X, S: Tr3<Vec<X>>>(&self, d: S::A) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(d);
            self.cell.write(Tracked(&mut g), 1u32);
        }); }
    pub fn go(&self, d: PanickingDrop) { self.h::<u8, Q>(d); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(PanickingDrop(1)); }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // control
    #[test] all_pa02c_proj_adt_arg_ctl r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub trait Tr3<X> { type A; }
pub struct Q; pub struct Q8;
impl Tr3<Vec<u8>> for Q { type A = PanickingDrop; }
impl Tr3<Vec<u8>> for Q8 { type A = u8; }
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
    pub fn h<X, S: Tr3<Vec<X>>>(&self, d: S::A) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(d);
            self.cell.write(Tracked(&mut g), 1u32);
        }); }
    pub fn go(&self, d: PanickingDrop) { self.h::<u8, Q8>(5u8); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(PanickingDrop(1)); }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] all_pa03_nested r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub trait Tr { type A: Tr0; }
pub trait Tr0 { type B; }
pub struct Q; pub struct Q8; pub struct M; pub struct M8;
impl Tr0 for M { type B = PanickingDrop; }
impl Tr0 for M8 { type B = u8; }
impl Tr for Q { type A = M; }
impl Tr for Q8 { type A = M8; }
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
    pub fn h<S: Tr>(&self, d: <S::A as Tr0>::B) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(d);
            self.cell.write(Tracked(&mut g), 1u32);
        }); }
    pub fn go(&self, d: PanickingDrop) { self.h::<Q>(d); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(PanickingDrop(1)); }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // control
    #[test] all_pa03c_nested_ctl r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub trait Tr { type A: Tr0; }
pub trait Tr0 { type B; }
pub struct Q; pub struct Q8; pub struct M; pub struct M8;
impl Tr0 for M { type B = PanickingDrop; }
impl Tr0 for M8 { type B = u8; }
impl Tr for Q { type A = M; }
impl Tr for Q8 { type A = M8; }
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
    pub fn h<S: Tr>(&self, d: <S::A as Tr0>::B) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(d);
            self.cell.write(Tracked(&mut g), 1u32);
        }); }
    pub fn go(&self, d: PanickingDrop) { self.h::<Q8>(5u8); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(PanickingDrop(1)); }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] all_pa04_proj_is_param r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub trait Tr { type A; }
pub struct Q; pub struct Q8;
impl Tr for Q { type A = PanickingDrop; }
impl Tr for Q8 { type A = u8; }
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
    pub fn h<S: Tr<A = U>, U>(&self, d: S::A) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(d);
            self.cell.write(Tracked(&mut g), 1u32);
        }); }
    pub fn go(&self, d: PanickingDrop) { self.h::<Q, PanickingDrop>(d); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(PanickingDrop(1)); }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // control
    #[test] all_pa04c_proj_is_param_ctl r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub trait Tr { type A; }
pub struct Q; pub struct Q8;
impl Tr for Q { type A = PanickingDrop; }
impl Tr for Q8 { type A = u8; }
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
    pub fn h<S: Tr<A = U>, U>(&self, d: S::A) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(d);
            self.cell.write(Tracked(&mut g), 1u32);
        }); }
    pub fn go(&self, d: PanickingDrop) { self.h::<Q8, u8>(5u8); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(PanickingDrop(1)); }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] all_pa05_proj_passed_on r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub trait Tr { type A; }
pub struct Q; pub struct Q8;
impl Tr for Q { type A = PanickingDrop; }
impl Tr for Q8 { type A = u8; }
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
    pub fn h<S: Tr>(&self, d: S::A) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(d);
            self.cell.write(Tracked(&mut g), 1u32);
        }); }
    pub fn k<R: Tr>(&self, d: R::A) { self.h::<R>(d); }
    pub fn go(&self, d: PanickingDrop) { self.k::<Q>(d); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(PanickingDrop(1)); }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // control
    #[test] all_pa05c_proj_passed_on_ctl r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub trait Tr { type A; }
pub struct Q; pub struct Q8;
impl Tr for Q { type A = PanickingDrop; }
impl Tr for Q8 { type A = u8; }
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
    pub fn h<S: Tr>(&self, d: S::A) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(d);
            self.cell.write(Tracked(&mut g), 1u32);
        }); }
    pub fn k<R: Tr>(&self, d: R::A) { self.h::<R>(d); }
    pub fn go(&self, d: PanickingDrop) { self.k::<Q8>(5u8); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(PanickingDrop(1)); }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // control
    #[test] all_pa06_proj_uninstantiated r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub trait Tr { type A; }
pub struct Q; pub struct Q8;
impl Tr for Q { type A = PanickingDrop; }
impl Tr for Q8 { type A = u8; }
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
    pub fn h<S: Tr>(&self, d: S::A) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(d);
            self.cell.write(Tracked(&mut g), 1u32);
        }); }
    pub fn go(&self, d: PanickingDrop) { self.h::<Q8>(5u8); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(PanickingDrop(1)); }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] all_pa07_self_is_proj r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub trait Tr { type A; }
pub struct Q; pub struct Q8;
pub trait Run { fn run<T>(&self, d: T); }
impl Tr for Q { type A = Holder; }
impl Run for Holder {
    fn run<T>(&self, d: T) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(d);
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
}
pub fn call<S: Tr, T>(r: &S::A, d: T) where S::A: Run { r.run(d); }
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
    pub fn go(&self, d: PanickingDrop) { call::<Q, PanickingDrop>(self, d); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(PanickingDrop(1)); }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // control
    #[test] all_pa07c_self_is_proj_ctl r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub trait Tr { type A; }
pub struct Q; pub struct Q8;
pub trait Run { fn run<T>(&self, d: T); }
impl Tr for Q { type A = Holder; }
impl Run for Holder {
    fn run<T>(&self, d: T) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(d);
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
}
pub fn call<S: Tr, T>(r: &S::A, d: T) where S::A: Run { r.run(d); }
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
    pub fn go(&self, d: PanickingDrop) { call::<Q, u8>(self, 5u8); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(PanickingDrop(1)); }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] all_q02_assoc_projection_extbody r#"use vstd::prelude::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct B { x: u32 }
impl B {
    #[verifier::type_invariant] spec fn inv(&self) -> bool { self.x > 0 }
    pub fn new() -> (b: B) { B { x: 1 } }
    pub fn get(&self) -> (r: u32) ensures r > 0, { proof { use_type_invariant(self); } self.x }
}
trait Tr { type A; }
struct Marker;
impl Tr for Marker { type A = PanickingDrop; }
#[verifier::external_body] fn eat<S: Tr>(d: S::A) ensures no_unwind { }
impl B { pub fn go(&mut self, d: PanickingDrop) { helper(&mut self.x, d) } }
fn helper(x: &mut u32, d: PanickingDrop) ensures *final(x) > 0, no_unwind { *x = 0; eat::<Marker>(d); *x = 1; }
} // verus!
fn main() { let mut b = B::new(); let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { b.go(PanickingDrop(1)); })); println!("caught panic: {} get() = {}", r.is_err(), b.get()); }
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this calls `eat`, which may drop a `PanickingDrop`, whose `Drop` impl is not verified (it may unwind or open invariants)")
}

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] all_q03_shared_cell_unsized r#"use vstd::prelude::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct B { x: u32 }
impl B {
    #[verifier::type_invariant] spec fn inv(&self) -> bool { self.x > 0 }
    pub fn new() -> (b: B) { B { x: 1 } }
    pub fn get(&self) -> (r: u32) ensures r > 0, { proof { use_type_invariant(self); } self.x }
}
use std::cell::Cell;
#[verifier::external_type_specification] #[verifier::external_body] #[verifier::reject_recursive_types(T)]
pub struct ExCell<T: ?Sized>(Cell<T>);
pub assume_specification<T>[ Cell::<T>::set ](c: &Cell<T>, v: T) ensures no_unwind;
fn clear<T: ?Sized>(c: &Cell<Option<Box<T>>>) ensures no_unwind { c.set(None); }
impl B { pub fn go(&mut self, c: &Cell<Option<Box<[PanickingDrop]>>>) { helper(&mut self.x, c) } }
fn helper(x: &mut u32, c: &Cell<Option<Box<[PanickingDrop]>>>) ensures *final(x) > 0, no_unwind { *x = 0; clear::<[PanickingDrop]>(c); *x = 1; }
} // verus!
fn main() { let mut b = B::new(); let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { let c = std::cell::Cell::new(Some(vec![PanickingDrop(1)].into_boxed_slice())); b.go(&c); })); println!("caught panic: {} get() = {}", r.is_err(), b.get()); }
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this calls `std::cell::Cell::<T>::set`, which may drop a `PanickingDrop`, whose `Drop` impl is not verified (it may unwi")
}

test_verify_one_file! {
    // control
    #[test] all_q10_false_rej_ref_generic r#"use vstd::prelude::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct B { x: u32 }
impl B {
    #[verifier::type_invariant] spec fn inv(&self) -> bool { self.x > 0 }
    pub fn new() -> (b: B) { B { x: 1 } }
    pub fn get(&self) -> (r: u32) ensures r > 0, { proof { use_type_invariant(self); } self.x }
}
fn count<T>(v: &Vec<T>) -> (n: usize) ensures n == v.len(), no_unwind { v.len() }
impl B { pub fn go(&mut self, v: &Vec<PanickingDrop>) { helper(&mut self.x, v) } }
fn helper(x: &mut u32, v: &Vec<PanickingDrop>) ensures *final(x) > 0, no_unwind { *x = 0; let _n = count(v); *x = 1; }
} // verus!
fn main() { let mut b = B::new(); let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { let v = vec![PanickingDrop(0)]; b.go(&v); })); println!("caught panic: {} get() = {}", r.is_err(), b.get()); }
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // control
    #[test] all_q11_false_rej_impl_generic r#"use vstd::prelude::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct B { x: u32 }
impl B {
    #[verifier::type_invariant] spec fn inv(&self) -> bool { self.x > 0 }
    pub fn new() -> (b: B) { B { x: 1 } }
    pub fn get(&self) -> (r: u32) ensures r > 0, { proof { use_type_invariant(self); } self.x }
}
pub struct W<T>(T);
impl<T> W<T> { fn n(&self) -> (r: u8) ensures no_unwind { 1 } }
impl B { pub fn go(&mut self, v: &W<PanickingDrop>) { helper(&mut self.x, v) } }
fn helper(x: &mut u32, v: &W<PanickingDrop>) ensures *final(x) > 0, no_unwind { *x = 0; let _n = v.n(); *x = 1; }
} // verus!
fn main() { let mut b = B::new(); let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { let v = W(PanickingDrop(0)); b.go(&v); })); println!("caught panic: {} get() = {}", r.is_err(), b.get()); }
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] all_r01_raw_pointer_drop_in_place r#"use vstd::prelude::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct B { x: u32 }
impl B {
    #[verifier::type_invariant] spec fn inv(&self) -> bool { self.x > 0 }
    pub fn new() -> (b: B) { B { x: 1 } }
    pub fn get(&self) -> (r: u32) ensures r > 0, { proof { use_type_invariant(self); } self.x }
    pub fn go(&mut self, d: *mut [PanickingDrop]) { helper(&mut self.x, d) }
}
#[verifier::external_body]
fn clear<T: ?Sized>(p: *mut T) ensures no_unwind { unsafe { core::ptr::drop_in_place(p); } }
fn helper(x: &mut u32, d: *mut [PanickingDrop]) ensures *final(x) > 0, no_unwind { *x = 0; clear::<[PanickingDrop]>(d); *x = 1; }
} // verus!
fn main() { let mut b = B::new(); let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { let bx = Box::new([PanickingDrop(1)]); let p: *mut [PanickingDrop] = Box::into_raw(bx as Box<[PanickingDrop]>); b.go(p); })); println!("caught panic: {} get() = {}", r.is_err(), b.get()); }
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this calls `clear`, which may drop a `PanickingDrop`, whose `Drop` impl is not verified (it may unwind or open invariant")
}

test_verify_one_file! {
    // control
    #[test] all_r02_atomic_invariant_generic r#"use vstd::prelude::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct P;
impl InvariantPredicate<int, u8> for P { open spec fn inv(k: int, v: u8) -> bool { true } }
fn eat<T>(d: T) opens_invariants none no_unwind { }
pub fn h2<T>(Tracked(i): Tracked<&AtomicInvariant<int, u8, P>>, d: T) {
    open_atomic_invariant!(i => inner => { let x = d; });
}
} // verus!
fn main() {}
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // relies on a drop that may unwind, or on an atomic step
    #[test] all_r02b_atomic_instantiated r#"use vstd::prelude::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct P;
impl InvariantPredicate<int, u8> for P { open spec fn inv(k: int, v: u8) -> bool { true } }
fn eat<T>(d: T) opens_invariants none no_unwind { }
pub fn h2<T>(Tracked(i): Tracked<&AtomicInvariant<int, u8, P>>, d: T) {
    open_atomic_invariant!(i => inner => { let x = d; });
}
#[verifier::external_body] pub fn mkp() -> PanickingDrop { PanickingDrop(1) }
pub fn go(Tracked(i): Tracked<&AtomicInvariant<int, u8, P>>) { h2(Tracked(i), mkp()); }
} // verus!
fn main() {}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop` in an atomic invariant block, but running its `Drop` impl is not one atomic step (move t")
}

test_verify_one_file! {
    // control
    #[test] all_r02c_atomic_u32_control r#"use vstd::prelude::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct P;
impl InvariantPredicate<int, u8> for P { open spec fn inv(k: int, v: u8) -> bool { true } }
fn eat<T>(d: T) opens_invariants none no_unwind { }
pub fn h2<T>(Tracked(i): Tracked<&AtomicInvariant<int, u8, P>>, d: T) {
    open_atomic_invariant!(i => inner => { let x = d; });
}
pub fn go(Tracked(i): Tracked<&AtomicInvariant<int, u8, P>>) { h2(Tracked(i), 5u32); }
} // verus!
fn main() {}
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] all_u01_nuw_concrete r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind when true { }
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
    pub fn go(&self, d: PanickingDrop) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(d);
            self.cell.write(Tracked(&mut g), 1u32);
        }); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(PanickingDrop(1)); }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] all_u02_nuw_generic r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind when true { }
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
    pub fn h<T>(&self, d: T) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(d);
            self.cell.write(Tracked(&mut g), 1u32);
        }); }
    pub fn go(&self, d: PanickingDrop) { self.h(d); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(PanickingDrop(1)); }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] all_u03_nuw_body r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind when true { let _x = d; }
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
    pub fn go(&self, d: PanickingDrop) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(d);
            self.cell.write(Tracked(&mut g), 1u32);
        }); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(PanickingDrop(1)); }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] all_v01_nounwind_generic_in_block r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub fn nu<T>(d: T) opens_invariants none no_unwind { let _x = d; }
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
    pub fn h<T>(&self, d: T) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            nu(d);
            self.cell.write(Tracked(&mut g), 1u32);
        }); }
    pub fn go(&self, d: PanickingDrop) { self.h(d); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(PanickingDrop(1)); }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] all_v02_nounwind_generic_caller r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub fn nu<T>(d: T) opens_invariants none no_unwind { let _x = d; }
pub fn nu2<T>(d: T) opens_invariants none no_unwind { nu(d); }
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
    pub fn h<T>(&self, d: T) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => { self.cell.write(Tracked(&mut g), 0u32); nu2(d); self.cell.write(Tracked(&mut g), 1u32); }); }
    pub fn go(&self, d: PanickingDrop) { self.h(d); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(PanickingDrop(1)); }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // control
    #[test] all_v03_nounwind_generic_in_mayunwind r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub fn nu<T>(d: T) opens_invariants none no_unwind { let _x = d; }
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
    pub fn h<T>(&self, d: T) { nu(d); }
    pub fn go(&self, d: PanickingDrop) { self.h(d); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(PanickingDrop(1)); }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // relies on a drop that may unwind, or on an atomic step
    #[test] all_v04_atomic_callee_verified_drop r#"use vstd::prelude::*;
use vstd::invariant::*;
verus! {
pub struct W;
impl Drop for W { fn drop(&mut self) opens_invariants none no_unwind { } }
pub struct P;
impl InvariantPredicate<int, u8> for P { open spec fn inv(k: int, v: u8) -> bool { true } }
#[verifier::atomic] #[verifier::external_body]
pub fn at<T>(d: T) opens_invariants none no_unwind { }
pub fn go(Tracked(i): Tracked<&AtomicInvariant<int, u8, P>>) {
    open_atomic_invariant!(i => inner => { at(W); });
}
} // verus!
fn main() {}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this calls `at`, which may drop a `W`, but running its `Drop` impl is not one atomic step, in an atomic invariant block")
}

test_verify_one_file! {
    // a verified impl method that a `dyn` call in an atomic function reaches is not atomic
    // (no trait method can be): the same program in two crates is in no_unwind_drops_crates.rs
    #[test] atomic_dyn_call_reaches_verified_impl_method r#"use vstd::prelude::*;
use vstd::invariant::*;
verus! {
pub trait Tr { fn m(&self) opens_invariants none no_unwind; }
pub struct W;
impl Tr for W { fn m(&self) { } }
pub struct P;
impl InvariantPredicate<int, u8> for P { open spec fn inv(k: int, v: u8) -> bool { true } }
#[verifier::atomic] #[verifier::external_body]
pub fn at(d: &dyn Tr) opens_invariants none no_unwind { d.m(); }
pub fn go(Tracked(i): Tracked<&AtomicInvariant<int, u8, P>>, d: &dyn Tr) {
    open_atomic_invariant!(i => inner => { at(d); });
}
pub fn mk() -> (r: Box<dyn Tr>) { Box::new(W) }
} // verus!
fn main() {}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "calls a verified function that is not atomic")
}

test_verify_one_file! {
    // control: the impl method is `external_body`
    #[test] atomic_dyn_call_reaches_external_impl_method r#"use vstd::prelude::*;
use vstd::invariant::*;
verus! {
pub trait Tr { fn m(&self) opens_invariants none no_unwind; }
pub struct W;
impl Tr for W { #[verifier::external_body] fn m(&self) { } }
pub struct P;
impl InvariantPredicate<int, u8> for P { open spec fn inv(k: int, v: u8) -> bool { true } }
#[verifier::atomic] #[verifier::external_body]
pub fn at(d: &dyn Tr) opens_invariants none no_unwind { d.m(); }
pub fn go(Tracked(i): Tracked<&AtomicInvariant<int, u8, P>>, d: &dyn Tr) {
    open_atomic_invariant!(i => inner => { at(d); });
}
pub fn mk() -> (r: Box<dyn Tr>) { Box::new(W) }
} // verus!
fn main() {}
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // relies on a drop that may unwind, or on an atomic step
    #[test] all_v05_atomic_callee_generic r#"use vstd::prelude::*;
use vstd::invariant::*;
verus! {
pub struct W;
impl Drop for W { fn drop(&mut self) opens_invariants none no_unwind { } }
pub struct P;
impl InvariantPredicate<int, u8> for P { open spec fn inv(k: int, v: u8) -> bool { true } }
#[verifier::atomic] #[verifier::external_body]
pub fn at<T>(d: T) opens_invariants none no_unwind { }
pub fn h<T>(Tracked(i): Tracked<&AtomicInvariant<int, u8, P>>, d: T) {
    open_atomic_invariant!(i => inner => { at(d); });
}
pub fn go(Tracked(i): Tracked<&AtomicInvariant<int, u8, P>>) { h(Tracked(i), W); }
} // verus!
fn main() {}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this calls `at`, which may drop a `W`, but running its `Drop` impl is not one atomic step, in an atomic invariant block")
}

test_verify_one_file! {
    // control
    #[test] all_v05c_atomic_callee_generic_ctl r#"use vstd::prelude::*;
use vstd::invariant::*;
verus! {
pub struct P;
impl InvariantPredicate<int, u8> for P { open spec fn inv(k: int, v: u8) -> bool { true } }
#[verifier::atomic] #[verifier::external_body]
pub fn at<T>(d: T) opens_invariants none no_unwind { }
pub fn h<T>(Tracked(i): Tracked<&AtomicInvariant<int, u8, P>>, d: T) {
    open_atomic_invariant!(i => inner => { at(d); });
}
pub fn go(Tracked(i): Tracked<&AtomicInvariant<int, u8, P>>) { h(Tracked(i), 5u8); }
} // verus!
fn main() {}
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] new_w01_array_trait_arg r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }

pub trait Tr2<X> { type A; }
pub struct Q; pub struct Q8;
impl Tr2<[u8;2]> for Q { type A = PanickingDrop; }
impl Tr2<[u8;2]> for Q8 { type A = u8; }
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

    pub fn h<S: Tr2<[u8;2]>>(&self, d: S::A) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(d);
            self.cell.write(Tracked(&mut g), 1u32);
        }); }
    pub fn go(&self, d: PanickingDrop) { self.h::<Q>(d); }
    pub fn gc(&self, d: u8) { self.h::<Q8>(d); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { if 1 == 1 { h.go(PanickingDrop(1)) } else { h.gc(1) } }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}

"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // relies on a drop that may unwind, or on an atomic step
    #[test] new_w01c_array_trait_arg r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }

pub trait Tr2<X> { type A; }
pub struct Q; pub struct Q8;
impl Tr2<[u8;2]> for Q { type A = PanickingDrop; }
impl Tr2<[u8;2]> for Q8 { type A = u8; }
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

    pub fn h<S: Tr2<[u8;2]>>(&self, d: S::A) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(d);
            self.cell.write(Tracked(&mut g), 1u32);
        }); }
    pub fn go(&self, d: PanickingDrop) { self.h::<Q>(d); }
    pub fn gc(&self, d: u8) { self.h::<Q8>(d); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { if 0 == 1 { h.go(PanickingDrop(1)) } else { h.gc(1) } }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}

"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] new_w02_const_trait_arg r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }

pub trait Tr4<const N: usize> { type A; }
pub struct Q;
impl Tr4<3> for Q { type A = PanickingDrop; }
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

    pub fn h<S: Tr4<3>>(&self, d: S::A) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(d);
            self.cell.write(Tracked(&mut g), 1u32);
        }); }
    pub fn go(&self, d: PanickingDrop) { self.h::<Q>(d); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(PanickingDrop(1)) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}

"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] new_w03_dyn_trait_arg r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }

pub trait Tr2<X> { type A; }
pub trait Z {}
pub struct Q;
impl Tr2<Box<dyn Z>> for Q { type A = PanickingDrop; }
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

    pub fn h<S: Tr2<Box<dyn Z>>>(&self, d: S::A) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(d);
            self.cell.write(Tracked(&mut g), 1u32);
        }); }
    pub fn go(&self, d: PanickingDrop) { self.h::<Q>(d); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(PanickingDrop(1)) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}

"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] new_w08_wrapper r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }

pub struct W<T>(pub T);
pub fn eatw<T>(w: W<T>) opens_invariants none no_unwind { }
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

    pub fn h<T>(&self, d: T) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eatw(W(d));
            self.cell.write(Tracked(&mut g), 1u32);
        }); }
    pub fn go(&self, d: PanickingDrop) { self.h(d); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(PanickingDrop(1)) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}

"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] new_w09_trait_default r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }

pub trait Dsp { fn dsp(self) where Self: Sized opens_invariants none no_unwind { eat(self) } }
impl Dsp for PanickingDrop {}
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

    pub fn h<T: Dsp>(&self, d: T) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            d.dsp();
            self.cell.write(Tracked(&mut g), 1u32);
        }); }
    pub fn go(&self, d: PanickingDrop) { self.h(d); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(PanickingDrop(1)) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}

"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // relies on a drop that may unwind, or on an atomic step
    #[test] new_w10_wrapper_field r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }

pub struct W<T>(pub T);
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

    pub fn h<T>(&self, d: T) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            let w = W(d);
            self.cell.write(Tracked(&mut g), 1u32);
        }); }
    pub fn go(&self, d: PanickingDrop) { self.h(d); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(PanickingDrop(1)) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}

"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in an invariant block")
}

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] new_w12_impl_generic r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }

pub trait Tr { type A; }
pub struct Q;
impl Tr for Q { type A = PanickingDrop; }
pub struct Hh<S: Tr>(pub S);
impl<S: Tr> Hh<S> { pub fn inner(&self, hold: &Holder, d: S::A) { hold.hh::<S>(d); } }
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

    pub fn hh<S: Tr>(&self, d: S::A) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(d);
            self.cell.write(Tracked(&mut g), 1u32);
        }); }
    pub fn go(&self, d: PanickingDrop) { Hh(Q).inner(self, d); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(PanickingDrop(1)) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}

"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] new_w15_trait_method_array_arg r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }

pub trait Run<X> { fn run<T>(&self, d: T); }
impl Run<[u8;2]> for Holder { fn run<T>(&self, d: T) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(d);
            self.cell.write(Tracked(&mut g), 1u32);
        }); } }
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

    pub fn w<R: Run<[u8;2]>, T>(r: &R, d: T) { r.run(d); }
    pub fn go(&self, d: PanickingDrop) { Holder::w(self, d); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(PanickingDrop(1)) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}

"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // control
    #[test] new_w15c_trait_method_array_arg r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }

pub trait Run<X> { fn run<T>(&self, d: T); }
impl Run<[u8;2]> for Holder { fn run<T>(&self, d: T) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(d);
            self.cell.write(Tracked(&mut g), 1u32);
        }); } }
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

    pub fn w<R: Run<[u8;2]>, T>(r: &R, d: T) { r.run(d); }
    pub fn go(&self, d: u8) { Holder::w(self, d); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(1) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}

"#.to_string() => Ok(())
}

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] new_w18_private_adt_arg r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }

mod m { pub struct Priv; }
pub trait Tr2<X> { type A; }
pub struct Q;
impl Tr2<m::Priv> for Q { type A = PanickingDrop; }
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

    pub fn h<S: Tr2<m::Priv>>(&self, d: S::A) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(d);
            self.cell.write(Tracked(&mut g), 1u32);
        }); }
    pub fn go(&self, d: PanickingDrop) { self.h::<Q>(d); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(PanickingDrop(1)) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}

"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // control
    #[test] new_w18c_private_adt_arg r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }

mod m { pub struct Priv; }
pub trait Tr2<X> { type A; }
pub struct Q8;
impl Tr2<m::Priv> for Q8 { type A = u8; }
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

    pub fn h<S: Tr2<m::Priv>>(&self, d: S::A) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(d);
            self.cell.write(Tracked(&mut g), 1u32);
        }); }
    pub fn go(&self, d: u8) { self.h::<Q8>(d); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(1) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}

"#.to_string() => Ok(())
}

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] new_w19_constparam r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }

pub trait Tr4<const N: usize> { type A; }
pub struct Q;
impl Tr4<3> for Q { type A = PanickingDrop; }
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

    pub fn h<const N: usize, S: Tr4<N>>(&self, d: S::A) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(d);
            self.cell.write(Tracked(&mut g), 1u32);
        }); }
    pub fn go(&self, d: PanickingDrop) { self.h::<3, Q>(d); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(PanickingDrop(1)) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}

"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] new_w27_impl_trait_params r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }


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

    pub fn h(&self, a: impl Sized, b: impl Sized) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(b);
            self.cell.write(Tracked(&mut g), 1u32);
        }); }
    pub fn go(&self, d: PanickingDrop) { self.h(1u8, d); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(PanickingDrop(1)) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}

"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] new2_w07_replace r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }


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

    pub fn h<T>(&self, slot: &mut Option<T>) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            *slot = None;
            self.cell.write(Tracked(&mut g), 1u32);
        }); }
    pub fn go(&self, s: &mut Option<PanickingDrop>) { self.h(s); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { { let mut s = Some(PanickingDrop(1)); h.go(&mut s) } }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}

"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in an invariant block")
}

test_verify_one_file! {
    // control
    #[test] new2_w27c_impl_trait_params r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }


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

    pub fn h(&self, a: impl Sized, b: impl Sized) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(b);
            self.cell.write(Tracked(&mut g), 1u32);
        }); }
    pub fn go(&self, a: PanickingDrop, d: u8) { self.h(a, d); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(PanickingDrop(1), 1) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}

"#.to_string() => Ok(())
}

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] new3_e01_supertrait_generic_args r#"use vstd::prelude::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct B { x: u32 }
impl B {
    #[verifier::type_invariant] spec fn inv(&self) -> bool { self.x > 0 }
    pub fn new() -> (b: B) { B { x: 1 } }
    pub fn get(&self) -> (r: u32) ensures r > 0, { proof { use_type_invariant(self); } self.x }
}
pub trait Sup<X> { fn clear(&mut self) ensures no_unwind; }
pub trait Tr: Sup<u8> { }
pub struct W<T> { pub v: Option<T> }
impl<T> Sup<u8> for W<T> { fn clear(&mut self) { self.v = None; } }
impl<T> Tr for W<T> { }
impl B { pub fn go(&mut self, d: &mut dyn Tr) { helper(&mut self.x, d) } }
fn helper(x: &mut u32, d: &mut dyn Tr) ensures *final(x) > 0, no_unwind { *x = 0; d.clear(); *x = 1; }
pub fn coerce(b: &mut B, w: &mut W<PanickingDrop>) { b.go(w) }
fn mk(p: PanickingDrop) -> W<PanickingDrop> { W { v: Some(p) } }
} // verus!
fn main() {
    let mut b = B::new();
    let mut w = mk(PanickingDrop(1));
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { coerce(&mut b, &mut w); }));
    println!("caught panic: {} get() = {}", r.is_err(), b.get());
    std::mem::forget(w);
}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] new3_e02_supertrait_plain r#"use vstd::prelude::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct B { x: u32 }
impl B {
    #[verifier::type_invariant] spec fn inv(&self) -> bool { self.x > 0 }
    pub fn new() -> (b: B) { B { x: 1 } }
    pub fn get(&self) -> (r: u32) ensures r > 0, { proof { use_type_invariant(self); } self.x }
}
pub trait Sup { fn clear(&mut self) ensures no_unwind; }
pub trait Tr: Sup { }
pub struct W<T> { pub v: Option<T> }
impl<T> Sup for W<T> { fn clear(&mut self) { self.v = None; } }
impl<T> Tr for W<T> { }
impl B { pub fn go(&mut self, d: &mut dyn Tr) { helper(&mut self.x, d) } }
fn helper(x: &mut u32, d: &mut dyn Tr) ensures *final(x) > 0, no_unwind { *x = 0; d.clear(); *x = 1; }
pub fn coerce(b: &mut B, w: &mut W<PanickingDrop>) { b.go(w) }
fn mk(p: PanickingDrop) -> W<PanickingDrop> { W { v: Some(p) } }
} // verus!
fn main() {
    let mut b = B::new();
    let mut w = mk(PanickingDrop(1));
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { coerce(&mut b, &mut w); }));
    println!("caught panic: {} get() = {}", r.is_err(), b.get());
    std::mem::forget(w);
}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] new3_e03_generic_coercion r#"use vstd::prelude::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct B { x: u32 }
impl B {
    #[verifier::type_invariant] spec fn inv(&self) -> bool { self.x > 0 }
    pub fn new() -> (b: B) { B { x: 1 } }
    pub fn get(&self) -> (r: u32) ensures r > 0, { proof { use_type_invariant(self); } self.x }
}
pub trait Tr { fn clear(&mut self) ensures no_unwind; }
pub struct W<T> { pub v: Option<T> }
impl<T> Tr for W<T> { fn clear(&mut self) { self.v = None; } }
impl B { pub fn go(&mut self, d: &mut dyn Tr) { helper(&mut self.x, d) } }
fn helper(x: &mut u32, d: &mut dyn Tr) ensures *final(x) > 0, no_unwind { *x = 0; d.clear(); *x = 1; }
fn conv<T>(w: &mut W<T>) -> &mut dyn Tr where T: 'static { w }
pub fn coerce(b: &mut B, w: &mut W<PanickingDrop>) { let d = conv(w); b.go(d) }
fn mk(p: PanickingDrop) -> W<PanickingDrop> { W { v: Some(p) } }
} // verus!
fn main() {
    let mut b = B::new();
    let mut w = mk(PanickingDrop(1));
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { coerce(&mut b, &mut w); }));
    println!("caught panic: {} get() = {}", r.is_err(), b.get());
    std::mem::forget(w);
}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] new3_e05_dyn_generic_trait r#"use vstd::prelude::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct B { x: u32 }
impl B {
    #[verifier::type_invariant] spec fn inv(&self) -> bool { self.x > 0 }
    pub fn new() -> (b: B) { B { x: 1 } }
    pub fn get(&self) -> (r: u32) ensures r > 0, { proof { use_type_invariant(self); } self.x }
}
pub trait Tr<X> { fn clear(&mut self) ensures no_unwind; }
pub struct W<T> { pub v: Option<T> }
impl<T> Tr<u8> for W<T> { fn clear(&mut self) { self.v = None; } }
impl B { pub fn go(&mut self, d: &mut dyn Tr<u8>) { helper(&mut self.x, d) } }
fn helper(x: &mut u32, d: &mut dyn Tr<u8>) ensures *final(x) > 0, no_unwind { *x = 0; d.clear(); *x = 1; }
pub fn coerce(b: &mut B, w: &mut W<PanickingDrop>) { b.go(w) }
fn mk(p: PanickingDrop) -> W<PanickingDrop> { W { v: Some(p) } }
} // verus!
fn main() {
    let mut b = B::new();
    let mut w = mk(PanickingDrop(1));
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { coerce(&mut b, &mut w); }));
    println!("caught panic: {} get() = {}", r.is_err(), b.get());
    std::mem::forget(w);
}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] new3_e06_box_dyn r#"use vstd::prelude::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct B { x: u32 }
impl B {
    #[verifier::type_invariant] spec fn inv(&self) -> bool { self.x > 0 }
    pub fn new() -> (b: B) { B { x: 1 } }
    pub fn get(&self) -> (r: u32) ensures r > 0, { proof { use_type_invariant(self); } self.x }
}
pub trait Tr { fn clear(&mut self) ensures no_unwind; }
pub struct W<T> { pub v: Option<T> }
impl<T> Tr for W<T> { fn clear(&mut self) { self.v = None; } }
impl B { pub fn go(&mut self, d: &mut Box<dyn Tr>) { helper(&mut self.x, d) } }
fn helper(x: &mut u32, d: &mut Box<dyn Tr>) ensures *final(x) > 0, no_unwind { *x = 0; (**d).clear(); *x = 1; }
pub fn coerce(b: &mut B, w: W<PanickingDrop>) { let mut bx: Box<dyn Tr> = Box::new(w); b.go(&mut bx) }
fn mk(p: PanickingDrop) -> W<PanickingDrop> { W { v: Some(p) } }
} // verus!
fn main() {
    let mut b = B::new();
    
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { coerce(&mut b, mk(PanickingDrop(1))); }));
    println!("caught panic: {} get() = {}", r.is_err(), b.get());
    
}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // control
    #[test] p_a01c_array_param_ctl r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub fn eat_u8(d: u8) opens_invariants none no_unwind { }
pub trait Z {}
impl Z for u8 {}
pub trait Zg<A> {}
impl<A> Zg<A> for u8 {}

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
    pub fn h<T>(&self, x: [T; 2]) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(x);
            self.cell.write(Tracked(&mut g), 1u32);
        }); }
    pub fn go(&self, d: u8) { self.h([d, 0u8]); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(7u8) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] p_a02_array_nested r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub fn eat_u8(d: u8) opens_invariants none no_unwind { }
pub trait Z {}
impl Z for u8 {}
pub trait Zg<A> {}
impl<A> Zg<A> for u8 {}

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
    pub fn h<T>(&self, x: [[T; 1]; 1]) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(x);
            self.cell.write(Tracked(&mut g), 1u32);
        }); }
    pub fn go(&self, d: PanickingDrop) { self.h([[d]]); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(PanickingDrop(1)) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // control
    #[test] p_a03_array_zero r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub fn eat_u8(d: u8) opens_invariants none no_unwind { }
pub trait Z {}
impl Z for u8 {}
pub trait Zg<A> {}
impl<A> Zg<A> for u8 {}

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
    pub fn h<T>(&self, x: [T; 0]) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(x);
            self.cell.write(Tracked(&mut g), 1u32);
        }); }
    pub fn go(&self, d: u8) { self.h::<PanickingDrop>([]); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(7u8) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] p_a04_array_const_len r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub fn eat_u8(d: u8) opens_invariants none no_unwind { }
pub trait Z {}
impl Z for u8 {}
pub trait Zg<A> {}
impl<A> Zg<A> for u8 {}
pub const L: usize = 1;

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
    pub fn h<T>(&self, x: [T; L]) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(x);
            self.cell.write(Tracked(&mut g), 1u32);
        }); }
    pub fn go(&self, d: PanickingDrop) { self.h([d]); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(PanickingDrop(1)) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] p_a05_array_proj_arg r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub fn eat_u8(d: u8) opens_invariants none no_unwind { }
pub trait Z {}
impl Z for u8 {}
pub trait Zg<A> {}
impl<A> Zg<A> for u8 {}
pub trait Tr2<X> { type A; }
pub struct Q;
impl<T> Tr2<[T; 1]> for Q { type A = T; }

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
    pub fn h<T, S: Tr2<[T; 1]>>(&self, a: S::A) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(a);
            self.cell.write(Tracked(&mut g), 1u32);
        }); }
    pub fn go(&self, d: PanickingDrop) { self.h::<PanickingDrop, Q>(d); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(PanickingDrop(1)) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // control
    #[test] p_a05c_array_proj_arg_ctl r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub fn eat_u8(d: u8) opens_invariants none no_unwind { }
pub trait Z {}
impl Z for u8 {}
pub trait Zg<A> {}
impl<A> Zg<A> for u8 {}
pub trait Tr2<X> { type A; }
pub struct Q;
impl<T> Tr2<[T; 1]> for Q { type A = T; }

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
    pub fn h<T, S: Tr2<[T; 1]>>(&self, a: S::A) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(a);
            self.cell.write(Tracked(&mut g), 1u32);
        }); }
    pub fn go(&self, d: u8) { self.h::<u8, Q>(d); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(7u8) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] p_a06_array_assoc_const_len r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub fn eat_u8(d: u8) opens_invariants none no_unwind { }
pub trait Z {}
impl Z for u8 {}
pub trait Zg<A> {}
impl<A> Zg<A> for u8 {}
pub trait Ln { const N: usize; }
impl Ln for Holder { const N: usize = 1; }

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
    pub fn h<T>(&self, x: [T; <Holder as Ln>::N]) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(x);
            self.cell.write(Tracked(&mut g), 1u32);
        }); }
    pub fn go(&self, d: PanickingDrop) { self.h([d]); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(PanickingDrop(1)) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] p_a07_array_param_in_adt_trait_arg r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub fn eat_u8(d: u8) opens_invariants none no_unwind { }
pub trait Z {}
impl Z for u8 {}
pub trait Zg<A> {}
impl<A> Zg<A> for u8 {}
pub trait Tr2<X> { type A; }
pub struct Q;
pub struct Wr<T>(pub T);
impl<T> Tr2<Wr<[T; 2]>> for Q { type A = T; }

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
    pub fn h<T, S: Tr2<Wr<[T; 2]>>>(&self, a: S::A) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(a);
            self.cell.write(Tracked(&mut g), 1u32);
        }); }
    pub fn go(&self, d: PanickingDrop) { self.h::<PanickingDrop, Q>(d); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(PanickingDrop(1)) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] p_c01_const_bool r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub fn eat_u8(d: u8) opens_invariants none no_unwind { }
pub trait Z {}
impl Z for u8 {}
pub trait Zg<A> {}
impl<A> Zg<A> for u8 {}
pub trait TrI8<const C: i8> { type A; }
pub trait TrU<const C: u128> { type A; }
pub trait TrB<const C: bool> { type A; }
pub struct Q;
impl TrI8<{-1}> for Q { type A = PanickingDrop; }
impl TrI8<{-2}> for Q { type A = u8; }
impl TrU<{340282366920938463463374607431768211455u128}> for Q { type A = PanickingDrop; }
impl TrU<{340282366920938463463374607431768211454u128}> for Q { type A = u8; }
impl TrB<true> for Q { type A = PanickingDrop; }
impl TrB<false> for Q { type A = u8; }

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
    pub fn h<S: TrB<{true}>>(&self, a: S::A) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(a);
            self.cell.write(Tracked(&mut g), 1u32);
        }); }
    pub fn go(&self, d: PanickingDrop) { self.h::<Q>(d); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(PanickingDrop(1)) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] p_c01_const_i8 r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub fn eat_u8(d: u8) opens_invariants none no_unwind { }
pub trait Z {}
impl Z for u8 {}
pub trait Zg<A> {}
impl<A> Zg<A> for u8 {}
pub trait TrI8<const C: i8> { type A; }
pub trait TrU<const C: u128> { type A; }
pub trait TrB<const C: bool> { type A; }
pub struct Q;
impl TrI8<{-1}> for Q { type A = PanickingDrop; }
impl TrI8<{-2}> for Q { type A = u8; }
impl TrU<{340282366920938463463374607431768211455u128}> for Q { type A = PanickingDrop; }
impl TrU<{340282366920938463463374607431768211454u128}> for Q { type A = u8; }
impl TrB<true> for Q { type A = PanickingDrop; }
impl TrB<false> for Q { type A = u8; }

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
    pub fn h<S: TrI8<{-1}>>(&self, a: S::A) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(a);
            self.cell.write(Tracked(&mut g), 1u32);
        }); }
    pub fn go(&self, d: PanickingDrop) { self.h::<Q>(d); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(PanickingDrop(1)) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] p_c01_const_u128 r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub fn eat_u8(d: u8) opens_invariants none no_unwind { }
pub trait Z {}
impl Z for u8 {}
pub trait Zg<A> {}
impl<A> Zg<A> for u8 {}
pub trait TrI8<const C: i8> { type A; }
pub trait TrU<const C: u128> { type A; }
pub trait TrB<const C: bool> { type A; }
pub struct Q;
impl TrI8<{-1}> for Q { type A = PanickingDrop; }
impl TrI8<{-2}> for Q { type A = u8; }
impl TrU<{340282366920938463463374607431768211455u128}> for Q { type A = PanickingDrop; }
impl TrU<{340282366920938463463374607431768211454u128}> for Q { type A = u8; }
impl TrB<true> for Q { type A = PanickingDrop; }
impl TrB<false> for Q { type A = u8; }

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
    pub fn h<S: TrU<{340282366920938463463374607431768211455u128}>>(&self, a: S::A) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(a);
            self.cell.write(Tracked(&mut g), 1u32);
        }); }
    pub fn go(&self, d: PanickingDrop) { self.h::<Q>(d); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(PanickingDrop(1)) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // control
    #[test] p_c01c_const_bool_ctl r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub fn eat_u8(d: u8) opens_invariants none no_unwind { }
pub trait Z {}
impl Z for u8 {}
pub trait Zg<A> {}
impl<A> Zg<A> for u8 {}
pub trait TrI8<const C: i8> { type A; }
pub trait TrU<const C: u128> { type A; }
pub trait TrB<const C: bool> { type A; }
pub struct Q;
impl TrI8<{-1}> for Q { type A = PanickingDrop; }
impl TrI8<{-2}> for Q { type A = u8; }
impl TrU<{340282366920938463463374607431768211455u128}> for Q { type A = PanickingDrop; }
impl TrU<{340282366920938463463374607431768211454u128}> for Q { type A = u8; }
impl TrB<true> for Q { type A = PanickingDrop; }
impl TrB<false> for Q { type A = u8; }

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
    pub fn h<S: TrB<{false}>>(&self, a: S::A) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(a);
            self.cell.write(Tracked(&mut g), 1u32);
        }); }
    pub fn go(&self, d: u8) { self.h::<Q>(d); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(7u8) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // control
    #[test] p_c01c_const_i8_ctl r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub fn eat_u8(d: u8) opens_invariants none no_unwind { }
pub trait Z {}
impl Z for u8 {}
pub trait Zg<A> {}
impl<A> Zg<A> for u8 {}
pub trait TrI8<const C: i8> { type A; }
pub trait TrU<const C: u128> { type A; }
pub trait TrB<const C: bool> { type A; }
pub struct Q;
impl TrI8<{-1}> for Q { type A = PanickingDrop; }
impl TrI8<{-2}> for Q { type A = u8; }
impl TrU<{340282366920938463463374607431768211455u128}> for Q { type A = PanickingDrop; }
impl TrU<{340282366920938463463374607431768211454u128}> for Q { type A = u8; }
impl TrB<true> for Q { type A = PanickingDrop; }
impl TrB<false> for Q { type A = u8; }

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
    pub fn h<S: TrI8<{-2}>>(&self, a: S::A) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(a);
            self.cell.write(Tracked(&mut g), 1u32);
        }); }
    pub fn go(&self, d: u8) { self.h::<Q>(d); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(7u8) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // control
    #[test] p_c01c_const_u128_ctl r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub fn eat_u8(d: u8) opens_invariants none no_unwind { }
pub trait Z {}
impl Z for u8 {}
pub trait Zg<A> {}
impl<A> Zg<A> for u8 {}
pub trait TrI8<const C: i8> { type A; }
pub trait TrU<const C: u128> { type A; }
pub trait TrB<const C: bool> { type A; }
pub struct Q;
impl TrI8<{-1}> for Q { type A = PanickingDrop; }
impl TrI8<{-2}> for Q { type A = u8; }
impl TrU<{340282366920938463463374607431768211455u128}> for Q { type A = PanickingDrop; }
impl TrU<{340282366920938463463374607431768211454u128}> for Q { type A = u8; }
impl TrB<true> for Q { type A = PanickingDrop; }
impl TrB<false> for Q { type A = u8; }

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
    pub fn h<S: TrU<{340282366920938463463374607431768211454u128}>>(&self, a: S::A) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(a);
            self.cell.write(Tracked(&mut g), 1u32);
        }); }
    pub fn go(&self, d: u8) { self.h::<Q>(d); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(7u8) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] p_d_dyn_bare r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub fn eat_u8(d: u8) opens_invariants none no_unwind { }
pub trait Z {}
impl Z for u8 {}
pub trait Zg<A> {}
impl<A> Zg<A> for u8 {}
pub trait Tr2<X: ?Sized> { type A; }
pub struct Q;
impl Tr2<dyn Z> for Q { type A = PanickingDrop; }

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
    pub fn h<S: Tr2<dyn Z>>(&self, a: S::A) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(a);
            self.cell.write(Tracked(&mut g), 1u32);
        }); }
    pub fn go(&self, d: PanickingDrop) { self.h::<Q>(d); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(PanickingDrop(1)) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // control
    #[test] p_d_dyn_barec r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub fn eat_u8(d: u8) opens_invariants none no_unwind { }
pub trait Z {}
impl Z for u8 {}
pub trait Zg<A> {}
impl<A> Zg<A> for u8 {}
pub trait Tr2<X: ?Sized> { type A; }
pub struct Q;
impl Tr2<dyn Z> for Q { type A = u8; }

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
    pub fn h<S: Tr2<dyn Z>>(&self, a: S::A) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(a);
            self.cell.write(Tracked(&mut g), 1u32);
        }); }
    pub fn go(&self, d: u8) { self.h::<Q>(d); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(7u8) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] p_d_generic_param r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub fn eat_u8(d: u8) opens_invariants none no_unwind { }
pub trait Z {}
impl Z for u8 {}
pub trait Zg<A> {}
impl<A> Zg<A> for u8 {}
pub trait Tr2<X: ?Sized> { type A; }
pub struct Q;
impl Tr2<Box<dyn Zg<[u8; 2]>>> for Q { type A = PanickingDrop; }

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
    pub fn h<S: Tr2<Box<dyn Zg<[u8; 2]>>>>(&self, a: S::A) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(a);
            self.cell.write(Tracked(&mut g), 1u32);
        }); }
    pub fn go(&self, d: PanickingDrop) { self.h::<Q>(d); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(PanickingDrop(1)) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // control
    #[test] p_d_generic_paramc r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub fn eat_u8(d: u8) opens_invariants none no_unwind { }
pub trait Z {}
impl Z for u8 {}
pub trait Zg<A> {}
impl<A> Zg<A> for u8 {}
pub trait Tr2<X: ?Sized> { type A; }
pub struct Q;
impl Tr2<Box<dyn Zg<[u8; 2]>>> for Q { type A = u8; }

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
    pub fn h<S: Tr2<Box<dyn Zg<[u8; 2]>>>>(&self, a: S::A) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(a);
            self.cell.write(Tracked(&mut g), 1u32);
        }); }
    pub fn go(&self, d: u8) { self.h::<Q>(d); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(7u8) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] p_d_hr r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub fn eat_u8(d: u8) opens_invariants none no_unwind { }
pub trait Z {}
impl Z for u8 {}
pub trait Zg<A> {}
impl<A> Zg<A> for u8 {}
pub trait Tr2<X: ?Sized> { type A; }
pub struct Q;
pub trait Zh<X> {}
impl Tr2<Box<dyn for<'a> Zh<&'a u8>>> for Q { type A = PanickingDrop; }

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
    pub fn h<S: Tr2<Box<dyn for<'a> Zh<&'a u8>>>>(&self, a: S::A) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(a);
            self.cell.write(Tracked(&mut g), 1u32);
        }); }
    pub fn go(&self, d: PanickingDrop) { self.h::<Q>(d); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(PanickingDrop(1)) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // control
    #[test] p_d_hrc r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub fn eat_u8(d: u8) opens_invariants none no_unwind { }
pub trait Z {}
impl Z for u8 {}
pub trait Zg<A> {}
impl<A> Zg<A> for u8 {}
pub trait Tr2<X: ?Sized> { type A; }
pub struct Q;
pub trait Zh<X> {}
impl Tr2<Box<dyn for<'a> Zh<&'a u8>>> for Q { type A = u8; }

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
    pub fn h<S: Tr2<Box<dyn for<'a> Zh<&'a u8>>>>(&self, a: S::A) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(a);
            self.cell.write(Tracked(&mut g), 1u32);
        }); }
    pub fn go(&self, d: u8) { self.h::<Q>(d); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(7u8) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] p_d_plain r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub fn eat_u8(d: u8) opens_invariants none no_unwind { }
pub trait Z {}
impl Z for u8 {}
pub trait Zg<A> {}
impl<A> Zg<A> for u8 {}
pub trait Tr2<X: ?Sized> { type A; }
pub struct Q;
impl Tr2<Box<dyn Z>> for Q { type A = PanickingDrop; }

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
    pub fn h<S: Tr2<Box<dyn Z>>>(&self, a: S::A) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(a);
            self.cell.write(Tracked(&mut g), 1u32);
        }); }
    pub fn go(&self, d: PanickingDrop) { self.h::<Q>(d); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(PanickingDrop(1)) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // control
    #[test] p_d_plainc r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub fn eat_u8(d: u8) opens_invariants none no_unwind { }
pub trait Z {}
impl Z for u8 {}
pub trait Zg<A> {}
impl<A> Zg<A> for u8 {}
pub trait Tr2<X: ?Sized> { type A; }
pub struct Q;
impl Tr2<Box<dyn Z>> for Q { type A = u8; }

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
    pub fn h<S: Tr2<Box<dyn Z>>>(&self, a: S::A) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(a);
            self.cell.write(Tracked(&mut g), 1u32);
        }); }
    pub fn go(&self, d: u8) { self.h::<Q>(d); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(7u8) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] p_d_ref r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub fn eat_u8(d: u8) opens_invariants none no_unwind { }
pub trait Z {}
impl Z for u8 {}
pub trait Zg<A> {}
impl<A> Zg<A> for u8 {}
pub trait Tr2<X: ?Sized> { type A; }
pub struct Q;
impl Tr2<&'static dyn Z> for Q { type A = PanickingDrop; }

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
    pub fn h<S: Tr2<&'static dyn Z>>(&self, a: S::A) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(a);
            self.cell.write(Tracked(&mut g), 1u32);
        }); }
    pub fn go(&self, d: PanickingDrop) { self.h::<Q>(d); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(PanickingDrop(1)) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // control
    #[test] p_d_refc r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub fn eat_u8(d: u8) opens_invariants none no_unwind { }
pub trait Z {}
impl Z for u8 {}
pub trait Zg<A> {}
impl<A> Zg<A> for u8 {}
pub trait Tr2<X: ?Sized> { type A; }
pub struct Q;
impl Tr2<&'static dyn Z> for Q { type A = u8; }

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
    pub fn h<S: Tr2<&'static dyn Z>>(&self, a: S::A) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(a);
            self.cell.write(Tracked(&mut g), 1u32);
        }); }
    pub fn go(&self, d: u8) { self.h::<Q>(d); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(7u8) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] p_d_refmut r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub fn eat_u8(d: u8) opens_invariants none no_unwind { }
pub trait Z {}
impl Z for u8 {}
pub trait Zg<A> {}
impl<A> Zg<A> for u8 {}
pub trait Tr2<X: ?Sized> { type A; }
pub struct Q;
impl Tr2<&'static mut dyn Z> for Q { type A = PanickingDrop; }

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
    pub fn h<S: Tr2<&'static mut dyn Z>>(&self, a: S::A) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(a);
            self.cell.write(Tracked(&mut g), 1u32);
        }); }
    pub fn go(&self, d: PanickingDrop) { self.h::<Q>(d); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(PanickingDrop(1)) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // control
    #[test] p_d_refmutc r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub fn eat_u8(d: u8) opens_invariants none no_unwind { }
pub trait Z {}
impl Z for u8 {}
pub trait Zg<A> {}
impl<A> Zg<A> for u8 {}
pub trait Tr2<X: ?Sized> { type A; }
pub struct Q;
impl Tr2<&'static mut dyn Z> for Q { type A = u8; }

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
    pub fn h<S: Tr2<&'static mut dyn Z>>(&self, a: S::A) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(a);
            self.cell.write(Tracked(&mut g), 1u32);
        }); }
    pub fn go(&self, d: u8) { self.h::<Q>(d); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(7u8) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] p_d_same_trait_diff_auto r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub fn eat_u8(d: u8) opens_invariants none no_unwind { }
pub trait Z {}
impl Z for u8 {}
pub trait Zg<A> {}
impl<A> Zg<A> for u8 {}
pub trait Tr2<X: ?Sized> { type A; }
pub struct Q;
impl Tr2<Box<dyn Z>> for Q { type A = u8; }
impl Tr2<Box<dyn Z + Send>> for Q { type A = PanickingDrop; }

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
    pub fn h<S: Tr2<Box<dyn Z + Send>>>(&self, a: S::A) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(a);
            self.cell.write(Tracked(&mut g), 1u32);
        }); }
    pub fn go(&self, d: PanickingDrop) { self.h::<Q>(d); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(PanickingDrop(1)) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // control
    #[test] p_d_same_trait_diff_autoc r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub fn eat_u8(d: u8) opens_invariants none no_unwind { }
pub trait Z {}
impl Z for u8 {}
pub trait Zg<A> {}
impl<A> Zg<A> for u8 {}
pub trait Tr2<X: ?Sized> { type A; }
pub struct Q;
impl Tr2<Box<dyn Z>> for Q { type A = u8; }
impl Tr2<Box<dyn Z + Send>> for Q { type A = u8; }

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
    pub fn h<S: Tr2<Box<dyn Z + Send>>>(&self, a: S::A) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(a);
            self.cell.write(Tracked(&mut g), 1u32);
        }); }
    pub fn go(&self, d: u8) { self.h::<Q>(d); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(7u8) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] p_d_send r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub fn eat_u8(d: u8) opens_invariants none no_unwind { }
pub trait Z {}
impl Z for u8 {}
pub trait Zg<A> {}
impl<A> Zg<A> for u8 {}
pub trait Tr2<X: ?Sized> { type A; }
pub struct Q;
impl Tr2<Box<dyn Z + Send>> for Q { type A = PanickingDrop; }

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
    pub fn h<S: Tr2<Box<dyn Z + Send>>>(&self, a: S::A) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(a);
            self.cell.write(Tracked(&mut g), 1u32);
        }); }
    pub fn go(&self, d: PanickingDrop) { self.h::<Q>(d); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(PanickingDrop(1)) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] p_d_send_sync r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub fn eat_u8(d: u8) opens_invariants none no_unwind { }
pub trait Z {}
impl Z for u8 {}
pub trait Zg<A> {}
impl<A> Zg<A> for u8 {}
pub trait Tr2<X: ?Sized> { type A; }
pub struct Q;
impl Tr2<Box<dyn Z + Send + Sync>> for Q { type A = PanickingDrop; }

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
    pub fn h<S: Tr2<Box<dyn Z + Send + Sync>>>(&self, a: S::A) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(a);
            self.cell.write(Tracked(&mut g), 1u32);
        }); }
    pub fn go(&self, d: PanickingDrop) { self.h::<Q>(d); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(PanickingDrop(1)) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // control
    #[test] p_d_send_syncc r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub fn eat_u8(d: u8) opens_invariants none no_unwind { }
pub trait Z {}
impl Z for u8 {}
pub trait Zg<A> {}
impl<A> Zg<A> for u8 {}
pub trait Tr2<X: ?Sized> { type A; }
pub struct Q;
impl Tr2<Box<dyn Z + Send + Sync>> for Q { type A = u8; }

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
    pub fn h<S: Tr2<Box<dyn Z + Send + Sync>>>(&self, a: S::A) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(a);
            self.cell.write(Tracked(&mut g), 1u32);
        }); }
    pub fn go(&self, d: u8) { self.h::<Q>(d); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(7u8) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // control
    #[test] p_d_sendc r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub fn eat_u8(d: u8) opens_invariants none no_unwind { }
pub trait Z {}
impl Z for u8 {}
pub trait Zg<A> {}
impl<A> Zg<A> for u8 {}
pub trait Tr2<X: ?Sized> { type A; }
pub struct Q;
impl Tr2<Box<dyn Z + Send>> for Q { type A = u8; }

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
    pub fn h<S: Tr2<Box<dyn Z + Send>>>(&self, a: S::A) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(a);
            self.cell.write(Tracked(&mut g), 1u32);
        }); }
    pub fn go(&self, d: u8) { self.h::<Q>(d); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(7u8) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] p_e07_generic_super_args r#"use vstd::prelude::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct B { x: u32 }
impl B {
    #[verifier::type_invariant] spec fn inv(&self) -> bool { self.x > 0 }
    pub fn new() -> (b: B) { B { x: 1 } }
    pub fn get(&self) -> (r: u32) ensures r > 0, { proof { use_type_invariant(self); } self.x }
}
pub trait Sup<X> { fn clear(&mut self) ensures no_unwind; }
pub trait Tr: Sup<u8> { }
pub struct W<T> { pub v: Option<T> }
impl<T> Sup<u8> for W<T> { fn clear(&mut self) { self.v = None; } }
impl<T> Tr for W<T> {}

impl B { pub fn go(&mut self, d: &mut dyn Tr) { helper(&mut self.x, d) } }
fn helper(x: &mut u32, d: &mut dyn Tr) ensures *final(x) > 0, no_unwind { *x = 0; d.clear(); *x = 1; }
fn conv<S: Tr + 'static>(w: &mut S) -> &mut dyn Tr { w }
pub fn coerce(b: &mut B, w: &mut W<PanickingDrop>) { let d = conv(w); b.go(d) }
fn mk(p: PanickingDrop) -> W<PanickingDrop> { W { v: Some(p) } }
} // verus!
fn main() {
    let mut b = B::new();
    let mut w = mk(PanickingDrop(1));
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { coerce(&mut b, &mut w); }));
    println!("caught panic: {} get() = {}", r.is_err(), b.get());
    std::mem::forget(w);
}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // control
    #[test] p_e07_generic_super_argsc r#"use vstd::prelude::*;
verus! {
pub struct B { x: u32 }
impl B {
    #[verifier::type_invariant] spec fn inv(&self) -> bool { self.x > 0 }
    pub fn new() -> (b: B) { B { x: 1 } }
    pub fn get(&self) -> (r: u32) ensures r > 0, { proof { use_type_invariant(self); } self.x }
}
pub trait Sup<X> { fn clear(&mut self) ensures no_unwind; }
pub trait Tr: Sup<u8> { }
pub struct W<T> { pub v: Option<T> }
impl<T> Sup<u8> for W<T> { fn clear(&mut self) { self.v = None; } }
impl<T> Tr for W<T> {}

impl B { pub fn go(&mut self, d: &mut dyn Tr) { helper(&mut self.x, d) } }
fn helper(x: &mut u32, d: &mut dyn Tr) ensures *final(x) > 0, no_unwind { *x = 0; d.clear(); *x = 1; }
fn conv<S: Tr + 'static>(w: &mut S) -> &mut dyn Tr { w }
pub fn coerce(b: &mut B, w: &mut W<u8>) { let d = conv(w); b.go(d) }
fn mk(p: u8) -> W<u8> { W { v: Some(p) } }
} // verus!
fn main() {
    let mut b = B::new();
    let mut w = mk(7u8);
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { coerce(&mut b, &mut w); }));
    println!("caught panic: {} get() = {}", r.is_err(), b.get());
    std::mem::forget(w);
}
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] p_e07b_generic_super_args_adt r#"use vstd::prelude::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct B { x: u32 }
impl B {
    #[verifier::type_invariant] spec fn inv(&self) -> bool { self.x > 0 }
    pub fn new() -> (b: B) { B { x: 1 } }
    pub fn get(&self) -> (r: u32) ensures r > 0, { proof { use_type_invariant(self); } self.x }
}
pub trait Sup<X> { fn clear(&mut self) ensures no_unwind; }
pub trait Tr: Sup<u8> { }
pub struct W<T> { pub v: Option<T> }
impl<T> Sup<u8> for W<T> { fn clear(&mut self) { self.v = None; } }
impl<T> Tr for W<T> {}

impl B { pub fn go(&mut self, d: &mut dyn Tr) { helper(&mut self.x, d) } }
fn helper(x: &mut u32, d: &mut dyn Tr) ensures *final(x) > 0, no_unwind { *x = 0; d.clear(); *x = 1; }
fn conv<T: 'static>(w: &mut W<T>) -> &mut dyn Tr { w }
pub fn coerce(b: &mut B, w: &mut W<PanickingDrop>) { let d = conv(w); b.go(d) }
fn mk(p: PanickingDrop) -> W<PanickingDrop> { W { v: Some(p) } }
} // verus!
fn main() {
    let mut b = B::new();
    let mut w = mk(PanickingDrop(1));
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { coerce(&mut b, &mut w); }));
    println!("caught panic: {} get() = {}", r.is_err(), b.get());
    std::mem::forget(w);
}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // control
    #[test] p_e07b_generic_super_args_adtc r#"use vstd::prelude::*;
verus! {
pub struct B { x: u32 }
impl B {
    #[verifier::type_invariant] spec fn inv(&self) -> bool { self.x > 0 }
    pub fn new() -> (b: B) { B { x: 1 } }
    pub fn get(&self) -> (r: u32) ensures r > 0, { proof { use_type_invariant(self); } self.x }
}
pub trait Sup<X> { fn clear(&mut self) ensures no_unwind; }
pub trait Tr: Sup<u8> { }
pub struct W<T> { pub v: Option<T> }
impl<T> Sup<u8> for W<T> { fn clear(&mut self) { self.v = None; } }
impl<T> Tr for W<T> {}

impl B { pub fn go(&mut self, d: &mut dyn Tr) { helper(&mut self.x, d) } }
fn helper(x: &mut u32, d: &mut dyn Tr) ensures *final(x) > 0, no_unwind { *x = 0; d.clear(); *x = 1; }
fn conv<T: 'static>(w: &mut W<T>) -> &mut dyn Tr { w }
pub fn coerce(b: &mut B, w: &mut W<u8>) { let d = conv(w); b.go(d) }
fn mk(p: u8) -> W<u8> { W { v: Some(p) } }
} // verus!
fn main() {
    let mut b = B::new();
    let mut w = mk(7u8);
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { coerce(&mut b, &mut w); }));
    println!("caught panic: {} get() = {}", r.is_err(), b.get());
    std::mem::forget(w);
}
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] p_e08_generic_principal r#"use vstd::prelude::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct B { x: u32 }
impl B {
    #[verifier::type_invariant] spec fn inv(&self) -> bool { self.x > 0 }
    pub fn new() -> (b: B) { B { x: 1 } }
    pub fn get(&self) -> (r: u32) ensures r > 0, { proof { use_type_invariant(self); } self.x }
}
pub trait Tr<X> { fn clear(&mut self) ensures no_unwind; }
pub struct W<T> { pub v: Option<T> }
impl<T, X> Tr<X> for W<T> { fn clear(&mut self) { self.v = None; } }

impl B { pub fn go(&mut self, d: &mut dyn Tr<u8>) { helper(&mut self.x, d) } }
fn helper(x: &mut u32, d: &mut dyn Tr<u8>) ensures *final(x) > 0, no_unwind { *x = 0; d.clear(); *x = 1; }
fn conv<T: 'static>(w: &mut W<T>) -> &mut dyn Tr<u8> { w }
pub fn coerce(b: &mut B, w: &mut W<PanickingDrop>) { let d = conv(w); b.go(d) }
fn mk(p: PanickingDrop) -> W<PanickingDrop> { W { v: Some(p) } }
} // verus!
fn main() {
    let mut b = B::new();
    let mut w = mk(PanickingDrop(1));
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { coerce(&mut b, &mut w); }));
    println!("caught panic: {} get() = {}", r.is_err(), b.get());
    std::mem::forget(w);
}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // control
    #[test] p_e08_generic_principalc r#"use vstd::prelude::*;
verus! {
pub struct B { x: u32 }
impl B {
    #[verifier::type_invariant] spec fn inv(&self) -> bool { self.x > 0 }
    pub fn new() -> (b: B) { B { x: 1 } }
    pub fn get(&self) -> (r: u32) ensures r > 0, { proof { use_type_invariant(self); } self.x }
}
pub trait Tr<X> { fn clear(&mut self) ensures no_unwind; }
pub struct W<T> { pub v: Option<T> }
impl<T, X> Tr<X> for W<T> { fn clear(&mut self) { self.v = None; } }

impl B { pub fn go(&mut self, d: &mut dyn Tr<u8>) { helper(&mut self.x, d) } }
fn helper(x: &mut u32, d: &mut dyn Tr<u8>) ensures *final(x) > 0, no_unwind { *x = 0; d.clear(); *x = 1; }
fn conv<T: 'static>(w: &mut W<T>) -> &mut dyn Tr<u8> { w }
pub fn coerce(b: &mut B, w: &mut W<u8>) { let d = conv(w); b.go(d) }
fn mk(p: u8) -> W<u8> { W { v: Some(p) } }
} // verus!
fn main() {
    let mut b = B::new();
    let mut w = mk(7u8);
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { coerce(&mut b, &mut w); }));
    println!("caught panic: {} get() = {}", r.is_err(), b.get());
    std::mem::forget(w);
}
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] p_e08b_generic_principal_param r#"use vstd::prelude::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct B { x: u32 }
impl B {
    #[verifier::type_invariant] spec fn inv(&self) -> bool { self.x > 0 }
    pub fn new() -> (b: B) { B { x: 1 } }
    pub fn get(&self) -> (r: u32) ensures r > 0, { proof { use_type_invariant(self); } self.x }
}
pub trait Tr<X> { fn clear(&mut self) ensures no_unwind; }
pub struct W<T> { pub v: Option<T> }
impl<T, X> Tr<X> for W<T> { fn clear(&mut self) { self.v = None; } }

impl B { pub fn go(&mut self, d: &mut dyn Tr<u8>) { helper(&mut self.x, d) } }
fn helper(x: &mut u32, d: &mut dyn Tr<u8>) ensures *final(x) > 0, no_unwind { *x = 0; d.clear(); *x = 1; }
fn conv<S: Tr<u8> + 'static>(w: &mut S) -> &mut dyn Tr<u8> { w }
pub fn coerce(b: &mut B, w: &mut W<PanickingDrop>) { let d = conv(w); b.go(d) }
fn mk(p: PanickingDrop) -> W<PanickingDrop> { W { v: Some(p) } }
} // verus!
fn main() {
    let mut b = B::new();
    let mut w = mk(PanickingDrop(1));
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { coerce(&mut b, &mut w); }));
    println!("caught panic: {} get() = {}", r.is_err(), b.get());
    std::mem::forget(w);
}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // control
    #[test] p_e08b_generic_principal_paramc r#"use vstd::prelude::*;
verus! {
pub struct B { x: u32 }
impl B {
    #[verifier::type_invariant] spec fn inv(&self) -> bool { self.x > 0 }
    pub fn new() -> (b: B) { B { x: 1 } }
    pub fn get(&self) -> (r: u32) ensures r > 0, { proof { use_type_invariant(self); } self.x }
}
pub trait Tr<X> { fn clear(&mut self) ensures no_unwind; }
pub struct W<T> { pub v: Option<T> }
impl<T, X> Tr<X> for W<T> { fn clear(&mut self) { self.v = None; } }

impl B { pub fn go(&mut self, d: &mut dyn Tr<u8>) { helper(&mut self.x, d) } }
fn helper(x: &mut u32, d: &mut dyn Tr<u8>) ensures *final(x) > 0, no_unwind { *x = 0; d.clear(); *x = 1; }
fn conv<S: Tr<u8> + 'static>(w: &mut S) -> &mut dyn Tr<u8> { w }
pub fn coerce(b: &mut B, w: &mut W<u8>) { let d = conv(w); b.go(d) }
fn mk(p: u8) -> W<u8> { W { v: Some(p) } }
} // verus!
fn main() {
    let mut b = B::new();
    let mut w = mk(7u8);
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { coerce(&mut b, &mut w); }));
    println!("caught panic: {} get() = {}", r.is_err(), b.get());
    std::mem::forget(w);
}
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] p_e09_drop_of_box_dyn r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub fn eat_u8(d: u8) opens_invariants none no_unwind { }
pub trait Z {}
impl Z for u8 {}
pub trait Zg<A> {}
impl<A> Zg<A> for u8 {}
pub trait Tr { }
pub struct W<T> { pub v: T }
impl<T> Tr for W<T> {}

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
    pub fn h(&self, d: Box<dyn Tr>) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(d);
            self.cell.write(Tracked(&mut g), 1u32);
        }); }
    pub fn go(&self, d: PanickingDrop) { let b: Box<dyn Tr> = Box::new(W { v: d }); self.h(b); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(PanickingDrop(1)) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `dyn Tr` in a `no_unwind` function, whose drop glue is not known here")
}

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] p_e11_param_src r#"use vstd::prelude::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct B { x: u32 }
impl B {
    #[verifier::type_invariant] spec fn inv(&self) -> bool { self.x > 0 }
    pub fn new() -> (b: B) { B { x: 1 } }
    pub fn get(&self) -> (r: u32) ensures r > 0, { proof { use_type_invariant(self); } self.x }
}
pub trait Tr { fn clear(&mut self) ensures no_unwind; }
pub struct W<T> { pub v: Option<T> }
impl<T> Tr for W<T> { fn clear(&mut self) { self.v = None; } }
pub struct Wrap<S>(pub S);
impl<S: Tr> Tr for Wrap<S> { fn clear(&mut self) { self.0.clear(); } }

impl B { pub fn go(&mut self, d: &mut dyn Tr) { helper(&mut self.x, d) } }
fn helper(x: &mut u32, d: &mut dyn Tr) ensures *final(x) > 0, no_unwind { *x = 0; d.clear(); *x = 1; }
fn conv2<S: Tr + 'static>(w: &mut S) -> &mut dyn Tr { w }
pub fn coerce(b: &mut B, w: &mut W<PanickingDrop>) { let d = conv2(w); b.go(d) }
fn mk(p: PanickingDrop) -> W<PanickingDrop> { W { v: Some(p) } }
} // verus!
fn main() {
    let mut b = B::new();
    let mut w = mk(PanickingDrop(1));
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { coerce(&mut b, &mut w); }));
    println!("caught panic: {} get() = {}", r.is_err(), b.get());
    std::mem::forget(w);
}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // control
    #[test] p_e11_param_srcc r#"use vstd::prelude::*;
verus! {
pub struct B { x: u32 }
impl B {
    #[verifier::type_invariant] spec fn inv(&self) -> bool { self.x > 0 }
    pub fn new() -> (b: B) { B { x: 1 } }
    pub fn get(&self) -> (r: u32) ensures r > 0, { proof { use_type_invariant(self); } self.x }
}
pub trait Tr { fn clear(&mut self) ensures no_unwind; }
pub struct W<T> { pub v: Option<T> }
impl<T> Tr for W<T> { fn clear(&mut self) { self.v = None; } }
pub struct Wrap<S>(pub S);
impl<S: Tr> Tr for Wrap<S> { fn clear(&mut self) { self.0.clear(); } }

impl B { pub fn go(&mut self, d: &mut dyn Tr) { helper(&mut self.x, d) } }
fn helper(x: &mut u32, d: &mut dyn Tr) ensures *final(x) > 0, no_unwind { *x = 0; d.clear(); *x = 1; }
fn conv2<S: Tr + 'static>(w: &mut S) -> &mut dyn Tr { w }
pub fn coerce(b: &mut B, w: &mut W<u8>) { let d = conv2(w); b.go(d) }
fn mk(p: u8) -> W<u8> { W { v: Some(p) } }
} // verus!
fn main() {
    let mut b = B::new();
    let mut w = mk(7u8);
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { coerce(&mut b, &mut w); }));
    println!("caught panic: {} get() = {}", r.is_err(), b.get());
    std::mem::forget(w);
}
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] p_e12_param_src_adt r#"use vstd::prelude::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct B { x: u32 }
impl B {
    #[verifier::type_invariant] spec fn inv(&self) -> bool { self.x > 0 }
    pub fn new() -> (b: B) { B { x: 1 } }
    pub fn get(&self) -> (r: u32) ensures r > 0, { proof { use_type_invariant(self); } self.x }
}
pub trait Tr { fn clear(&mut self) ensures no_unwind; }
pub struct W<T> { pub v: Option<T> }
impl<T> Tr for W<T> { fn clear(&mut self) { self.v = None; } }
pub struct Wrap<S>(pub S);
impl<S: Tr> Tr for Wrap<S> { fn clear(&mut self) { self.0.clear(); } }

impl B { pub fn go(&mut self, d: &mut dyn Tr) { helper(&mut self.x, d) } }
fn helper(x: &mut u32, d: &mut dyn Tr) ensures *final(x) > 0, no_unwind { *x = 0; d.clear(); *x = 1; }
fn conv3<S: Tr + 'static>(w: &mut Wrap<S>) -> &mut dyn Tr { w }
pub fn coerce(b: &mut B, w: &mut Wrap<W<PanickingDrop>>) { let d = conv3(w); b.go(d) }
fn mk(p: PanickingDrop) -> Wrap<W<PanickingDrop>> { Wrap(W { v: Some(p) }) }
} // verus!
fn main() {
    let mut b = B::new();
    let mut w = mk(PanickingDrop(1));
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { coerce(&mut b, &mut w); }));
    println!("caught panic: {} get() = {}", r.is_err(), b.get());
    std::mem::forget(w);
}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // control
    #[test] p_e12_param_src_adtc r#"use vstd::prelude::*;
verus! {
pub struct B { x: u32 }
impl B {
    #[verifier::type_invariant] spec fn inv(&self) -> bool { self.x > 0 }
    pub fn new() -> (b: B) { B { x: 1 } }
    pub fn get(&self) -> (r: u32) ensures r > 0, { proof { use_type_invariant(self); } self.x }
}
pub trait Tr { fn clear(&mut self) ensures no_unwind; }
pub struct W<T> { pub v: Option<T> }
impl<T> Tr for W<T> { fn clear(&mut self) { self.v = None; } }
pub struct Wrap<S>(pub S);
impl<S: Tr> Tr for Wrap<S> { fn clear(&mut self) { self.0.clear(); } }

impl B { pub fn go(&mut self, d: &mut dyn Tr) { helper(&mut self.x, d) } }
fn helper(x: &mut u32, d: &mut dyn Tr) ensures *final(x) > 0, no_unwind { *x = 0; d.clear(); *x = 1; }
fn conv3<S: Tr + 'static>(w: &mut Wrap<S>) -> &mut dyn Tr { w }
pub fn coerce(b: &mut B, w: &mut Wrap<W<u8>>) { let d = conv3(w); b.go(d) }
fn mk(p: u8) -> Wrap<W<u8>> { Wrap(W { v: Some(p) }) }
} // verus!
fn main() {
    let mut b = B::new();
    let mut w = mk(7u8);
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { coerce(&mut b, &mut w); }));
    println!("caught panic: {} get() = {}", r.is_err(), b.get());
    std::mem::forget(w);
}
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] p_i01_early_late_lifetimes r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub fn eat_u8(d: u8) opens_invariants none no_unwind { }
pub trait Z {}
impl Z for u8 {}
pub trait Zg<A> {}
impl<A> Zg<A> for u8 {}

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
    pub fn h<'a, 'b: 'a, T>(&self, a: &'a u8, b: &'b u8, x: T, y: impl Sized) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(y);
            self.cell.write(Tracked(&mut g), 1u32);
        }); }
    pub fn go(&self, d: PanickingDrop) { self.h(&1u8, &2u8, 1u8, d); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(PanickingDrop(1)) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // control
    #[test] p_i01c_early_late_lifetimes_ctl r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub fn eat_u8(d: u8) opens_invariants none no_unwind { }
pub trait Z {}
impl Z for u8 {}
pub trait Zg<A> {}
impl<A> Zg<A> for u8 {}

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
    pub fn h<'a, 'b: 'a, T>(&self, a: &'a u8, b: &'b u8, x: T, y: impl Sized) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(y);
            self.cell.write(Tracked(&mut g), 1u32);
        }); }
    pub fn go(&self, d: PanickingDrop) { self.h(&1u8, &2u8, d, 1u8); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(PanickingDrop(1)) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] p_i02_t_impl_generics r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub fn eat_u8(d: u8) opens_invariants none no_unwind { }
pub trait Z {}
impl Z for u8 {}
pub trait Zg<A> {}
impl<A> Zg<A> for u8 {}
pub trait Hv<U, V> { fn h<T>(&self, t: T, u: U, v: V); }
impl<U, V> Hv<U, V> for Holder { fn h<T>(&self, t: T, u: U, v: V) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(t);
            self.cell.write(Tracked(&mut g), 1u32);
        }); } }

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
    pub fn go(&self, d: PanickingDrop) { Hv::<u8, u8>::h::<PanickingDrop>(self, d, 2u8, 3u8); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(PanickingDrop(1)) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // control
    #[test] p_i02_tc_impl_generics r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub fn eat_u8(d: u8) opens_invariants none no_unwind { }
pub trait Z {}
impl Z for u8 {}
pub trait Zg<A> {}
impl<A> Zg<A> for u8 {}
pub trait Hv<U, V> { fn h<T>(&self, t: T, u: U, v: V); }
impl<U, V> Hv<U, V> for Holder { fn h<T>(&self, t: T, u: U, v: V) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(t);
            self.cell.write(Tracked(&mut g), 1u32);
        }); } }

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
    pub fn go(&self, d: u8) { Hv::<u8, u8>::h::<u8>(self, d, 2u8, 3u8); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(7u8) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] p_i02_u_impl_generics r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub fn eat_u8(d: u8) opens_invariants none no_unwind { }
pub trait Z {}
impl Z for u8 {}
pub trait Zg<A> {}
impl<A> Zg<A> for u8 {}
pub trait Hv<U, V> { fn h<T>(&self, t: T, u: U, v: V); }
impl<U, V> Hv<U, V> for Holder { fn h<T>(&self, t: T, u: U, v: V) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(u);
            self.cell.write(Tracked(&mut g), 1u32);
        }); } }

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
    pub fn go(&self, d: PanickingDrop) { Hv::<PanickingDrop, u8>::h::<u8>(self, 1u8, d, 3u8); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(PanickingDrop(1)) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // control
    #[test] p_i02_uc_impl_generics r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub fn eat_u8(d: u8) opens_invariants none no_unwind { }
pub trait Z {}
impl Z for u8 {}
pub trait Zg<A> {}
impl<A> Zg<A> for u8 {}
pub trait Hv<U, V> { fn h<T>(&self, t: T, u: U, v: V); }
impl<U, V> Hv<U, V> for Holder { fn h<T>(&self, t: T, u: U, v: V) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(u);
            self.cell.write(Tracked(&mut g), 1u32);
        }); } }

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
    pub fn go(&self, d: u8) { Hv::<u8, u8>::h::<u8>(self, 1u8, d, 3u8); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(7u8) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] p_i02_v_impl_generics r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub fn eat_u8(d: u8) opens_invariants none no_unwind { }
pub trait Z {}
impl Z for u8 {}
pub trait Zg<A> {}
impl<A> Zg<A> for u8 {}
pub trait Hv<U, V> { fn h<T>(&self, t: T, u: U, v: V); }
impl<U, V> Hv<U, V> for Holder { fn h<T>(&self, t: T, u: U, v: V) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(v);
            self.cell.write(Tracked(&mut g), 1u32);
        }); } }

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
    pub fn go(&self, d: PanickingDrop) { Hv::<u8, PanickingDrop>::h::<u8>(self, 1u8, 2u8, d); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(PanickingDrop(1)) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // control
    #[test] p_i02_vc_impl_generics r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub fn eat_u8(d: u8) opens_invariants none no_unwind { }
pub trait Z {}
impl Z for u8 {}
pub trait Zg<A> {}
impl<A> Zg<A> for u8 {}
pub trait Hv<U, V> { fn h<T>(&self, t: T, u: U, v: V); }
impl<U, V> Hv<U, V> for Holder { fn h<T>(&self, t: T, u: U, v: V) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(v);
            self.cell.write(Tracked(&mut g), 1u32);
        }); } }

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
    pub fn go(&self, d: u8) { Hv::<u8, u8>::h::<u8>(self, 1u8, 2u8, d); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(7u8) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] p_o01_opaque_concrete r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub fn eat_u8(d: u8) opens_invariants none no_unwind { }
pub trait Z {}
impl Z for u8 {}
pub trait Zg<A> {}
impl<A> Zg<A> for u8 {}
pub fn mk<T>(t: T) -> impl Sized { t }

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
    pub fn h<X: Sized>(&self, x: X) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(x);
            self.cell.write(Tracked(&mut g), 1u32);
        }); }
    pub fn go(&self, d: PanickingDrop) { self.h(mk(d)); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(PanickingDrop(1)) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // control
    #[test] p_o01c_opaque_concrete_ctl r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub fn eat_u8(d: u8) opens_invariants none no_unwind { }
pub trait Z {}
impl Z for u8 {}
pub trait Zg<A> {}
impl<A> Zg<A> for u8 {}
pub fn mk<T>(t: T) -> impl Sized { t }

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
    pub fn h<X: Sized>(&self, x: X) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(x);
            self.cell.write(Tracked(&mut g), 1u32);
        }); }
    pub fn go(&self, d: u8) { self.h(mk(d)); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(7u8) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] p_o02_opaque_generic_caller r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub fn eat_u8(d: u8) opens_invariants none no_unwind { }
pub trait Z {}
impl Z for u8 {}
pub trait Zg<A> {}
impl<A> Zg<A> for u8 {}
pub fn mk<T>(t: T) -> impl Sized { t }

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
    pub fn h<X: Sized>(&self, x: X) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(x);
            self.cell.write(Tracked(&mut g), 1u32);
        }); }
    pub fn g<T>(&self, t: T) { self.h(mk(t)); }
    pub fn go(&self, d: PanickingDrop) { self.g(d); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(PanickingDrop(1)) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // control
    #[test] p_o02c_opaque_generic_caller_ctl r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub fn eat_u8(d: u8) opens_invariants none no_unwind { }
pub trait Z {}
impl Z for u8 {}
pub trait Zg<A> {}
impl<A> Zg<A> for u8 {}
pub fn mk<T>(t: T) -> impl Sized { t }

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
    pub fn h<X: Sized>(&self, x: X) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(x);
            self.cell.write(Tracked(&mut g), 1u32);
        }); }
    pub fn g<T>(&self, t: T) { self.h(mk(t)); }
    pub fn go(&self, d: u8) { self.g(d); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(7u8) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] p_o03_opaque_inside_h r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub fn eat_u8(d: u8) opens_invariants none no_unwind { }
pub trait Z {}
impl Z for u8 {}
pub trait Zg<A> {}
impl<A> Zg<A> for u8 {}
pub fn mk<T>(t: T) -> impl Sized { t }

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
    pub fn h<T>(&self, t: T) { let o = mk(t); proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(o);
            self.cell.write(Tracked(&mut g), 1u32);
        }); }
    pub fn go(&self, d: PanickingDrop) { self.h(d); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(PanickingDrop(1)) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // control
    #[test] p_o03c_opaque_inside_h_ctl r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub fn eat_u8(d: u8) opens_invariants none no_unwind { }
pub trait Z {}
impl Z for u8 {}
pub trait Zg<A> {}
impl<A> Zg<A> for u8 {}
pub fn mk<T>(t: T) -> impl Sized { t }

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
    pub fn h<T>(&self, t: T) { let o = mk(t); proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(o);
            self.cell.write(Tracked(&mut g), 1u32);
        }); }
    pub fn go(&self, d: u8) { self.h(d); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(7u8) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] p_o04_opaque_in_tuple r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub fn eat_u8(d: u8) opens_invariants none no_unwind { }
pub trait Z {}
impl Z for u8 {}
pub trait Zg<A> {}
impl<A> Zg<A> for u8 {}
pub fn mk<T>(t: T) -> impl Sized { t }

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
    pub fn h<T>(&self, t: T) { let o = (mk(t), 1u8); proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(o);
            self.cell.write(Tracked(&mut g), 1u32);
        }); }
    pub fn go(&self, d: PanickingDrop) { self.h(d); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(PanickingDrop(1)) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] p_o05_opaque_as_trait_self r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub fn eat_u8(d: u8) opens_invariants none no_unwind { }
pub trait Z {}
impl Z for u8 {}
pub trait Zg<A> {}
impl<A> Zg<A> for u8 {}
pub fn mk<T>(t: T) -> impl Sized { t }
pub trait Tp { type A; }
impl<T> Tp for T { type A = T; }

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
    pub fn h<S: Tp>(&self, s: S::A) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(s);
            self.cell.write(Tracked(&mut g), 1u32);
        }); }
    pub fn g<T>(&self, t: T) { self.h::<T>(t); }
    pub fn go(&self, d: PanickingDrop) { self.g(d); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(PanickingDrop(1)) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] p_r_blanket_box r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub fn eat_u8(d: u8) opens_invariants none no_unwind { }
pub trait Z {}
impl Z for u8 {}
pub trait Zg<A> {}
impl<A> Zg<A> for u8 {}
pub trait Run<X: ?Sized> { fn run<T>(&self, d: T); }
pub trait RunS<X: ?Sized> { fn run<T>(&self, d: T); }
impl<X: ?Sized> Run<Box<X>> for Holder { fn run<T>(&self, d: T) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(d);
            self.cell.write(Tracked(&mut g), 1u32);
        }); } }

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
    pub fn w<R: Run<Box<dyn Z + Send>>, T>(r: &R, d: T) { r.run(d); }
    pub fn go(&self, d: PanickingDrop) { Holder::w(self, d); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(PanickingDrop(1)) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] p_r_closure_method_g r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub fn eat_u8(d: u8) opens_invariants none no_unwind { }
pub trait Z {}
impl Z for u8 {}
pub trait Zg<A> {}
impl<A> Zg<A> for u8 {}
pub trait RunG { fn run<G: FnOnce(), T>(&self, cl: G, d: T); }
impl RunG for Holder { fn run<G: FnOnce(), T>(&self, cl: G, d: T) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(d);
            self.cell.write(Tracked(&mut g), 1u32);
        }); } }
pub trait RunH { fn run<G: FnOnce(), T>(&self, cl: G, d: T); }
impl RunH for Holder { fn run<G: FnOnce(), T>(&self, cl: G, d: T) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(cl);
            self.cell.write(Tracked(&mut g), 1u32);
        }); } }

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
    pub fn w<R: RunH, T>(r: &R, d: T) { r.run(move || { let _x = &d; }, 1u8); }
    pub fn go(&self, d: PanickingDrop) { Holder::w(self, d); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(PanickingDrop(1)) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // control
    #[test] p_r_closure_method_gc r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub fn eat_u8(d: u8) opens_invariants none no_unwind { }
pub trait Z {}
impl Z for u8 {}
pub trait Zg<A> {}
impl<A> Zg<A> for u8 {}
pub trait RunG { fn run<G: FnOnce(), T>(&self, cl: G, d: T); }
impl RunG for Holder { fn run<G: FnOnce(), T>(&self, cl: G, d: T) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(d);
            self.cell.write(Tracked(&mut g), 1u32);
        }); } }
pub trait RunH { fn run<G: FnOnce(), T>(&self, cl: G, d: T); }
impl RunH for Holder { fn run<G: FnOnce(), T>(&self, cl: G, d: T) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(cl);
            self.cell.write(Tracked(&mut g), 1u32);
        }); } }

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
    pub fn w<R: RunH, T>(r: &R, d: T) { r.run(move || { let _x = &d; }, 1u8); }
    pub fn go(&self, d: u8) { Holder::w(self, d); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(7u8) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] p_r_closure_method_t r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub fn eat_u8(d: u8) opens_invariants none no_unwind { }
pub trait Z {}
impl Z for u8 {}
pub trait Zg<A> {}
impl<A> Zg<A> for u8 {}
pub trait RunG { fn run<G: FnOnce(), T>(&self, cl: G, d: T); }
impl RunG for Holder { fn run<G: FnOnce(), T>(&self, cl: G, d: T) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(d);
            self.cell.write(Tracked(&mut g), 1u32);
        }); } }
pub trait RunH { fn run<G: FnOnce(), T>(&self, cl: G, d: T); }
impl RunH for Holder { fn run<G: FnOnce(), T>(&self, cl: G, d: T) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(cl);
            self.cell.write(Tracked(&mut g), 1u32);
        }); } }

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
    pub fn w<R: RunG, T>(r: &R, d: T) { r.run(|| {}, d); }
    pub fn go(&self, d: PanickingDrop) { Holder::w(self, d); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(PanickingDrop(1)) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // control
    #[test] p_r_closure_method_tc r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub fn eat_u8(d: u8) opens_invariants none no_unwind { }
pub trait Z {}
impl Z for u8 {}
pub trait Zg<A> {}
impl<A> Zg<A> for u8 {}
pub trait RunG { fn run<G: FnOnce(), T>(&self, cl: G, d: T); }
impl RunG for Holder { fn run<G: FnOnce(), T>(&self, cl: G, d: T) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(d);
            self.cell.write(Tracked(&mut g), 1u32);
        }); } }
pub trait RunH { fn run<G: FnOnce(), T>(&self, cl: G, d: T); }
impl RunH for Holder { fn run<G: FnOnce(), T>(&self, cl: G, d: T) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(cl);
            self.cell.write(Tracked(&mut g), 1u32);
        }); } }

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
    pub fn w<R: RunG, T>(r: &R, d: T) { r.run(|| {}, d); }
    pub fn go(&self, d: u8) { Holder::w(self, d); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(7u8) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] p_r_dyn_hr r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub fn eat_u8(d: u8) opens_invariants none no_unwind { }
pub trait Z {}
impl Z for u8 {}
pub trait Zg<A> {}
impl<A> Zg<A> for u8 {}
pub trait Run<X: ?Sized> { fn run<T>(&self, d: T); }
pub trait RunS<X: ?Sized> { fn run<T>(&self, d: T); }
pub trait Zh<X> {}
impl Run<Box<dyn for<'a> Zh<&'a u8>>> for Holder { fn run<T>(&self, d: T) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(d);
            self.cell.write(Tracked(&mut g), 1u32);
        }); } }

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
    pub fn w<R: Run<Box<dyn for<'a> Zh<&'a u8>>>, T>(r: &R, d: T) { r.run(d); }
    pub fn go(&self, d: PanickingDrop) { Holder::w(self, d); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(PanickingDrop(1)) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // control
    #[test] p_r_dyn_hrc r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub fn eat_u8(d: u8) opens_invariants none no_unwind { }
pub trait Z {}
impl Z for u8 {}
pub trait Zg<A> {}
impl<A> Zg<A> for u8 {}
pub trait Run<X: ?Sized> { fn run<T>(&self, d: T); }
pub trait RunS<X: ?Sized> { fn run<T>(&self, d: T); }
pub trait Zh<X> {}
impl Run<Box<dyn for<'a> Zh<&'a u8>>> for Holder { fn run<T>(&self, d: T) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(d);
            self.cell.write(Tracked(&mut g), 1u32);
        }); } }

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
    pub fn w<R: Run<Box<dyn for<'a> Zh<&'a u8>>>, T>(r: &R, d: T) { r.run(d); }
    pub fn go(&self, d: u8) { Holder::w(self, d); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(7u8) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] p_r_dyn_send r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub fn eat_u8(d: u8) opens_invariants none no_unwind { }
pub trait Z {}
impl Z for u8 {}
pub trait Zg<A> {}
impl<A> Zg<A> for u8 {}
pub trait Run<X: ?Sized> { fn run<T>(&self, d: T); }
pub trait RunS<X: ?Sized> { fn run<T>(&self, d: T); }
impl Run<Box<dyn Z + Send>> for Holder { fn run<T>(&self, d: T) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(d);
            self.cell.write(Tracked(&mut g), 1u32);
        }); } }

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
    pub fn w<R: Run<Box<dyn Z + Send>>, T>(r: &R, d: T) { r.run(d); }
    pub fn go(&self, d: PanickingDrop) { Holder::w(self, d); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(PanickingDrop(1)) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // control
    #[test] p_r_dyn_sendc r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub fn eat_u8(d: u8) opens_invariants none no_unwind { }
pub trait Z {}
impl Z for u8 {}
pub trait Zg<A> {}
impl<A> Zg<A> for u8 {}
pub trait Run<X: ?Sized> { fn run<T>(&self, d: T); }
pub trait RunS<X: ?Sized> { fn run<T>(&self, d: T); }
impl Run<Box<dyn Z + Send>> for Holder { fn run<T>(&self, d: T) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(d);
            self.cell.write(Tracked(&mut g), 1u32);
        }); } }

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
    pub fn w<R: Run<Box<dyn Z + Send>>, T>(r: &R, d: T) { r.run(d); }
    pub fn go(&self, d: u8) { Holder::w(self, d); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(7u8) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] p_r_dyn_two_impls r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub fn eat_u8(d: u8) opens_invariants none no_unwind { }
pub trait Z {}
impl Z for u8 {}
pub trait Zg<A> {}
impl<A> Zg<A> for u8 {}
pub trait Run<X: ?Sized> { fn run<T>(&self, d: T); }
pub trait RunS<X: ?Sized> { fn run<T>(&self, d: T); }
pub struct Safe;
impl Run<Box<dyn Z + Send>> for Holder { fn run<T>(&self, d: T) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(d);
            self.cell.write(Tracked(&mut g), 1u32);
        }); } }
impl Run<Box<dyn Z>> for Holder { fn run<T>(&self, d: T) { } }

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
    pub fn w<R: Run<Box<dyn Z + Send>>, T>(r: &R, d: T) { r.run(d); }
    pub fn go(&self, d: PanickingDrop) { Holder::w(self, d); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(PanickingDrop(1)) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // control
    #[test] p_r_dyn_two_implsc r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub fn eat_u8(d: u8) opens_invariants none no_unwind { }
pub trait Z {}
impl Z for u8 {}
pub trait Zg<A> {}
impl<A> Zg<A> for u8 {}
pub trait Run<X: ?Sized> { fn run<T>(&self, d: T); }
pub trait RunS<X: ?Sized> { fn run<T>(&self, d: T); }
pub struct Safe;
impl Run<Box<dyn Z + Send>> for Holder { fn run<T>(&self, d: T) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(d);
            self.cell.write(Tracked(&mut g), 1u32);
        }); } }
impl Run<Box<dyn Z>> for Holder { fn run<T>(&self, d: T) { } }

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
    pub fn w<R: Run<Box<dyn Z + Send>>, T>(r: &R, d: T) { r.run(d); }
    pub fn go(&self, d: u8) { Holder::w(self, d); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(7u8) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] p4_e07_generic_super_args r#"use vstd::prelude::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct B { x: u32 }
impl B {
    #[verifier::type_invariant] spec fn inv(&self) -> bool { self.x > 0 }
    pub fn new() -> (b: B) { B { x: 1 } }
    pub fn get(&self) -> (r: u32) ensures r > 0, { proof { use_type_invariant(self); } self.x }
}
pub trait Sup<X> { fn clear(&mut self) ensures no_unwind; }
pub trait Tr: Sup<u8> { }
pub struct W<T> { pub v: Option<T> }
impl<T> Sup<u8> for W<T> { fn clear(&mut self) { self.v = None; } }
impl<T> Tr for W<T> {}

impl B { pub fn go(&mut self, d: &mut dyn Tr) { helper(&mut self.x, d) } }
fn helper(x: &mut u32, d: &mut dyn Tr) ensures *final(x) > 0, no_unwind { *x = 0; d.clear(); *x = 1; }
fn conv<S: Tr + 'static>(w: &mut S) -> &mut dyn Tr { w }
pub fn coerce(b: &mut B, w: &mut W<PanickingDrop>) { let d = conv(w); b.go(d) }
fn mk(p: PanickingDrop) -> W<PanickingDrop> { W { v: Some(p) } }
} // verus!
fn main() {
    let mut b = B::new();
    let mut w = mk(PanickingDrop(1));
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { coerce(&mut b, &mut w); }));
    println!("caught panic: {} get() = {}", r.is_err(), b.get());
    std::mem::forget(w);
}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // control
    #[test] p4_e07_generic_super_argsc r#"use vstd::prelude::*;
verus! {
pub struct B { x: u32 }
impl B {
    #[verifier::type_invariant] spec fn inv(&self) -> bool { self.x > 0 }
    pub fn new() -> (b: B) { B { x: 1 } }
    pub fn get(&self) -> (r: u32) ensures r > 0, { proof { use_type_invariant(self); } self.x }
}
pub trait Sup<X> { fn clear(&mut self) ensures no_unwind; }
pub trait Tr: Sup<u8> { }
pub struct W<T> { pub v: Option<T> }
impl<T> Sup<u8> for W<T> { fn clear(&mut self) { self.v = None; } }
impl<T> Tr for W<T> {}

impl B { pub fn go(&mut self, d: &mut dyn Tr) { helper(&mut self.x, d) } }
fn helper(x: &mut u32, d: &mut dyn Tr) ensures *final(x) > 0, no_unwind { *x = 0; d.clear(); *x = 1; }
fn conv<S: Tr + 'static>(w: &mut S) -> &mut dyn Tr { w }
pub fn coerce(b: &mut B, w: &mut W<u8>) { let d = conv(w); b.go(d) }
fn mk(p: u8) -> W<u8> { W { v: Some(p) } }
} // verus!
fn main() {
    let mut b = B::new();
    let mut w = mk(7u8);
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { coerce(&mut b, &mut w); }));
    println!("caught panic: {} get() = {}", r.is_err(), b.get());
    std::mem::forget(w);
}
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] p4_e07b_generic_super_args_adt r#"use vstd::prelude::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct B { x: u32 }
impl B {
    #[verifier::type_invariant] spec fn inv(&self) -> bool { self.x > 0 }
    pub fn new() -> (b: B) { B { x: 1 } }
    pub fn get(&self) -> (r: u32) ensures r > 0, { proof { use_type_invariant(self); } self.x }
}
pub trait Sup<X> { fn clear(&mut self) ensures no_unwind; }
pub trait Tr: Sup<u8> { }
pub struct W<T> { pub v: Option<T> }
impl<T> Sup<u8> for W<T> { fn clear(&mut self) { self.v = None; } }
impl<T> Tr for W<T> {}

impl B { pub fn go(&mut self, d: &mut dyn Tr) { helper(&mut self.x, d) } }
fn helper(x: &mut u32, d: &mut dyn Tr) ensures *final(x) > 0, no_unwind { *x = 0; d.clear(); *x = 1; }
fn conv<T: 'static>(w: &mut W<T>) -> &mut dyn Tr { w }
pub fn coerce(b: &mut B, w: &mut W<PanickingDrop>) { let d = conv(w); b.go(d) }
fn mk(p: PanickingDrop) -> W<PanickingDrop> { W { v: Some(p) } }
} // verus!
fn main() {
    let mut b = B::new();
    let mut w = mk(PanickingDrop(1));
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { coerce(&mut b, &mut w); }));
    println!("caught panic: {} get() = {}", r.is_err(), b.get());
    std::mem::forget(w);
}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // control
    #[test] p4_e07b_generic_super_args_adtc r#"use vstd::prelude::*;
verus! {
pub struct B { x: u32 }
impl B {
    #[verifier::type_invariant] spec fn inv(&self) -> bool { self.x > 0 }
    pub fn new() -> (b: B) { B { x: 1 } }
    pub fn get(&self) -> (r: u32) ensures r > 0, { proof { use_type_invariant(self); } self.x }
}
pub trait Sup<X> { fn clear(&mut self) ensures no_unwind; }
pub trait Tr: Sup<u8> { }
pub struct W<T> { pub v: Option<T> }
impl<T> Sup<u8> for W<T> { fn clear(&mut self) { self.v = None; } }
impl<T> Tr for W<T> {}

impl B { pub fn go(&mut self, d: &mut dyn Tr) { helper(&mut self.x, d) } }
fn helper(x: &mut u32, d: &mut dyn Tr) ensures *final(x) > 0, no_unwind { *x = 0; d.clear(); *x = 1; }
fn conv<T: 'static>(w: &mut W<T>) -> &mut dyn Tr { w }
pub fn coerce(b: &mut B, w: &mut W<u8>) { let d = conv(w); b.go(d) }
fn mk(p: u8) -> W<u8> { W { v: Some(p) } }
} // verus!
fn main() {
    let mut b = B::new();
    let mut w = mk(7u8);
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { coerce(&mut b, &mut w); }));
    println!("caught panic: {} get() = {}", r.is_err(), b.get());
    std::mem::forget(w);
}
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] p4_e08_generic_principal r#"use vstd::prelude::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct B { x: u32 }
impl B {
    #[verifier::type_invariant] spec fn inv(&self) -> bool { self.x > 0 }
    pub fn new() -> (b: B) { B { x: 1 } }
    pub fn get(&self) -> (r: u32) ensures r > 0, { proof { use_type_invariant(self); } self.x }
}
pub trait Tr<X> { fn clear(&mut self) ensures no_unwind; }
pub struct W<T> { pub v: Option<T> }
impl<T, X> Tr<X> for W<T> { fn clear(&mut self) { self.v = None; } }

impl B { pub fn go(&mut self, d: &mut dyn Tr<u8>) { helper(&mut self.x, d) } }
fn helper(x: &mut u32, d: &mut dyn Tr<u8>) ensures *final(x) > 0, no_unwind { *x = 0; d.clear(); *x = 1; }
fn conv<T: 'static>(w: &mut W<T>) -> &mut dyn Tr<u8> { w }
pub fn coerce(b: &mut B, w: &mut W<PanickingDrop>) { let d = conv(w); b.go(d) }
fn mk(p: PanickingDrop) -> W<PanickingDrop> { W { v: Some(p) } }
} // verus!
fn main() {
    let mut b = B::new();
    let mut w = mk(PanickingDrop(1));
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { coerce(&mut b, &mut w); }));
    println!("caught panic: {} get() = {}", r.is_err(), b.get());
    std::mem::forget(w);
}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // control
    #[test] p4_e08_generic_principalc r#"use vstd::prelude::*;
verus! {
pub struct B { x: u32 }
impl B {
    #[verifier::type_invariant] spec fn inv(&self) -> bool { self.x > 0 }
    pub fn new() -> (b: B) { B { x: 1 } }
    pub fn get(&self) -> (r: u32) ensures r > 0, { proof { use_type_invariant(self); } self.x }
}
pub trait Tr<X> { fn clear(&mut self) ensures no_unwind; }
pub struct W<T> { pub v: Option<T> }
impl<T, X> Tr<X> for W<T> { fn clear(&mut self) { self.v = None; } }

impl B { pub fn go(&mut self, d: &mut dyn Tr<u8>) { helper(&mut self.x, d) } }
fn helper(x: &mut u32, d: &mut dyn Tr<u8>) ensures *final(x) > 0, no_unwind { *x = 0; d.clear(); *x = 1; }
fn conv<T: 'static>(w: &mut W<T>) -> &mut dyn Tr<u8> { w }
pub fn coerce(b: &mut B, w: &mut W<u8>) { let d = conv(w); b.go(d) }
fn mk(p: u8) -> W<u8> { W { v: Some(p) } }
} // verus!
fn main() {
    let mut b = B::new();
    let mut w = mk(7u8);
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { coerce(&mut b, &mut w); }));
    println!("caught panic: {} get() = {}", r.is_err(), b.get());
    std::mem::forget(w);
}
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] p4_e08b_generic_principal_param r#"use vstd::prelude::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct B { x: u32 }
impl B {
    #[verifier::type_invariant] spec fn inv(&self) -> bool { self.x > 0 }
    pub fn new() -> (b: B) { B { x: 1 } }
    pub fn get(&self) -> (r: u32) ensures r > 0, { proof { use_type_invariant(self); } self.x }
}
pub trait Tr<X> { fn clear(&mut self) ensures no_unwind; }
pub struct W<T> { pub v: Option<T> }
impl<T, X> Tr<X> for W<T> { fn clear(&mut self) { self.v = None; } }

impl B { pub fn go(&mut self, d: &mut dyn Tr<u8>) { helper(&mut self.x, d) } }
fn helper(x: &mut u32, d: &mut dyn Tr<u8>) ensures *final(x) > 0, no_unwind { *x = 0; d.clear(); *x = 1; }
fn conv<S: Tr<u8> + 'static>(w: &mut S) -> &mut dyn Tr<u8> { w }
pub fn coerce(b: &mut B, w: &mut W<PanickingDrop>) { let d = conv(w); b.go(d) }
fn mk(p: PanickingDrop) -> W<PanickingDrop> { W { v: Some(p) } }
} // verus!
fn main() {
    let mut b = B::new();
    let mut w = mk(PanickingDrop(1));
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { coerce(&mut b, &mut w); }));
    println!("caught panic: {} get() = {}", r.is_err(), b.get());
    std::mem::forget(w);
}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // control
    #[test] p4_e08b_generic_principal_paramc r#"use vstd::prelude::*;
verus! {
pub struct B { x: u32 }
impl B {
    #[verifier::type_invariant] spec fn inv(&self) -> bool { self.x > 0 }
    pub fn new() -> (b: B) { B { x: 1 } }
    pub fn get(&self) -> (r: u32) ensures r > 0, { proof { use_type_invariant(self); } self.x }
}
pub trait Tr<X> { fn clear(&mut self) ensures no_unwind; }
pub struct W<T> { pub v: Option<T> }
impl<T, X> Tr<X> for W<T> { fn clear(&mut self) { self.v = None; } }

impl B { pub fn go(&mut self, d: &mut dyn Tr<u8>) { helper(&mut self.x, d) } }
fn helper(x: &mut u32, d: &mut dyn Tr<u8>) ensures *final(x) > 0, no_unwind { *x = 0; d.clear(); *x = 1; }
fn conv<S: Tr<u8> + 'static>(w: &mut S) -> &mut dyn Tr<u8> { w }
pub fn coerce(b: &mut B, w: &mut W<u8>) { let d = conv(w); b.go(d) }
fn mk(p: u8) -> W<u8> { W { v: Some(p) } }
} // verus!
fn main() {
    let mut b = B::new();
    let mut w = mk(7u8);
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { coerce(&mut b, &mut w); }));
    println!("caught panic: {} get() = {}", r.is_err(), b.get());
    std::mem::forget(w);
}
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] p4_e09_drop_of_box_dyn r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub fn eat_u8(d: u8) opens_invariants none no_unwind { }
pub trait Z {}
impl Z for u8 {}
pub trait Zg<A> {}
impl<A> Zg<A> for u8 {}
pub trait Tr { }
pub struct W<T> { pub v: T }
impl<T> Tr for W<T> {}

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
    pub fn h(&self, d: Box<dyn Tr>) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(d);
            self.cell.write(Tracked(&mut g), 1u32);
        }); }
    pub fn go(&self, d: PanickingDrop) { let b: Box<dyn Tr> = Box::new(W { v: d }); self.h(b); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(PanickingDrop(1)) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `dyn Tr` in a `no_unwind` function, whose drop glue is not known here")
}

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] p4_e11_param_src r#"use vstd::prelude::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct B { x: u32 }
impl B {
    #[verifier::type_invariant] spec fn inv(&self) -> bool { self.x > 0 }
    pub fn new() -> (b: B) { B { x: 1 } }
    pub fn get(&self) -> (r: u32) ensures r > 0, { proof { use_type_invariant(self); } self.x }
}
pub trait Tr { fn clear(&mut self) ensures no_unwind; }
pub struct W<T> { pub v: Option<T> }
impl<T> Tr for W<T> { fn clear(&mut self) { self.v = None; } }
pub struct Wrap<S>(pub S);
impl<S: Tr> Tr for Wrap<S> { fn clear(&mut self) { self.0.clear(); } }

impl B { pub fn go(&mut self, d: &mut dyn Tr) { helper(&mut self.x, d) } }
fn helper(x: &mut u32, d: &mut dyn Tr) ensures *final(x) > 0, no_unwind { *x = 0; d.clear(); *x = 1; }
fn conv2<S: Tr + 'static>(w: &mut S) -> &mut dyn Tr { w }
pub fn coerce(b: &mut B, w: &mut W<PanickingDrop>) { let d = conv2(w); b.go(d) }
fn mk(p: PanickingDrop) -> W<PanickingDrop> { W { v: Some(p) } }
} // verus!
fn main() {
    let mut b = B::new();
    let mut w = mk(PanickingDrop(1));
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { coerce(&mut b, &mut w); }));
    println!("caught panic: {} get() = {}", r.is_err(), b.get());
    std::mem::forget(w);
}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // control
    #[test] p4_e11_param_srcc r#"use vstd::prelude::*;
verus! {
pub struct B { x: u32 }
impl B {
    #[verifier::type_invariant] spec fn inv(&self) -> bool { self.x > 0 }
    pub fn new() -> (b: B) { B { x: 1 } }
    pub fn get(&self) -> (r: u32) ensures r > 0, { proof { use_type_invariant(self); } self.x }
}
pub trait Tr { fn clear(&mut self) ensures no_unwind; }
pub struct W<T> { pub v: Option<T> }
impl<T> Tr for W<T> { fn clear(&mut self) { self.v = None; } }
pub struct Wrap<S>(pub S);
impl<S: Tr> Tr for Wrap<S> { fn clear(&mut self) { self.0.clear(); } }

impl B { pub fn go(&mut self, d: &mut dyn Tr) { helper(&mut self.x, d) } }
fn helper(x: &mut u32, d: &mut dyn Tr) ensures *final(x) > 0, no_unwind { *x = 0; d.clear(); *x = 1; }
fn conv2<S: Tr + 'static>(w: &mut S) -> &mut dyn Tr { w }
pub fn coerce(b: &mut B, w: &mut W<u8>) { let d = conv2(w); b.go(d) }
fn mk(p: u8) -> W<u8> { W { v: Some(p) } }
} // verus!
fn main() {
    let mut b = B::new();
    let mut w = mk(7u8);
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { coerce(&mut b, &mut w); }));
    println!("caught panic: {} get() = {}", r.is_err(), b.get());
    std::mem::forget(w);
}
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] p4_e12_param_src_adt r#"use vstd::prelude::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct B { x: u32 }
impl B {
    #[verifier::type_invariant] spec fn inv(&self) -> bool { self.x > 0 }
    pub fn new() -> (b: B) { B { x: 1 } }
    pub fn get(&self) -> (r: u32) ensures r > 0, { proof { use_type_invariant(self); } self.x }
}
pub trait Tr { fn clear(&mut self) ensures no_unwind; }
pub struct W<T> { pub v: Option<T> }
impl<T> Tr for W<T> { fn clear(&mut self) { self.v = None; } }
pub struct Wrap<S>(pub S);
impl<S: Tr> Tr for Wrap<S> { fn clear(&mut self) { self.0.clear(); } }

impl B { pub fn go(&mut self, d: &mut dyn Tr) { helper(&mut self.x, d) } }
fn helper(x: &mut u32, d: &mut dyn Tr) ensures *final(x) > 0, no_unwind { *x = 0; d.clear(); *x = 1; }
fn conv3<S: Tr + 'static>(w: &mut Wrap<S>) -> &mut dyn Tr { w }
pub fn coerce(b: &mut B, w: &mut Wrap<W<PanickingDrop>>) { let d = conv3(w); b.go(d) }
fn mk(p: PanickingDrop) -> Wrap<W<PanickingDrop>> { Wrap(W { v: Some(p) }) }
} // verus!
fn main() {
    let mut b = B::new();
    let mut w = mk(PanickingDrop(1));
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { coerce(&mut b, &mut w); }));
    println!("caught panic: {} get() = {}", r.is_err(), b.get());
    std::mem::forget(w);
}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // control
    #[test] p4_e12_param_src_adtc r#"use vstd::prelude::*;
verus! {
pub struct B { x: u32 }
impl B {
    #[verifier::type_invariant] spec fn inv(&self) -> bool { self.x > 0 }
    pub fn new() -> (b: B) { B { x: 1 } }
    pub fn get(&self) -> (r: u32) ensures r > 0, { proof { use_type_invariant(self); } self.x }
}
pub trait Tr { fn clear(&mut self) ensures no_unwind; }
pub struct W<T> { pub v: Option<T> }
impl<T> Tr for W<T> { fn clear(&mut self) { self.v = None; } }
pub struct Wrap<S>(pub S);
impl<S: Tr> Tr for Wrap<S> { fn clear(&mut self) { self.0.clear(); } }

impl B { pub fn go(&mut self, d: &mut dyn Tr) { helper(&mut self.x, d) } }
fn helper(x: &mut u32, d: &mut dyn Tr) ensures *final(x) > 0, no_unwind { *x = 0; d.clear(); *x = 1; }
fn conv3<S: Tr + 'static>(w: &mut Wrap<S>) -> &mut dyn Tr { w }
pub fn coerce(b: &mut B, w: &mut Wrap<W<u8>>) { let d = conv3(w); b.go(d) }
fn mk(p: u8) -> Wrap<W<u8>> { Wrap(W { v: Some(p) }) }
} // verus!
fn main() {
    let mut b = B::new();
    let mut w = mk(7u8);
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { coerce(&mut b, &mut w); }));
    println!("caught panic: {} get() = {}", r.is_err(), b.get());
    std::mem::forget(w);
}
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] p4_r_closure_method_g r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub fn eat_u8(d: u8) opens_invariants none no_unwind { }
pub trait Z {}
impl Z for u8 {}
pub trait Zg<A> {}
impl<A> Zg<A> for u8 {}
pub trait RunG { fn run<G: FnOnce(), T>(&self, cl: G, d: T); }
impl RunG for Holder { fn run<G: FnOnce(), T>(&self, cl: G, d: T) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(d);
            self.cell.write(Tracked(&mut g), 1u32);
        }); } }
pub trait RunH { fn run<G: FnOnce(), T>(&self, cl: G, d: T); }
impl RunH for Holder { fn run<G: FnOnce(), T>(&self, cl: G, d: T) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(cl);
            self.cell.write(Tracked(&mut g), 1u32);
        }); } }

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
    pub fn w<R: RunH, T>(r: &R, d: T) { r.run(move || { let _x = &d; }, 1u8); }
    pub fn go(&self, d: PanickingDrop) { Holder::w(self, d); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(PanickingDrop(1)) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // control
    #[test] p4_r_closure_method_gc r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub fn eat_u8(d: u8) opens_invariants none no_unwind { }
pub trait Z {}
impl Z for u8 {}
pub trait Zg<A> {}
impl<A> Zg<A> for u8 {}
pub trait RunG { fn run<G: FnOnce(), T>(&self, cl: G, d: T); }
impl RunG for Holder { fn run<G: FnOnce(), T>(&self, cl: G, d: T) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(d);
            self.cell.write(Tracked(&mut g), 1u32);
        }); } }
pub trait RunH { fn run<G: FnOnce(), T>(&self, cl: G, d: T); }
impl RunH for Holder { fn run<G: FnOnce(), T>(&self, cl: G, d: T) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(cl);
            self.cell.write(Tracked(&mut g), 1u32);
        }); } }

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
    pub fn w<R: RunH, T>(r: &R, d: T) { r.run(move || { let _x = &d; }, 1u8); }
    pub fn go(&self, d: u8) { Holder::w(self, d); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(7u8) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] p4_r_closure_method_t r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub fn eat_u8(d: u8) opens_invariants none no_unwind { }
pub trait Z {}
impl Z for u8 {}
pub trait Zg<A> {}
impl<A> Zg<A> for u8 {}
pub trait RunG { fn run<G: FnOnce(), T>(&self, cl: G, d: T); }
impl RunG for Holder { fn run<G: FnOnce(), T>(&self, cl: G, d: T) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(d);
            self.cell.write(Tracked(&mut g), 1u32);
        }); } }
pub trait RunH { fn run<G: FnOnce(), T>(&self, cl: G, d: T); }
impl RunH for Holder { fn run<G: FnOnce(), T>(&self, cl: G, d: T) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(cl);
            self.cell.write(Tracked(&mut g), 1u32);
        }); } }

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
    pub fn w<R: RunG, T>(r: &R, d: T) { r.run(|| {}, d); }
    pub fn go(&self, d: PanickingDrop) { Holder::w(self, d); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(PanickingDrop(1)) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // control
    #[test] p4_r_closure_method_tc r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub fn eat_u8(d: u8) opens_invariants none no_unwind { }
pub trait Z {}
impl Z for u8 {}
pub trait Zg<A> {}
impl<A> Zg<A> for u8 {}
pub trait RunG { fn run<G: FnOnce(), T>(&self, cl: G, d: T); }
impl RunG for Holder { fn run<G: FnOnce(), T>(&self, cl: G, d: T) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(d);
            self.cell.write(Tracked(&mut g), 1u32);
        }); } }
pub trait RunH { fn run<G: FnOnce(), T>(&self, cl: G, d: T); }
impl RunH for Holder { fn run<G: FnOnce(), T>(&self, cl: G, d: T) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(cl);
            self.cell.write(Tracked(&mut g), 1u32);
        }); } }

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
    pub fn w<R: RunG, T>(r: &R, d: T) { r.run(|| {}, d); }
    pub fn go(&self, d: u8) { Holder::w(self, d); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(7u8) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] p5_c01_const_bool r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub fn eat_u8(d: u8) opens_invariants none no_unwind { }
pub trait Z {}
impl Z for u8 {}
pub trait Zg<A> {}
impl<A> Zg<A> for u8 {}
pub trait TrI8<const C: i8> { type A; }
pub trait TrU<const C: u128> { type A; }
pub trait TrB<const C: bool> { type A; }
pub struct Q;
impl TrI8<{-1}> for Q { type A = PanickingDrop; }
impl TrI8<{-2}> for Q { type A = u8; }
impl TrU<{340282366920938463463374607431768211455u128}> for Q { type A = PanickingDrop; }
impl TrU<{340282366920938463463374607431768211454u128}> for Q { type A = u8; }
impl TrB<true> for Q { type A = PanickingDrop; }
impl TrB<false> for Q { type A = u8; }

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
    pub fn h<S: TrB<{true}>>(&self, a: S::A) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(a);
            self.cell.write(Tracked(&mut g), 1u32);
        }); }
    pub fn go(&self, d: PanickingDrop) { self.h::<Q>(d); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(PanickingDrop(1)) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] p5_c01_const_i8 r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub fn eat_u8(d: u8) opens_invariants none no_unwind { }
pub trait Z {}
impl Z for u8 {}
pub trait Zg<A> {}
impl<A> Zg<A> for u8 {}
pub trait TrI8<const C: i8> { type A; }
pub trait TrU<const C: u128> { type A; }
pub trait TrB<const C: bool> { type A; }
pub struct Q;
impl TrI8<{-1}> for Q { type A = PanickingDrop; }
impl TrI8<{-2}> for Q { type A = u8; }
impl TrU<{340282366920938463463374607431768211455u128}> for Q { type A = PanickingDrop; }
impl TrU<{340282366920938463463374607431768211454u128}> for Q { type A = u8; }
impl TrB<true> for Q { type A = PanickingDrop; }
impl TrB<false> for Q { type A = u8; }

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
    pub fn h<S: TrI8<{-1}>>(&self, a: S::A) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(a);
            self.cell.write(Tracked(&mut g), 1u32);
        }); }
    pub fn go(&self, d: PanickingDrop) { self.h::<Q>(d); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(PanickingDrop(1)) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] p5_c01_const_u128 r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub fn eat_u8(d: u8) opens_invariants none no_unwind { }
pub trait Z {}
impl Z for u8 {}
pub trait Zg<A> {}
impl<A> Zg<A> for u8 {}
pub trait TrI8<const C: i8> { type A; }
pub trait TrU<const C: u128> { type A; }
pub trait TrB<const C: bool> { type A; }
pub struct Q;
impl TrI8<{-1}> for Q { type A = PanickingDrop; }
impl TrI8<{-2}> for Q { type A = u8; }
impl TrU<{340282366920938463463374607431768211455u128}> for Q { type A = PanickingDrop; }
impl TrU<{340282366920938463463374607431768211454u128}> for Q { type A = u8; }
impl TrB<true> for Q { type A = PanickingDrop; }
impl TrB<false> for Q { type A = u8; }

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
    pub fn h<S: TrU<{340282366920938463463374607431768211455u128}>>(&self, a: S::A) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(a);
            self.cell.write(Tracked(&mut g), 1u32);
        }); }
    pub fn go(&self, d: PanickingDrop) { self.h::<Q>(d); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(PanickingDrop(1)) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // control
    #[test] p5_c01c_const_bool_ctl r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub fn eat_u8(d: u8) opens_invariants none no_unwind { }
pub trait Z {}
impl Z for u8 {}
pub trait Zg<A> {}
impl<A> Zg<A> for u8 {}
pub trait TrI8<const C: i8> { type A; }
pub trait TrU<const C: u128> { type A; }
pub trait TrB<const C: bool> { type A; }
pub struct Q;
impl TrI8<{-1}> for Q { type A = PanickingDrop; }
impl TrI8<{-2}> for Q { type A = u8; }
impl TrU<{340282366920938463463374607431768211455u128}> for Q { type A = PanickingDrop; }
impl TrU<{340282366920938463463374607431768211454u128}> for Q { type A = u8; }
impl TrB<true> for Q { type A = PanickingDrop; }
impl TrB<false> for Q { type A = u8; }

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
    pub fn h<S: TrB<{false}>>(&self, a: S::A) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(a);
            self.cell.write(Tracked(&mut g), 1u32);
        }); }
    pub fn go(&self, d: u8) { self.h::<Q>(d); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(7u8) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // control
    #[test] p5_c01c_const_i8_ctl r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub fn eat_u8(d: u8) opens_invariants none no_unwind { }
pub trait Z {}
impl Z for u8 {}
pub trait Zg<A> {}
impl<A> Zg<A> for u8 {}
pub trait TrI8<const C: i8> { type A; }
pub trait TrU<const C: u128> { type A; }
pub trait TrB<const C: bool> { type A; }
pub struct Q;
impl TrI8<{-1}> for Q { type A = PanickingDrop; }
impl TrI8<{-2}> for Q { type A = u8; }
impl TrU<{340282366920938463463374607431768211455u128}> for Q { type A = PanickingDrop; }
impl TrU<{340282366920938463463374607431768211454u128}> for Q { type A = u8; }
impl TrB<true> for Q { type A = PanickingDrop; }
impl TrB<false> for Q { type A = u8; }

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
    pub fn h<S: TrI8<{-2}>>(&self, a: S::A) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(a);
            self.cell.write(Tracked(&mut g), 1u32);
        }); }
    pub fn go(&self, d: u8) { self.h::<Q>(d); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(7u8) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // control
    #[test] p5_c01c_const_u128_ctl r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub fn eat_u8(d: u8) opens_invariants none no_unwind { }
pub trait Z {}
impl Z for u8 {}
pub trait Zg<A> {}
impl<A> Zg<A> for u8 {}
pub trait TrI8<const C: i8> { type A; }
pub trait TrU<const C: u128> { type A; }
pub trait TrB<const C: bool> { type A; }
pub struct Q;
impl TrI8<{-1}> for Q { type A = PanickingDrop; }
impl TrI8<{-2}> for Q { type A = u8; }
impl TrU<{340282366920938463463374607431768211455u128}> for Q { type A = PanickingDrop; }
impl TrU<{340282366920938463463374607431768211454u128}> for Q { type A = u8; }
impl TrB<true> for Q { type A = PanickingDrop; }
impl TrB<false> for Q { type A = u8; }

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
    pub fn h<S: TrU<{340282366920938463463374607431768211454u128}>>(&self, a: S::A) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(a);
            self.cell.write(Tracked(&mut g), 1u32);
        }); }
    pub fn go(&self, d: u8) { self.h::<Q>(d); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(7u8) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] p6_k01_closure_in_generic r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub fn eat_u8(d: u8) opens_invariants none no_unwind { }
pub trait Z {}
impl Z for u8 {}
pub trait Zg<A> {}
impl<A> Zg<A> for u8 {}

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
    pub fn h<T>(&self, t: T) { let f = || { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(t);
            self.cell.write(Tracked(&mut g), 1u32);
        }); }; f(); }
    pub fn go(&self, d: PanickingDrop) { self.h(d); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(PanickingDrop(1)) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // control
    #[test] p6_k01c_closure_in_generic_ctl r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub fn eat_u8(d: u8) opens_invariants none no_unwind { }
pub trait Z {}
impl Z for u8 {}
pub trait Zg<A> {}
impl<A> Zg<A> for u8 {}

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
    pub fn h<T>(&self, t: T) { let f = || { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(t);
            self.cell.write(Tracked(&mut g), 1u32);
        }); }; f(); }
    pub fn go(&self, d: u8) { self.h(d); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(7u8) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] p6_k02_chain_impl_generic r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub fn eat_u8(d: u8) opens_invariants none no_unwind { }
pub trait Z {}
impl Z for u8 {}
pub trait Zg<A> {}
impl<A> Zg<A> for u8 {}
pub trait Hv<U, V> { fn h<T>(&self, t: T, u: U, v: V); }
impl<U, V> Hv<U, V> for Holder { fn h<T>(&self, t: T, u: U, v: V) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(v);
            self.cell.write(Tracked(&mut g), 1u32);
        }); } }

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
    pub fn mid<A, B>(&self, a: A, b: B) { Hv::<A, B>::h::<u8>(self, 1u8, a, b); }
    pub fn go(&self, d: PanickingDrop) { self.mid(1u8, d); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(PanickingDrop(1)) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // control
    #[test] p6_k02c_chain_impl_generic_ctl r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub fn eat_u8(d: u8) opens_invariants none no_unwind { }
pub trait Z {}
impl Z for u8 {}
pub trait Zg<A> {}
impl<A> Zg<A> for u8 {}
pub trait Hv<U, V> { fn h<T>(&self, t: T, u: U, v: V); }
impl<U, V> Hv<U, V> for Holder { fn h<T>(&self, t: T, u: U, v: V) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(v);
            self.cell.write(Tracked(&mut g), 1u32);
        }); } }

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
    pub fn mid<A, B>(&self, a: A, b: B) { Hv::<A, B>::h::<u8>(self, 1u8, a, b); }
    pub fn go(&self, d: PanickingDrop) { self.mid(d, 1u8); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(PanickingDrop(1)) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] p6_k03_swapped_generics r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub fn eat_u8(d: u8) opens_invariants none no_unwind { }
pub trait Z {}
impl Z for u8 {}
pub trait Zg<A> {}
impl<A> Zg<A> for u8 {}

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
    pub fn inner<A, B>(&self, a: A, b: B) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(b);
            self.cell.write(Tracked(&mut g), 1u32);
        }); }
    pub fn outer<X, Y>(&self, x: X, y: Y) { self.inner::<Y, X>(y, x); }
    pub fn go(&self, d: PanickingDrop) { self.outer(d, 1u8); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(PanickingDrop(1)) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // control
    #[test] p6_k03c_swapped_generics_ctl r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub fn eat_u8(d: u8) opens_invariants none no_unwind { }
pub trait Z {}
impl Z for u8 {}
pub trait Zg<A> {}
impl<A> Zg<A> for u8 {}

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
    pub fn inner<A, B>(&self, a: A, b: B) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(b);
            self.cell.write(Tracked(&mut g), 1u32);
        }); }
    pub fn outer<X, Y>(&self, x: X, y: Y) { self.inner::<Y, X>(y, x); }
    pub fn go(&self, d: PanickingDrop) { self.outer(1u8, d); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(PanickingDrop(1)) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] p6_k04_proj_second_param r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub fn eat_u8(d: u8) opens_invariants none no_unwind { }
pub trait Z {}
impl Z for u8 {}
pub trait Zg<A> {}
impl<A> Zg<A> for u8 {}
pub trait Tp<X> { type A; }
pub struct Q;
impl<X> Tp<X> for Q { type A = X; }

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
    pub fn inner<S: Tp<T>, T>(&self, a: S::A) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(a);
            self.cell.write(Tracked(&mut g), 1u32);
        }); }
    pub fn mid<T>(&self, t: T) { self.inner::<Q, T>(t); }
    pub fn go(&self, d: PanickingDrop) { self.mid(d); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(PanickingDrop(1)) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] p7_b01_dyn_with_param r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub fn eat_u8(d: u8) opens_invariants none no_unwind { }
pub trait Z {}
impl Z for u8 {}
pub trait Zg<A> {}
impl<A> Zg<A> for u8 {}
pub trait Tr2<X: ?Sized> { type A; }
pub struct Q;
impl<T> Tr2<Box<dyn Zg<T>>> for Q { type A = T; }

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
    pub fn h<T, S: Tr2<Box<dyn Zg<T>>>>(&self, a: S::A) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(a);
            self.cell.write(Tracked(&mut g), 1u32);
        }); }
    pub fn go(&self, d: PanickingDrop) { self.h::<PanickingDrop, Q>(d); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(PanickingDrop(1)) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // control
    #[test] p7_b01_dyn_with_paramc r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub fn eat_u8(d: u8) opens_invariants none no_unwind { }
pub trait Z {}
impl Z for u8 {}
pub trait Zg<A> {}
impl<A> Zg<A> for u8 {}
pub trait Tr2<X: ?Sized> { type A; }
pub struct Q;
impl<T> Tr2<Box<dyn Zg<T>>> for Q { type A = T; }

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
    pub fn h<T, S: Tr2<Box<dyn Zg<T>>>>(&self, a: S::A) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(a);
            self.cell.write(Tracked(&mut g), 1u32);
        }); }
    pub fn go(&self, d: u8) { self.h::<u8, Q>(d); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(7u8) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] p7_b02_const_param_order r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub fn eat_u8(d: u8) opens_invariants none no_unwind { }
pub trait Z {}
impl Z for u8 {}
pub trait Zg<A> {}
impl<A> Zg<A> for u8 {}
pub trait Tr2<X: ?Sized> { type A; }
pub struct Q;
impl<T, const N: usize> Tr2<[T; N]> for Q { type A = T; }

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
    pub fn h<const N: usize, T, S: Tr2<[T; N]>>(&self, a: S::A) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(a);
            self.cell.write(Tracked(&mut g), 1u32);
        }); }
    pub fn go(&self, d: PanickingDrop) { self.h::<1, PanickingDrop, Q>(d); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(PanickingDrop(1)) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // control
    #[test] p7_b02_const_param_orderc r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub fn eat_u8(d: u8) opens_invariants none no_unwind { }
pub trait Z {}
impl Z for u8 {}
pub trait Zg<A> {}
impl<A> Zg<A> for u8 {}
pub trait Tr2<X: ?Sized> { type A; }
pub struct Q;
impl<T, const N: usize> Tr2<[T; N]> for Q { type A = T; }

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
    pub fn h<const N: usize, T, S: Tr2<[T; N]>>(&self, a: S::A) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(a);
            self.cell.write(Tracked(&mut g), 1u32);
        }); }
    pub fn go(&self, d: u8) { self.h::<1, u8, Q>(d); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(7u8) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] p7_b03_array_const_param r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub fn eat_u8(d: u8) opens_invariants none no_unwind { }
pub trait Z {}
impl Z for u8 {}
pub trait Zg<A> {}
impl<A> Zg<A> for u8 {}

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
    pub fn h<T, const N: usize>(&self, x: [T; N]) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(x);
            self.cell.write(Tracked(&mut g), 1u32);
        }); }
    pub fn go(&self, d: PanickingDrop) { self.h::<PanickingDrop, 1>([d]); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(PanickingDrop(1)) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // control
    #[test] p7_b03_array_const_paramc r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub fn eat_u8(d: u8) opens_invariants none no_unwind { }
pub trait Z {}
impl Z for u8 {}
pub trait Zg<A> {}
impl<A> Zg<A> for u8 {}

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
    pub fn h<T, const N: usize>(&self, x: [T; N]) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(x);
            self.cell.write(Tracked(&mut g), 1u32);
        }); }
    pub fn go(&self, d: u8) { self.h::<u8, 1>([d]); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(7u8) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] p7_b04_lifetime_dyn r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub fn eat_u8(d: u8) opens_invariants none no_unwind { }
pub trait Z {}
impl Z for u8 {}
pub trait Zg<A> {}
impl<A> Zg<A> for u8 {}
pub trait Tr2<X: ?Sized> { type A; }
pub struct Q;
pub trait Zl<'a> {}
impl<'a> Tr2<Box<dyn Zl<'a>>> for Q { type A = PanickingDrop; }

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
    pub fn h<'a, S: Tr2<Box<dyn Zl<'a>>>>(&self, a: S::A) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(a);
            self.cell.write(Tracked(&mut g), 1u32);
        }); }
    pub fn go(&self, d: PanickingDrop) { self.h::<Q>(d); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(PanickingDrop(1)) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // control
    #[test] p7_b04_lifetime_dync r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub fn eat_u8(d: u8) opens_invariants none no_unwind { }
pub trait Z {}
impl Z for u8 {}
pub trait Zg<A> {}
impl<A> Zg<A> for u8 {}
pub trait Tr2<X: ?Sized> { type A; }
pub struct Q;
pub trait Zl<'a> {}
impl<'a> Tr2<Box<dyn Zl<'a>>> for Q { type A = u8; }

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
    pub fn h<'a, S: Tr2<Box<dyn Zl<'a>>>>(&self, a: S::A) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(a);
            self.cell.write(Tracked(&mut g), 1u32);
        }); }
    pub fn go(&self, d: u8) { self.h::<Q>(d); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(7u8) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] p7_b05_box_dyn_in_adt r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub fn eat_u8(d: u8) opens_invariants none no_unwind { }
pub trait Z {}
impl Z for u8 {}
pub trait Zg<A> {}
impl<A> Zg<A> for u8 {}
pub trait Tr2<X: ?Sized> { type A; }
pub struct Q;
pub struct Wr<X: ?Sized>(pub Box<X>);
impl Tr2<Wr<dyn Z>> for Q { type A = PanickingDrop; }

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
    pub fn h<S: Tr2<Wr<dyn Z>>>(&self, a: S::A) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(a);
            self.cell.write(Tracked(&mut g), 1u32);
        }); }
    pub fn go(&self, d: PanickingDrop) { self.h::<Q>(d); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(PanickingDrop(1)) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // control
    #[test] p7_b05_box_dyn_in_adtc r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub fn eat_u8(d: u8) opens_invariants none no_unwind { }
pub trait Z {}
impl Z for u8 {}
pub trait Zg<A> {}
impl<A> Zg<A> for u8 {}
pub trait Tr2<X: ?Sized> { type A; }
pub struct Q;
pub struct Wr<X: ?Sized>(pub Box<X>);
impl Tr2<Wr<dyn Z>> for Q { type A = u8; }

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
    pub fn h<S: Tr2<Wr<dyn Z>>>(&self, a: S::A) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(a);
            self.cell.write(Tracked(&mut g), 1u32);
        }); }
    pub fn go(&self, d: u8) { self.h::<Q>(d); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(7u8) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // relies on a drop that may unwind, or on an atomic step
    #[test] q_at_array r#"use vstd::prelude::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct P;
#[verifier::external_body] pub fn mkp() -> PanickingDrop { PanickingDrop(1) }
impl InvariantPredicate<int, u8> for P { open spec fn inv(k: int, v: u8) -> bool { true } }
pub trait Z {}
pub trait Tr2<X: ?Sized> { type A; }
pub struct Q;
pub struct Holder;

impl Holder {
    pub fn h<T>(&self, Tracked(i): Tracked<&AtomicInvariant<int, u8, P>>, x: [T; 1]) { open_atomic_invariant!(i => inner => { let x = x; }); }
    pub fn go(&self, Tracked(i): Tracked<&AtomicInvariant<int, u8, P>>) { self.h(Tracked(i), [mkp()]); }
}
} // verus!
fn main() {}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop` in an atomic invariant block, but running its `Drop` impl is not one atomic step (move t")
}

test_verify_one_file! {
    // control
    #[test] q_at_arrayc r#"use vstd::prelude::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct P;
#[verifier::external_body] pub fn mkp() -> PanickingDrop { PanickingDrop(1) }
impl InvariantPredicate<int, u8> for P { open spec fn inv(k: int, v: u8) -> bool { true } }
pub trait Z {}
pub trait Tr2<X: ?Sized> { type A; }
pub struct Q;
pub struct Holder;

impl Holder {
    pub fn h<T>(&self, Tracked(i): Tracked<&AtomicInvariant<int, u8, P>>, x: [T; 1]) { open_atomic_invariant!(i => inner => { let x = x; }); }
    pub fn go(&self, Tracked(i): Tracked<&AtomicInvariant<int, u8, P>>) { self.h(Tracked(i), [7u8]); }
}
} // verus!
fn main() {}
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // relies on a drop that may unwind, or on an atomic step
    #[test] q_at_impl_trait r#"use vstd::prelude::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct P;
#[verifier::external_body] pub fn mkp() -> PanickingDrop { PanickingDrop(1) }
impl InvariantPredicate<int, u8> for P { open spec fn inv(k: int, v: u8) -> bool { true } }
pub trait Z {}
pub trait Tr2<X: ?Sized> { type A; }
pub struct Q;
pub struct Holder;

impl Holder {
    pub fn h(&self, Tracked(i): Tracked<&AtomicInvariant<int, u8, P>>, a: impl Sized, b: impl Sized) { open_atomic_invariant!(i => inner => { let x = b; }); }
    pub fn go(&self, Tracked(i): Tracked<&AtomicInvariant<int, u8, P>>) { self.h(Tracked(i), 1u8, mkp()); }
}
} // verus!
fn main() {}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop` in an atomic invariant block, but running its `Drop` impl is not one atomic step (move t")
}

test_verify_one_file! {
    // control
    #[test] q_at_impl_traitc r#"use vstd::prelude::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct P;
#[verifier::external_body] pub fn mkp() -> PanickingDrop { PanickingDrop(1) }
impl InvariantPredicate<int, u8> for P { open spec fn inv(k: int, v: u8) -> bool { true } }
pub trait Z {}
pub trait Tr2<X: ?Sized> { type A; }
pub struct Q;
pub struct Holder;

impl Holder {
    pub fn h(&self, Tracked(i): Tracked<&AtomicInvariant<int, u8, P>>, a: impl Sized, b: impl Sized) { open_atomic_invariant!(i => inner => { let x = b; }); }
    pub fn go(&self, Tracked(i): Tracked<&AtomicInvariant<int, u8, P>>) { self.h(Tracked(i), 1u8, 7u8); }
}
} // verus!
fn main() {}
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // control, but the check of the body of each function rejects the projection `S::A`
    #[test] q_at_proj_arrayc r#"use vstd::prelude::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct P;
#[verifier::external_body] pub fn mkp() -> PanickingDrop { PanickingDrop(1) }
impl InvariantPredicate<int, u8> for P { open spec fn inv(k: int, v: u8) -> bool { true } }
pub trait Z {}
pub trait Tr2<X: ?Sized> { type A; }
pub struct Q;
pub struct Holder;
impl<T> Tr2<[T; 1]> for Q { type A = T; }

impl Holder {
    pub fn h<T, S: Tr2<[T; 1]>>(&self, Tracked(i): Tracked<&AtomicInvariant<int, u8, P>>, a: S::A) { open_atomic_invariant!(i => inner => { let x = a; }); }
    pub fn go(&self, Tracked(i): Tracked<&AtomicInvariant<int, u8, P>>) { self.h::<u8, Q>(Tracked(i), 7u8); }
}
} // verus!
fn main() {}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "whose drop glue is not known here")
}

test_verify_one_file! {
    // control, but the check of the body of each function rejects the projection `S::A`
    #[test] q_at_proj_dyn_sendc r#"use vstd::prelude::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct P;
#[verifier::external_body] pub fn mkp() -> PanickingDrop { PanickingDrop(1) }
impl InvariantPredicate<int, u8> for P { open spec fn inv(k: int, v: u8) -> bool { true } }
pub trait Z {}
pub trait Tr2<X: ?Sized> { type A; }
pub struct Q;
pub struct Holder;
impl Tr2<Box<dyn Z + Send>> for Q { type A = u8; }

impl Holder {
    pub fn h<S: Tr2<Box<dyn Z + Send>>>(&self, Tracked(i): Tracked<&AtomicInvariant<int, u8, P>>, a: S::A) { open_atomic_invariant!(i => inner => { let x = a; }); }
    pub fn go(&self, Tracked(i): Tracked<&AtomicInvariant<int, u8, P>>) { self.h::<Q>(Tracked(i), 7u8); }
}
} // verus!
fn main() {}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "whose drop glue is not known here")
}

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] r6_e01_supertrait_generic_args r#"use vstd::prelude::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct B { x: u32 }
impl B {
    #[verifier::type_invariant] spec fn inv(&self) -> bool { self.x > 0 }
    pub fn new() -> (b: B) { B { x: 1 } }
    pub fn get(&self) -> (r: u32) ensures r > 0, { proof { use_type_invariant(self); } self.x }
}
pub trait Sup<X> { fn clear(&mut self) ensures no_unwind; }
pub trait Tr: Sup<u8> { }
pub struct W<T> { pub v: Option<T> }
impl<T> Sup<u8> for W<T> { fn clear(&mut self) { self.v = None; } }
impl<T> Tr for W<T> { }
impl B { pub fn go(&mut self, d: &mut dyn Tr) { helper(&mut self.x, d) } }
fn helper(x: &mut u32, d: &mut dyn Tr) ensures *final(x) > 0, no_unwind { *x = 0; d.clear(); *x = 1; }
pub fn coerce(b: &mut B, w: &mut W<PanickingDrop>) { b.go(w) }
fn mk(p: PanickingDrop) -> W<PanickingDrop> { W { v: Some(p) } }
} // verus!
fn main() {
    let mut b = B::new();
    let mut w = mk(PanickingDrop(1));
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { coerce(&mut b, &mut w); }));
    println!("caught panic: {} get() = {}", r.is_err(), b.get());
    std::mem::forget(w);
}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] r6_n01_dyn_arg r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub trait Z {}
pub trait Tr2<X> { type A; }
pub struct Q; pub struct Q8;
impl Tr2<Box<dyn Z>> for Q { type A = PanickingDrop; }
impl Tr2<Box<dyn Z>> for Q8 { type A = u8; }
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
    pub fn h<S: Tr2<Box<dyn Z>>>(&self, d: S::A) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(d);
            self.cell.write(Tracked(&mut g), 1u32);
        }); }
    pub fn go(&self, d: PanickingDrop) { self.h::<Q>(d); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(PanickingDrop(1)) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // control
    #[test] r6_n01_dyn_argc r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub trait Z {}
pub trait Tr2<X> { type A; }
pub struct Q; pub struct Q8;
impl Tr2<Box<dyn Z>> for Q { type A = PanickingDrop; }
impl Tr2<Box<dyn Z>> for Q8 { type A = u8; }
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
    pub fn h<S: Tr2<Box<dyn Z>>>(&self, d: S::A) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(d);
            self.cell.write(Tracked(&mut g), 1u32);
        }); }
    pub fn gc(&self, d: u8) { self.h::<Q8>(d); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.gc(1) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] r6_n02_dyn_generic_arg r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub trait Z {}
pub trait Zg<X> {}
pub trait Tr2<X> { type A; }
pub struct Q; pub struct Q8;
impl Tr2<Box<dyn Zg<u8>>> for Q { type A = PanickingDrop; }
impl Tr2<Box<dyn Zg<u8>>> for Q8 { type A = u8; }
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
    pub fn h<S: Tr2<Box<dyn Zg<u8>>>>(&self, d: S::A) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(d);
            self.cell.write(Tracked(&mut g), 1u32);
        }); }
    pub fn go(&self, d: PanickingDrop) { self.h::<Q>(d); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(PanickingDrop(1)) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // control
    #[test] r6_n02_dyn_generic_argc r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub trait Z {}
pub trait Zg<X> {}
pub trait Tr2<X> { type A; }
pub struct Q; pub struct Q8;
impl Tr2<Box<dyn Zg<u8>>> for Q { type A = PanickingDrop; }
impl Tr2<Box<dyn Zg<u8>>> for Q8 { type A = u8; }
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
    pub fn h<S: Tr2<Box<dyn Zg<u8>>>>(&self, d: S::A) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(d);
            self.cell.write(Tracked(&mut g), 1u32);
        }); }
    pub fn gc(&self, d: u8) { self.h::<Q8>(d); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.gc(1) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] r6_n03_const_values r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub trait Z {}
pub trait Tr2<const B: bool, const C: u8> { type A; }
pub struct Q; pub struct Q8;
impl Tr2<true, 7> for Q { type A = PanickingDrop; }
impl Tr2<true, 7> for Q8 { type A = u8; }
impl Tr2<false, 7> for Q8 { type A = PanickingDrop; }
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
    pub fn h<S: Tr2<true, 7>>(&self, d: S::A) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(d);
            self.cell.write(Tracked(&mut g), 1u32);
        }); }
    pub fn go(&self, d: PanickingDrop) { self.h::<Q>(d); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(PanickingDrop(1)) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // control
    #[test] r6_n03_const_valuesc r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub trait Z {}
pub trait Tr2<const B: bool, const C: u8> { type A; }
pub struct Q; pub struct Q8;
impl Tr2<true, 7> for Q { type A = PanickingDrop; }
impl Tr2<true, 7> for Q8 { type A = u8; }
impl Tr2<false, 7> for Q8 { type A = PanickingDrop; }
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
    pub fn h<S: Tr2<true, 7>>(&self, d: S::A) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(d);
            self.cell.write(Tracked(&mut g), 1u32);
        }); }
    pub fn gc(&self, d: u8) { self.h::<Q8>(d); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.gc(1) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] r6_n04_array_param r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub trait Z {}
pub trait Tr2<X> { type A; }
pub struct Q; pub struct Q8;
impl Tr2<[u8; 4]> for Q { type A = PanickingDrop; }
impl Tr2<[u8; 4]> for Q8 { type A = u8; }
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
    pub fn h<const N: usize, S: Tr2<[u8; N]>>(&self, d: S::A) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(d);
            self.cell.write(Tracked(&mut g), 1u32);
        }); }
    pub fn go(&self, d: PanickingDrop) { self.h::<4, Q>(d); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(PanickingDrop(1)) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // control
    #[test] r6_n04_array_paramc r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub trait Z {}
pub trait Tr2<X> { type A; }
pub struct Q; pub struct Q8;
impl Tr2<[u8; 4]> for Q { type A = PanickingDrop; }
impl Tr2<[u8; 4]> for Q8 { type A = u8; }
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
    pub fn h<const N: usize, S: Tr2<[u8; N]>>(&self, d: S::A) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(d);
            self.cell.write(Tracked(&mut g), 1u32);
        }); }
    pub fn gc(&self, d: u8) { self.h::<4, Q8>(d); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.gc(1) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] r6_n06_method_array r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub trait Z {}
pub trait Run<X> { fn run<T>(&self, d: T); }
impl Run<[u8; 2]> for Holder { fn run<T>(&self, d: T) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(d);
            self.cell.write(Tracked(&mut g), 1u32);
        }); } }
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
    pub fn w<R: Run<[u8; 2]>, T>(r: &R, d: T) { r.run(d) }
    pub fn go(&self, d: PanickingDrop) { Holder::w(self, d); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(PanickingDrop(1)) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // control
    #[test] r6_n06_method_arrayc r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub trait Z {}
pub trait Run<X> { fn run<T>(&self, d: T); }
impl Run<[u8; 2]> for Holder { fn run<T>(&self, d: T) { proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(d);
            self.cell.write(Tracked(&mut g), 1u32);
        }); } }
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
    pub fn w<R: Run<[u8; 2]>, T>(r: &R, d: T) { r.run(d) }
    pub fn gc(&self, d: u8) { Holder::w(self, d); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.gc(1) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] r6_n07_impl_trait_in_generic_impl r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub trait Z {}
pub struct W<T>(pub u8, pub Option<T>);
impl<T> W<T> {
    pub fn h(&self, hd: &Holder, a: impl Sized, b: impl Sized) { proof { use_type_invariant(hd); }
        open_local_invariant!(hd.inv.borrow() => g => {
            hd.cell.write(Tracked(&mut g), 0u32);
            eat(b);
            hd.cell.write(Tracked(&mut g), 1u32);
        }); }
}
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
    pub fn go(&self, d: PanickingDrop) { W::<u8>(0, None).h(self, 1u8, d); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(PanickingDrop(1)) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // control
    #[test] r6_n07_impl_trait_in_generic_implc r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
pub fn eat<T>(d: T) opens_invariants none no_unwind { }
pub trait Z {}
pub struct W<T>(pub u8, pub Option<T>);
impl<T> W<T> {
    pub fn h(&self, hd: &Holder, a: impl Sized, b: impl Sized) { proof { use_type_invariant(hd); }
        open_local_invariant!(hd.inv.borrow() => g => {
            hd.cell.write(Tracked(&mut g), 0u32);
            eat(b);
            hd.cell.write(Tracked(&mut g), 1u32);
        }); }
}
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
    pub fn gc(&self, d: u8) { W::<u8>(0, None).h(self, d, 1u8); }
}
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.gc(1) }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] r7_dp_id r#"use vstd::prelude::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct B { x: u32 }
impl B {
    #[verifier::type_invariant] spec fn inv(&self) -> bool { self.x > 0 }
    pub fn new() -> (b: B) { B { x: 1 } }
    pub fn get(&self) -> (r: u32) ensures r > 0, { proof { use_type_invariant(self); } self.x }
    pub fn go<S: Tr>(&mut self, d: &mut S) opens_invariants none no_unwind { helper(&mut self.x, d) }
}
pub trait Tr { fn clear(&mut self) opens_invariants none no_unwind; }
pub struct W<T> { pub v: Option<T> }
impl<T> Tr for W<T> { fn clear(&mut self) { self.v = None; } }
fn helper<S: Tr>(x: &mut u32, d: &mut S) ensures *final(x) > 0, opens_invariants none, no_unwind { *x = 0; d.clear(); *x = 1; }
// the struct's parameters are (A, S); the impl's are (X, Y) = (S, A)
pub struct P<'a, A, S: Tr> { b: &'a mut B, a: Option<A>, s: S }
impl<'a, X, Y: Tr> Drop for P<'a, X, Y> {
    fn drop(&mut self) opens_invariants none no_unwind { self.b.go(&mut self.s) }
}
pub fn go(b: &mut B, w: W<PanickingDrop>) { let p: P<u8, W<PanickingDrop>> = P { b, a: None, s: w }; }
} // verus!
fn main() {
    let mut b = B::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { go(&mut b, W { v: Some(PanickingDrop(1)) }); }));
    println!("caught panic: {} get() = {}", r.is_err(), b.get());
}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // control
    #[test] r7_dp_idc r#"use vstd::prelude::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct B { x: u32 }
impl B {
    #[verifier::type_invariant] spec fn inv(&self) -> bool { self.x > 0 }
    pub fn new() -> (b: B) { B { x: 1 } }
    pub fn get(&self) -> (r: u32) ensures r > 0, { proof { use_type_invariant(self); } self.x }
    pub fn go<S: Tr>(&mut self, d: &mut S) opens_invariants none no_unwind { helper(&mut self.x, d) }
}
pub trait Tr { fn clear(&mut self) opens_invariants none no_unwind; }
pub struct W<T> { pub v: Option<T> }
impl<T> Tr for W<T> { fn clear(&mut self) { self.v = None; } }
fn helper<S: Tr>(x: &mut u32, d: &mut S) ensures *final(x) > 0, opens_invariants none, no_unwind { *x = 0; d.clear(); *x = 1; }
// the struct's parameters are (A, S); the impl's are (X, Y) = (S, A)
pub struct P<'a, A, S: Tr> { b: &'a mut B, a: Option<A>, s: S }
impl<'a, X, Y: Tr> Drop for P<'a, X, Y> {
    fn drop(&mut self) opens_invariants none no_unwind { self.b.go(&mut self.s) }
}
pub fn go(b: &mut B, pd: PanickingDrop) { let p: P<PanickingDrop, W<u8>> = P { b, a: Some(pd), s: W { v: Some(7u8) } }; }
} // verus!
fn main() {
    let mut b = B::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { go(&mut b, PanickingDrop(1)); }));
    println!("caught panic: {} get() = {}", r.is_err(), b.get());
}
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] r7_dp_perm r#"use vstd::prelude::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct B { x: u32 }
impl B {
    #[verifier::type_invariant] spec fn inv(&self) -> bool { self.x > 0 }
    pub fn new() -> (b: B) { B { x: 1 } }
    pub fn get(&self) -> (r: u32) ensures r > 0, { proof { use_type_invariant(self); } self.x }
    pub fn go<S: Tr>(&mut self, d: &mut S) opens_invariants none no_unwind { helper(&mut self.x, d) }
}
pub trait Tr { fn clear(&mut self) opens_invariants none no_unwind; }
pub struct W<T> { pub v: Option<T> }
impl<T> Tr for W<T> { fn clear(&mut self) { self.v = None; } }
fn helper<S: Tr>(x: &mut u32, d: &mut S) ensures *final(x) > 0, opens_invariants none, no_unwind { *x = 0; d.clear(); *x = 1; }
// the struct's parameters are (A, S); the impl's are (X, Y) = (S, A)
pub struct P<'a, A, S: Tr> { b: &'a mut B, a: Option<A>, s: S }
impl<'a, X: Tr, Y> Drop for P<'a, Y, X> {
    fn drop(&mut self) opens_invariants none no_unwind { self.b.go(&mut self.s) }
}
pub fn go(b: &mut B, w: W<PanickingDrop>) { let p: P<u8, W<PanickingDrop>> = P { b, a: None, s: w }; }
} // verus!
fn main() {
    let mut b = B::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { go(&mut b, W { v: Some(PanickingDrop(1)) }); }));
    println!("caught panic: {} get() = {}", r.is_err(), b.get());
}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // control
    #[test] r7_dp_permc r#"use vstd::prelude::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct B { x: u32 }
impl B {
    #[verifier::type_invariant] spec fn inv(&self) -> bool { self.x > 0 }
    pub fn new() -> (b: B) { B { x: 1 } }
    pub fn get(&self) -> (r: u32) ensures r > 0, { proof { use_type_invariant(self); } self.x }
    pub fn go<S: Tr>(&mut self, d: &mut S) opens_invariants none no_unwind { helper(&mut self.x, d) }
}
pub trait Tr { fn clear(&mut self) opens_invariants none no_unwind; }
pub struct W<T> { pub v: Option<T> }
impl<T> Tr for W<T> { fn clear(&mut self) { self.v = None; } }
fn helper<S: Tr>(x: &mut u32, d: &mut S) ensures *final(x) > 0, opens_invariants none, no_unwind { *x = 0; d.clear(); *x = 1; }
// the struct's parameters are (A, S); the impl's are (X, Y) = (S, A)
pub struct P<'a, A, S: Tr> { b: &'a mut B, a: Option<A>, s: S }
impl<'a, X: Tr, Y> Drop for P<'a, Y, X> {
    fn drop(&mut self) opens_invariants none no_unwind { self.b.go(&mut self.s) }
}
pub fn go(b: &mut B, pd: PanickingDrop) { let p: P<PanickingDrop, W<u8>> = P { b, a: Some(pd), s: W { v: Some(7u8) } }; }
} // verus!
fn main() {
    let mut b = B::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { go(&mut b, PanickingDrop(1)); }));
    println!("caught panic: {} get() = {}", r.is_err(), b.get());
}
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // breaks the invariant without the check
    #[test] r7_nd_call r#"use vstd::prelude::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct B { x: u32 }
impl B {
    #[verifier::type_invariant] spec fn inv(&self) -> bool { self.x > 0 }
    pub fn new() -> (b: B) { B { x: 1 } }
    pub fn get(&self) -> (r: u32) ensures r > 0, { proof { use_type_invariant(self); } self.x }
    pub fn go<S: Tr>(&mut self, d: &mut S) opens_invariants none no_unwind { helper(&mut self.x, d) }
}
pub trait Tr { fn clear(&mut self) opens_invariants none no_unwind; }
pub struct W<T> { pub v: Option<T> }
impl<T> Tr for W<T> { fn clear(&mut self) { self.v = None; } }
fn helper<S: Tr>(x: &mut u32, d: &mut S) ensures *final(x) > 0, opens_invariants none, no_unwind { *x = 0; d.clear(); *x = 1; }
// the struct's parameters are (A, S); the impl's are (X, Y) = (S, A)

pub fn go(b: &mut B, w: W<PanickingDrop>) { let mut w = w; b.go(&mut w); }
} // verus!
fn main() {
    let mut b = B::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { go(&mut b, W { v: Some(PanickingDrop(1)) }); }));
    println!("caught panic: {} get() = {}", r.is_err(), b.get());
}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // breaks the invariant without the check: the exec variable `p` that the erased `atomically` body names by value is dropped at the end of the compiled function
    #[test] atomically_moves_exec_var r#"use vstd::atomic::*;
use vstd::invariant::*;
use vstd::prelude::*;
use vstd::cell::pcell::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
fn reset(var: &PAtomicU64)
    atomically (atomic_update) {
        (perm: PermissionU64) -> (commit: Commit<PermissionU64>),
        requires perm@.patomic == var.id(),
        ensures commit@@.patomic == perm@.patomic, commit@@.value == 0,
        outer_mask none, inner_mask none,
    }
    opens_invariants none no_unwind
{
    try_open_atomic_update!(atomic_update, mut perm => {
        var.store(Tracked(&mut perm), 0);
        Tracked(Commit(perm))
    });
}
// no_unwind: the drop of `p` happens at the end of the compiled function (the atomically body is erased)
fn client(var: &PAtomicU64, Tracked(perm): Tracked<PermissionU64>, p: PanickingDrop)
    requires perm@.patomic == var.id(), opens_invariants none no_unwind
{
    let tracked mut perm = perm;
    reset(var) atomically |update| {
        perm = Commit::get(update(perm));
        let _q = p;
    };
}
pub fn pair() -> (r: (PAtomicU64, Tracked<PermissionU64>)) ensures r.1@@.patomic == r.0.id() { let (v, Tracked(p)) = PAtomicU64::new(3); (v, Tracked(p)) }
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
    pub fn go(&self, var: &PAtomicU64, Tracked(perm): Tracked<PermissionU64>) requires perm@.patomic == var.id() {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            client(var, Tracked(perm), mkp());
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
}
} // verus!
fn main() {
    let h = Holder::new();
    let (var, perm) = pair();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(&var, perm); }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "the value is moved into the body of an `atomically` block")
}

test_verify_one_file! {
    // as above, the move is in a nested block of the body
    #[test] atomically_moves_exec_var_in_branch r#"use vstd::atomic::*;
use vstd::invariant::*;
use vstd::prelude::*;
use vstd::cell::pcell::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
fn reset(var: &PAtomicU64)
    atomically (atomic_update) {
        (perm: PermissionU64) -> (commit: Commit<PermissionU64>),
        requires perm@.patomic == var.id(),
        ensures commit@@.patomic == perm@.patomic, commit@@.value == 0,
        outer_mask none, inner_mask none,
    }
    opens_invariants none no_unwind
{
    try_open_atomic_update!(atomic_update, mut perm => {
        var.store(Tracked(&mut perm), 0);
        Tracked(Commit(perm))
    });
}
// no_unwind: the drop of `p` happens at the end of the compiled function (the atomically body is erased)
fn client(var: &PAtomicU64, Tracked(perm): Tracked<PermissionU64>, p: PanickingDrop)
    requires perm@.patomic == var.id(), opens_invariants none no_unwind
{
    let tracked mut perm = perm;
    
    reset(var) atomically |update| {
        perm = Commit::get(update(perm));
        if true { let _q = p; }
    };
}
pub fn pair() -> (r: (PAtomicU64, Tracked<PermissionU64>)) ensures r.1@@.patomic == r.0.id() { let (v, Tracked(p)) = PAtomicU64::new(3); (v, Tracked(p)) }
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
    pub fn go(&self, var: &PAtomicU64, Tracked(perm): Tracked<PermissionU64>) requires perm@.patomic == var.id() {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            client(var, Tracked(perm), mkp());
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
}
} // verus!
fn main() {
    let h = Holder::new();
    let (var, perm) = pair();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(&var, perm); }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "the value is moved into the body of an `atomically` block")
}

test_verify_one_file! {
    // as above, the body moves one field of a tuple
    #[test] atomically_moves_field r#"use vstd::atomic::*;
use vstd::invariant::*;
use vstd::prelude::*;
use vstd::cell::pcell::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
fn reset(var: &PAtomicU64)
    atomically (atomic_update) {
        (perm: PermissionU64) -> (commit: Commit<PermissionU64>),
        requires perm@.patomic == var.id(),
        ensures commit@@.patomic == perm@.patomic, commit@@.value == 0,
        outer_mask none, inner_mask none,
    }
    opens_invariants none no_unwind
{
    try_open_atomic_update!(atomic_update, mut perm => {
        var.store(Tracked(&mut perm), 0);
        Tracked(Commit(perm))
    });
}
// no_unwind: the drop of `p` happens at the end of the compiled function (the atomically body is erased)
fn client(var: &PAtomicU64, Tracked(perm): Tracked<PermissionU64>, p: (PanickingDrop, u32))
    requires perm@.patomic == var.id(), opens_invariants none no_unwind
{
    let tracked mut perm = perm;
    
    reset(var) atomically |update| {
        perm = Commit::get(update(perm));
        let _q = p.0;
    };
}
pub fn pair() -> (r: (PAtomicU64, Tracked<PermissionU64>)) ensures r.1@@.patomic == r.0.id() { let (v, Tracked(p)) = PAtomicU64::new(3); (v, Tracked(p)) }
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
    pub fn go(&self, var: &PAtomicU64, Tracked(perm): Tracked<PermissionU64>) requires perm@.patomic == var.id() {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            client(var, Tracked(perm), (mkp(), 1u32));
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
}
} // verus!
fn main() {
    let h = Holder::new();
    let (var, perm) = pair();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(&var, perm); }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "the value is moved into the body of an `atomically` block")
}

test_verify_one_file! {
    // as above, a `Vec` of values that have an unverified `Drop`
    #[test] atomically_moves_vec r#"use vstd::atomic::*;
use vstd::invariant::*;
use vstd::prelude::*;
use vstd::cell::pcell::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
fn reset(var: &PAtomicU64)
    atomically (atomic_update) {
        (perm: PermissionU64) -> (commit: Commit<PermissionU64>),
        requires perm@.patomic == var.id(),
        ensures commit@@.patomic == perm@.patomic, commit@@.value == 0,
        outer_mask none, inner_mask none,
    }
    opens_invariants none no_unwind
{
    try_open_atomic_update!(atomic_update, mut perm => {
        var.store(Tracked(&mut perm), 0);
        Tracked(Commit(perm))
    });
}
// no_unwind: the drop of `p` happens at the end of the compiled function (the atomically body is erased)
fn client(var: &PAtomicU64, Tracked(perm): Tracked<PermissionU64>, p: Vec<PanickingDrop>)
    requires perm@.patomic == var.id(), opens_invariants none no_unwind
{
    let tracked mut perm = perm;
    
    reset(var) atomically |update| {
        perm = Commit::get(update(perm));
        let _q = p;
    };
}
pub fn pair() -> (r: (PAtomicU64, Tracked<PermissionU64>)) ensures r.1@@.patomic == r.0.id() { let (v, Tracked(p)) = PAtomicU64::new(3); (v, Tracked(p)) }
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
    pub fn go(&self, var: &PAtomicU64, Tracked(perm): Tracked<PermissionU64>) requires perm@.patomic == var.id() {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            client(var, Tracked(perm), vec![mkp()]);
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
}
} // verus!
fn main() {
    let h = Holder::new();
    let (var, perm) = pair();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(&var, perm); }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "the value is moved into the body of an `atomically` block")
}

test_verify_one_file! {
    // as above, an `Option`
    #[test] atomically_moves_option r#"use vstd::atomic::*;
use vstd::invariant::*;
use vstd::prelude::*;
use vstd::cell::pcell::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
fn reset(var: &PAtomicU64)
    atomically (atomic_update) {
        (perm: PermissionU64) -> (commit: Commit<PermissionU64>),
        requires perm@.patomic == var.id(),
        ensures commit@@.patomic == perm@.patomic, commit@@.value == 0,
        outer_mask none, inner_mask none,
    }
    opens_invariants none no_unwind
{
    try_open_atomic_update!(atomic_update, mut perm => {
        var.store(Tracked(&mut perm), 0);
        Tracked(Commit(perm))
    });
}
// no_unwind: the drop of `p` happens at the end of the compiled function (the atomically body is erased)
fn client(var: &PAtomicU64, Tracked(perm): Tracked<PermissionU64>, p: Option<PanickingDrop>)
    requires perm@.patomic == var.id(), opens_invariants none no_unwind
{
    let tracked mut perm = perm;
    
    reset(var) atomically |update| {
        perm = Commit::get(update(perm));
        let _q = p;
    };
}
pub fn pair() -> (r: (PAtomicU64, Tracked<PermissionU64>)) ensures r.1@@.patomic == r.0.id() { let (v, Tracked(p)) = PAtomicU64::new(3); (v, Tracked(p)) }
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
    pub fn go(&self, var: &PAtomicU64, Tracked(perm): Tracked<PermissionU64>) requires perm@.patomic == var.id() {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            client(var, Tracked(perm), Some(mkp()));
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
}
} // verus!
fn main() {
    let h = Holder::new();
    let (var, perm) = pair();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(&var, perm); }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "the value is moved into the body of an `atomically` block")
}

test_verify_one_file! {
    // control: the body only borrows the variable (a reference is not a move)
    #[test] atomically_borrows_exec_var r#"use vstd::atomic::*;
use vstd::invariant::*;
use vstd::prelude::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
fn reset(var: &PAtomicU64)
    atomically (atomic_update) {
        (perm: PermissionU64) -> (commit: Commit<PermissionU64>),
        requires perm@.patomic == var.id(),
        ensures commit@@.patomic == perm@.patomic, commit@@.value == 0,
        outer_mask any, inner_mask none,
    }
{
    try_open_atomic_update!(atomic_update, mut perm => {
        var.store(Tracked(&mut perm), 0);
        Tracked(Commit(perm))
    });
}
fn client(p: PanickingDrop) {
    let (var, Tracked(mut perm)) = PAtomicU64::new(3);
    reset(&var) atomically |update| {
        perm = Commit::get(update(perm));
        let _q = &p;
    };
}
fn main_() { client(mkp()); }
} // verus!
fn main() {}
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // control: the body names no exec variable
    #[test] atomically_names_no_exec_var r#"use vstd::atomic::*;
use vstd::invariant::*;
use vstd::prelude::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
fn reset(var: &PAtomicU64)
    atomically (atomic_update) {
        (perm: PermissionU64) -> (commit: Commit<PermissionU64>),
        requires perm@.patomic == var.id(),
        ensures commit@@.patomic == perm@.patomic, commit@@.value == 0,
        outer_mask any, inner_mask none,
    }
{
    try_open_atomic_update!(atomic_update, mut perm => {
        var.store(Tracked(&mut perm), 0);
        Tracked(Commit(perm))
    });
}
fn client(p: PanickingDrop) {
    let (var, Tracked(mut perm)) = PAtomicU64::new(3);
    reset(&var) atomically |update| {
        perm = Commit::get(update(perm));
        
    };
}
fn main_() { client(mkp()); }
} // verus!
fn main() {}
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // control: a value that is `Copy` has no drop
    #[test] atomically_moves_copy_value r#"use vstd::atomic::*;
use vstd::invariant::*;
use vstd::prelude::*;
use vstd::cell::pcell::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
fn reset(var: &PAtomicU64)
    atomically (atomic_update) {
        (perm: PermissionU64) -> (commit: Commit<PermissionU64>),
        requires perm@.patomic == var.id(),
        ensures commit@@.patomic == perm@.patomic, commit@@.value == 0,
        outer_mask none, inner_mask none,
    }
    opens_invariants none no_unwind
{
    try_open_atomic_update!(atomic_update, mut perm => {
        var.store(Tracked(&mut perm), 0);
        Tracked(Commit(perm))
    });
}
// no_unwind: the drop of `p` happens at the end of the compiled function (the atomically body is erased)
fn client(var: &PAtomicU64, Tracked(perm): Tracked<PermissionU64>, p: u32)
    requires perm@.patomic == var.id(), opens_invariants none no_unwind
{
    let tracked mut perm = perm;
    
    reset(var) atomically |update| {
        perm = Commit::get(update(perm));
        let _q = p;
    };
}
pub fn pair() -> (r: (PAtomicU64, Tracked<PermissionU64>)) ensures r.1@@.patomic == r.0.id() { let (v, Tracked(p)) = PAtomicU64::new(3); (v, Tracked(p)) }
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
    pub fn go(&self, var: &PAtomicU64, Tracked(perm): Tracked<PermissionU64>) requires perm@.patomic == var.id() {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            client(var, Tracked(perm), 7u32);
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
}
} // verus!
fn main() {
    let h = Holder::new();
    let (var, perm) = pair();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { h.go(&var, perm); }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // a non-generic trusted callee with only `u32` in its signature keeps its `no_unwind` claim: `println!` in it
    #[test] nongeneric_trusted_println r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }

verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
#[verifier::external_body] pub fn mkq() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(0) }
#[verifier::external_body] pub fn f(n: u32) opens_invariants none no_unwind { println!("{}", n); }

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
            f(5u32);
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
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // as above, `format!`
    #[test] nongeneric_trusted_format r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }

verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
#[verifier::external_body] pub fn mkq() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(0) }
#[verifier::external_body] pub fn f(n: u32) opens_invariants none no_unwind { let s = format!("{}-{}", n, n); let _l = s.len(); }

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
            f(5u32);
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
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // as above, a `HashMap`
    #[test] nongeneric_trusted_hashmap r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }

verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
#[verifier::external_body] pub fn mkq() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(0) }
#[verifier::external_body] pub fn f(n: u32) opens_invariants none no_unwind { let mut m = std::collections::HashMap::new(); m.insert(n, n); let _ = m.get(&n); }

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
            f(5u32);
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
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // as above, a `Box<dyn Display>`
    #[test] nongeneric_trusted_box_dyn_display r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }

verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
#[verifier::external_body] pub fn mkq() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(0) }
#[verifier::external_body] pub fn f(n: u32) opens_invariants none no_unwind { let b: Box<dyn std::fmt::Display> = Box::new(n); let _s = b.to_string(); }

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
            f(5u32);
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
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // as above, `catch_unwind`
    #[test] nongeneric_trusted_catch_unwind r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }

verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
#[verifier::external_body] pub fn mkq() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(0) }
#[verifier::external_body] pub fn f(n: u32) opens_invariants none no_unwind { let _ = std::panic::catch_unwind(|| { }); }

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
            f(5u32);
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
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // as above, `thread::spawn`
    #[test] nongeneric_trusted_thread_spawn r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }

verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
#[verifier::external_body] pub fn mkq() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(0) }
#[verifier::external_body] pub fn f(n: u32) opens_invariants none no_unwind { let h = std::thread::spawn(move || n + 1); let _ = h.join(); }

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
            f(5u32);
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
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // as above: a value that the callee makes itself is what its `no_unwind` claim is about
    #[test] nongeneric_trusted_own_value r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }

verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
#[verifier::external_body] pub fn mkq() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(0) }
#[verifier::external_body] pub fn f(n: u32) opens_invariants none no_unwind { let _x = PanickingDrop(0); let _y = n; }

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
            f(5u32);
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
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // as above, the callee gets a `&mut Vec<u32>`
    #[test] nongeneric_trusted_mut_vec_u32 r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }

verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
#[verifier::external_body] pub fn mkq() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(0) }
#[verifier::external_body] pub fn f(v: &mut Vec<u32>) opens_invariants none no_unwind { v.clear(); v.push(1); }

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
        let mut v = Vec::new(); v.push(3u32);
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            f(&mut v);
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
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // a generic claimed callee is read at every call, also with `u32`: its body calls `println!`, whose std code cannot be followed (stated cost)
    #[test] generic_trusted_u32_instance r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }

verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
#[verifier::external_body] pub fn mkq() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(0) }
#[verifier::external_body] pub fn f<T>(t: T) opens_invariants none no_unwind { println!("x"); let m: std::collections::HashMap<u32,u32> = std::collections::HashMap::new(); drop(m); }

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
            f(5u32);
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
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "is not available")
}

test_verify_one_file! {
    // breaks the invariant without the check: a non-generic trusted callee that is given a value that has an unverified `Drop`
    #[test] trusted_param_with_unverified_drop r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }

verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
#[verifier::external_body] pub fn mkq() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(0) }
#[verifier::external_body] pub fn f(p: PanickingDrop) opens_invariants none no_unwind { }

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
            f(mkp());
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
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this calls `f`, which may drop a `PanickingDrop`")
}

test_verify_one_file! {
    // breaks the invariant without the check: the callee gets a `&mut Vec<PanickingDrop>`
    #[test] trusted_mut_vec_with_unverified_drop r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }

verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
#[verifier::external_body] pub fn mkq() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(0) }
#[verifier::external_body] pub fn f(v: &mut Vec<PanickingDrop>) opens_invariants none no_unwind { v.clear(); }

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
        let mut v = Vec::new(); v.push(mkp());
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            f(&mut v);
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
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this calls `f`, which may drop a `PanickingDrop`")
}

test_verify_one_file! {
    // breaks the invariant without the check: the callee gets a `&mut dyn Tr`
    #[test] trusted_mut_dyn r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }

verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
#[verifier::external_body] pub fn mkq() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(0) }
pub trait Tr { fn clear(&mut self) opens_invariants none no_unwind; }
pub struct W { pub v: Option<PanickingDrop> }
impl Tr for W { #[verifier::external_body] fn clear(&mut self) { self.v = None; } }
#[verifier::external_body] pub fn f(d: &mut dyn Tr) opens_invariants none no_unwind { d.clear(); }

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
        let mut w = W { v: Some(mkp()) };
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            f(&mut w);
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
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this calls `f`, which may drop a `PanickingDrop`")
}

test_verify_one_file! {
    // breaks the invariant without the check: the callee gets a struct that holds such a value
    #[test] trusted_struct_with_unverified_drop r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }

verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
#[verifier::external_body] pub fn mkq() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(0) }
pub struct S { pub p: PanickingDrop }
#[verifier::external_body] pub fn f(s: S) opens_invariants none no_unwind { }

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
            f(S { p: mkp() });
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
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this calls `f`, which may drop a `PanickingDrop`")
}

test_verify_one_file! {
    // breaks the invariant without the check: a generic trusted callee instantiated with such a type
    #[test] trusted_generic_param r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }

verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
pub struct Pred;
impl InvariantPredicate<vstd::cell::CellId, PointsTo<u32>> for Pred {
    closed spec fn inv(k: vstd::cell::CellId, v: PointsTo<u32>) -> bool { v.id() == k && *v.value() > 0 }
}
pub struct Holder { cell: PCell<u32>, inv: Tracked<LocalInvariant<vstd::cell::CellId, PointsTo<u32>, Pred>> }
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
#[verifier::external_body] pub fn mkq() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(0) }
#[verifier::external_body] pub fn f<T>(t: T) opens_invariants none no_unwind { }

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
            f(mkp());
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
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this calls `f`, which may drop a `PanickingDrop`")
}

test_verify_one_file! {
    // an `external_body` impl method of a trait method without `no_unwind` drops a value with an unverified `Drop` impl; a `dyn` call from a `no_unwind` function in an invariant block reaches it. Without the check the invariant stays broken
    #[test] dyn_impl_external_body_without_claim r#"use vstd::prelude::*;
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
pub struct W(pub u8);
impl Tr2 for W { #[verifier::external_body] fn m(&self) { let _x = Pd(1); } }
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { let d = W(0); h.call(&d); }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this calls `at2`, which may drop a `Pd`")
}

test_verify_one_file! {
    // control: the trait method is `no_unwind`, so the claim of the impl method is the stated trust (it is the author's claim; the drop in the body is not read)
    #[test] dyn_impl_external_body_with_claim r#"use vstd::prelude::*;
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
pub struct W(pub u8);
impl Tr2 for W { #[verifier::external_body] fn m(&self) { let _x = Pd(1); } }
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { let d = W(0); h.call(&d); }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // control: the trait method is `no_unwind` and the impl method is verified, with no drop in its body
    #[test] dyn_impl_verified_with_claim r#"use vstd::prelude::*;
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
pub struct W(pub u8);
impl Tr2 for W { fn m(&self) { } }
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { let d = W(0); h.call(&d); }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // an `external_body` impl method of a trait method without `no_unwind` calls a verified function that may unwind
    #[test] dyn_impl_external_body_calls_helper_that_may_unwind r#"use vstd::prelude::*;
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
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "which calls a verified function that may unwind")
}

test_verify_one_file! {
    // a claimed `external_body` function calls a method through a `dyn` value; the impl method has no claim and names a plain helper that drops a value with an unverified `Drop` impl. The helper is reached through the vtable, not named by the claimed body, so it is read
    #[test] covered_dyn_impl_names_helper_that_drops r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct Pd(pub u8);
impl Drop for Pd { fn drop(&mut self) { if self.0 == 1 { panic!("Pd Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body] pub struct ExPd(Pd);
pub trait Tr2 { fn m(&self); }
#[verifier::external_body]
pub fn boom() { let _x = Pd(1); }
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
    pub fn call(&self, d: &W, p: &Pd) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            at2(d);
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
}
pub struct W(pub u8);
impl Tr2 for W { #[verifier::external_body] fn m(&self) { boom(); } }
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { let d = W(0); let p = Pd(0); h.call(&d, &p); }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "may drop a `Pd`")
}

test_verify_one_file! {
    // a claimed generic `external_body` function calls a trait method on a value of its caller's type; the impl method has no claim and names a plain helper that drops a value with an unverified `Drop` impl. The impl is chosen by the caller, so the helper is read
    #[test] covered_trait_method_of_caller_type_names_helper_that_drops r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct Pd(pub u8);
impl Drop for Pd { fn drop(&mut self) { if self.0 == 1 { panic!("Pd Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body] pub struct ExPd(Pd);
pub trait Tr2 { fn m(&self); }
#[verifier::external_body]
pub fn boom() { let _x = Pd(1); }
#[verifier::external_body]
pub fn at4<T: Tr2>(x: &T) opens_invariants none no_unwind { x.m(); }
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
    pub fn call(&self, d: &W, p: &Pd) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            at4(p);
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
}
pub struct W(pub u8);
impl Tr2 for Pd { #[verifier::external_body] fn m(&self) { boom(); } }
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { let d = W(0); let p = Pd(0); h.call(&d, &p); }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "may drop a `Pd`")
}

test_verify_one_file! {
    // control: a claimed `external_body` function names a plain helper itself. The claim says that what the function's own code does does not unwind, and the helper is that code (here the claim is false: the trust is in the claim, as for the drops that such a body makes itself)
    #[test] covered_helper_named_by_claimed_body r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct Pd(pub u8);
impl Drop for Pd { fn drop(&mut self) { if self.0 == 1 { panic!("Pd Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body] pub struct ExPd(Pd);
#[verifier::external_body]
pub fn helper() { let _x = Pd(1); }
#[verifier::external_body]
pub fn at5<T>(x: &T) opens_invariants none no_unwind { helper(); }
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
    pub fn call(&self, d: &W, p: &Pd) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            at5(p);
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
}
pub struct W(pub u8);
} // verus!
fn main() {
    let h = Holder::new();
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { let d = W(0); let p = Pd(0); h.call(&d, &p); }));
    println!("caught panic: {} get() = {}", r.is_err(), h.get());
}
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // a claimed generic function is called with a user type that has no `Drop` impl, and runs the trait impl of that type, which makes a value whose `Drop` impl panics: the callee is read (the trait method is code of the caller's type) (f01_inert_type_makes_pd_depth0)
    #[test] inert_user_type_trait_impl_makes_drop r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
#[allow(unused_imports)] use std::marker::PhantomData;
#[allow(unused_imports)] use std::any::Any;
pub struct Pd(pub u8);
impl Drop for Pd { fn drop(&mut self) { if self.0 == 1 { panic!("Pd drop"); } } }

verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPd(Pd);
#[verifier::external_body] pub fn mkp() -> (p: Pd) opens_invariants none no_unwind { Pd(1) }
pub trait Mk { type Out; fn mk() -> Self::Out; }
pub struct W(pub u8);
impl Mk for W { type Out = Pd; fn mk() -> Pd { mkp() } }
#[verifier::external_body] pub fn cg<T: Mk>() opens_invariants none no_unwind { let _x = T::mk(); }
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
            cg::<W>();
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
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "may drop a `Pd`")
}

test_verify_one_file! {
    // as above, the type is handed over as `PhantomData<T>` (f02_phantom_inert_type)
    #[test] inert_user_type_in_phantom_data r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
#[allow(unused_imports)] use std::marker::PhantomData;
#[allow(unused_imports)] use std::any::Any;
pub struct Pd(pub u8);
impl Drop for Pd { fn drop(&mut self) { if self.0 == 1 { panic!("Pd drop"); } } }

verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPd(Pd);
#[verifier::external_body] pub fn mkp() -> (p: Pd) opens_invariants none no_unwind { Pd(1) }
pub trait Mk { type Out; fn mk() -> Self::Out; }
pub struct W(pub u8);
impl Mk for W { type Out = Pd; fn mk() -> Pd { mkp() } }
#[verifier::external_body] pub fn cg<T: Mk>(_p: PhantomData<T>) opens_invariants none no_unwind { let _x = T::mk(); }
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
            cg::<W>(PhantomData);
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
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "may drop a `Pd`")
}

test_verify_one_file! {
    // the claimed generic function names a generic helper, which runs the trait impl of the caller's type (f03_covered_generic_helper)
    #[test] inert_user_type_helper_of_claimed_generic r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
#[allow(unused_imports)] use std::marker::PhantomData;
#[allow(unused_imports)] use std::any::Any;
pub struct Pd(pub u8);
impl Drop for Pd { fn drop(&mut self) { if self.0 == 1 { panic!("Pd drop"); } } }

verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPd(Pd);
#[verifier::external_body] pub fn mkp() -> (p: Pd) opens_invariants none no_unwind { Pd(1) }
pub trait Mk { type Out; fn mk() -> Self::Out; }
pub struct W(pub u8);
impl Mk for W { type Out = Pd; fn mk() -> Pd { mkp() } }
#[verifier::external_body] pub fn h<T: Mk>() { let _x = T::mk(); }
#[verifier::external_body] pub fn cg<T: Mk>() opens_invariants none no_unwind { h::<T>(); }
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
            cg::<W>();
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
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "may drop a `Pd`")
}

test_verify_one_file! {
    // as above with `PhantomData<T>` (f04_covered_plain_helper_phantom)
    #[test] inert_user_type_plain_helper_phantom r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
#[allow(unused_imports)] use std::marker::PhantomData;
#[allow(unused_imports)] use std::any::Any;
pub struct Pd(pub u8);
impl Drop for Pd { fn drop(&mut self) { if self.0 == 1 { panic!("Pd drop"); } } }

verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPd(Pd);
#[verifier::external_body] pub fn mkp() -> (p: Pd) opens_invariants none no_unwind { Pd(1) }
pub trait Mk { type Out; fn mk() -> Self::Out; }
pub struct W(pub u8);
impl Mk for W { type Out = Pd; fn mk() -> Pd { mkp() } }
#[verifier::external_body] pub fn h<T: Mk>(_p: PhantomData<T>) { let _x = T::mk(); }
#[verifier::external_body] pub fn cg<T: Mk>(p: PhantomData<T>) opens_invariants none no_unwind { h::<T>(p); }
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
            cg::<W>(PhantomData);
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
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "may drop a `Pd`")
}

test_verify_one_file! {
    // the claimed generic function calls a method of the caller's type, whose impl makes a value that has an unverified `Drop` (f18_generic_makes_dyn_calls)
    #[test] inert_user_type_generic_makes_dyn_calls r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
#[allow(unused_imports)] use std::marker::PhantomData;
#[allow(unused_imports)] use std::any::Any;
pub struct Pd(pub u8);
impl Drop for Pd { fn drop(&mut self) { if self.0 == 1 { panic!("Pd drop"); } } }

verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPd(Pd);
#[verifier::external_body] pub fn mkp() -> (p: Pd) opens_invariants none no_unwind { Pd(1) }
pub trait Tr { fn m(&self); }
pub struct W(pub u8);
impl Tr for W { #[verifier::external_body] fn m(&self) { let _x = mkp(); } }
#[verifier::external_body] pub fn at<T: Tr>(x: &T) opens_invariants none no_unwind { x.m(); }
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
            at(&W(0));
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
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "may drop a `Pd`")
}

test_verify_one_file! {
    // the claimed generic function makes a `dyn` value of the caller's type and calls it (f11_vtable_inside_for_T)
    #[test] inert_user_type_vtable_made_inside r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
#[allow(unused_imports)] use std::marker::PhantomData;
#[allow(unused_imports)] use std::any::Any;
pub struct Pd(pub u8);
impl Drop for Pd { fn drop(&mut self) { if self.0 == 1 { panic!("Pd drop"); } } }

verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPd(Pd);
#[verifier::external_body] pub fn mkp() -> (p: Pd) opens_invariants none no_unwind { Pd(1) }
pub trait Tr { fn m(&self); }
pub struct W(pub u8);
impl Tr for W { #[verifier::external_body] fn m(&self) { let _x = mkp(); } }
#[verifier::external_body] pub fn mkv<T: Tr>(x: T) opens_invariants none no_unwind { let d: &dyn Tr = &x; d.m(); }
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
            mkv(W(0));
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
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "may drop a `Pd`")
}

test_verify_one_file! {
    // a `Copy` bound lets the callee call `clone` of the user's type, whose impl makes a value with an unverified `Drop` (m04_copy_bound)
    #[test] copy_bound_gives_clone_of_user_type r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
#[allow(unused_imports)] use std::marker::PhantomData;
#[allow(unused_imports)] use std::any::Any;
pub struct Pd(pub u8);
impl Drop for Pd { fn drop(&mut self) { if self.0 == 1 { panic!("Pd drop"); } } }
impl Clone for W { fn clone(&self) -> W { let _x = Pd(1); W(self.0) } }

verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPd(Pd);
#[verifier::external_body] pub fn mkp() -> (p: Pd) opens_invariants none no_unwind { Pd(1) }
pub struct W(pub u8);
#[verifier::external_body] pub fn cc<T: Copy>(x: &T) opens_invariants none no_unwind { let _y = x.clone(); }
impl Copy for W {}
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
            cc(&W(0));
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
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "may drop a `Pd`")
}

test_verify_one_file! {
    // the same with a `Clone` bound (m05_clone_bound)
    #[test] clone_bound_gives_clone_of_user_type r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
#[allow(unused_imports)] use std::marker::PhantomData;
#[allow(unused_imports)] use std::any::Any;
pub struct Pd(pub u8);
impl Drop for Pd { fn drop(&mut self) { if self.0 == 1 { panic!("Pd drop"); } } }
impl Clone for W { fn clone(&self) -> W { let _x = Pd(1); W(self.0) } }

verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPd(Pd);
#[verifier::external_body] pub fn mkp() -> (p: Pd) opens_invariants none no_unwind { Pd(1) }
pub struct W(pub u8);
#[verifier::external_body] pub fn cc<T: Clone>(x: &T) opens_invariants none no_unwind { let _y = x.clone(); }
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
            cc(&W(0));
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
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "may drop a `Pd`")
}

test_verify_one_file! {
    // a bound by a trait without methods whose supertrait has one (m06_supertrait)
    #[test] supertrait_bound_gives_methods_of_user_type r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
#[allow(unused_imports)] use std::marker::PhantomData;
#[allow(unused_imports)] use std::any::Any;
pub struct Pd(pub u8);
impl Drop for Pd { fn drop(&mut self) { if self.0 == 1 { panic!("Pd drop"); } } }

verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPd(Pd);
#[verifier::external_body] pub fn mkp() -> (p: Pd) opens_invariants none no_unwind { Pd(1) }
pub trait Mk { type Out; fn mk() -> Self::Out; }
pub struct W(pub u8);
impl Mk for W { type Out = Pd; fn mk() -> Pd { mkp() } }
pub trait Sup: Mk {}
impl Sup for W {}
#[verifier::external_body] pub fn cg<T: Sup>() opens_invariants none no_unwind { let _x = T::mk(); }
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
            cg::<W>();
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
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "may drop a `Pd`")
}

test_verify_one_file! {
    // the bound is a `where` clause on a type that holds the parameter (m07_where_clause)
    #[test] where_clause_bound_gives_methods_of_user_type r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
#[allow(unused_imports)] use std::marker::PhantomData;
#[allow(unused_imports)] use std::any::Any;
pub struct Pd(pub u8);
impl Drop for Pd { fn drop(&mut self) { if self.0 == 1 { panic!("Pd drop"); } } }
impl Clone for W { fn clone(&self) -> W { let _x = Pd(1); W(self.0) } }

verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPd(Pd);
#[verifier::external_body] pub fn mkp() -> (p: Pd) opens_invariants none no_unwind { Pd(1) }
pub struct W(pub u8);
pub struct Wr<T> { pub v: T }
impl<T: Clone> Clone for Wr<T> { #[verifier::external_body] fn clone(&self) -> Wr<T> { Wr { v: self.v.clone() } } }
#[verifier::external_body] pub fn cw<T>(x: &Wr<T>) where Wr<T>: Clone, opens_invariants none no_unwind { let _y = x.clone(); }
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
        let w = Wr { v: W(0) };
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            cw(&w);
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
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "may drop a `Pd`")
}

test_verify_one_file! {
    // the claimed callee passes the type on to a generic helper that has a bound with methods (m11_passed_on_to_bound)
    #[test] user_type_passed_on_to_bounded_helper r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
#[allow(unused_imports)] use std::marker::PhantomData;
#[allow(unused_imports)] use std::any::Any;
pub struct Pd(pub u8);
impl Drop for Pd { fn drop(&mut self) { if self.0 == 1 { panic!("Pd drop"); } } }

verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPd(Pd);
#[verifier::external_body] pub fn mkp() -> (p: Pd) opens_invariants none no_unwind { Pd(1) }
pub trait Mk { type Out; fn mk() -> Self::Out; }
pub struct W(pub u8);
impl Mk for W { type Out = Pd; fn mk() -> Pd { mkp() } }
#[verifier::external_body] pub fn h<T: Mk>() { let _x = T::mk(); }
#[verifier::external_body] pub fn cp<T: Mk>() opens_invariants none no_unwind { h::<T>(); }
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
            cp::<W>();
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
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "may drop a `Pd`")
}

test_verify_one_file! {
    // an atomic claimed generic function is called with a user type that has no `Drop` impl; its trait method drops a value whose `Drop` impl runs, which is not one atomic step (at01_generic_inert_type_drops)
    #[test] atomic_inert_user_type_trait_impl_drops r#"use vstd::prelude::*;
use vstd::invariant::*;
#[allow(unused_imports)] use std::marker::PhantomData;
pub struct Pd(pub u8);
impl Drop for Pd { fn drop(&mut self) { if self.0 == 1 { panic!("Pd drop"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body] pub struct ExPd(Pd);
pub struct P;
impl InvariantPredicate<int, u8> for P { open spec fn inv(k: int, v: u8) -> bool { true } }
pub trait Tr { fn m(&self); }
pub struct W(pub u8);
impl Tr for W { #[verifier::external_body] fn m(&self) { let _x = Pd(0); } }
#[verifier::external_body] #[verifier::atomic] pub fn ca<T: Tr>(x: &T) opens_invariants none no_unwind { x.m(); }
pub fn go(Tracked(i): Tracked<&AtomicInvariant<int, u8, P>>) {
    open_atomic_invariant!(i => inner => { ca(&W(0)); });
}
} // verus!
fn main() {}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "not one atomic step")
}

test_verify_one_file! {
    // a trait method with `no_unwind when b` that a claimed function calls through `dyn` with `false`: the impl method is read, the condition is not checked there (f16_when_claim_dyn_impl)
    #[test] conditional_claim_does_not_cover_dyn_impl r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
#[allow(unused_imports)] use std::marker::PhantomData;
#[allow(unused_imports)] use std::any::Any;
pub struct Pd(pub u8);
impl Drop for Pd { fn drop(&mut self) { if self.0 == 1 { panic!("Pd drop"); } } }

verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPd(Pd);
#[verifier::external_body] pub fn mkp() -> (p: Pd) opens_invariants none no_unwind { Pd(1) }
pub trait Tw { fn m(&self, b: bool) opens_invariants none no_unwind when b; }
pub struct W(pub u8);
#[verifier::external_body] pub fn at(d: &dyn Tw) opens_invariants none no_unwind { d.m(false); }
impl Tw for W { #[verifier::external_body] fn m(&self, b: bool) { let _x = mkp(); } }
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
            at(&W(0));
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
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "may drop a `Pd`")
}

test_verify_one_file! {
    // an impl method without a claim calls a function with `no_unwind when b` with `false`: the function is read (m17_when_in_uncovered_impl_drops)
    #[test] conditional_claim_in_unclaimed_impl_method r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
#[allow(unused_imports)] use std::marker::PhantomData;
#[allow(unused_imports)] use std::any::Any;
pub struct Pd(pub u8);
impl Drop for Pd { fn drop(&mut self) { if self.0 == 1 { panic!("Pd drop"); } } }

verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPd(Pd);
#[verifier::external_body] pub fn mkp() -> (p: Pd) opens_invariants none no_unwind { Pd(1) }
pub trait Tr { fn m(&self); }
pub struct W(pub u8);
#[verifier::external_body] pub fn hw(b: bool) opens_invariants none no_unwind when b { if !b { let _x = mkp(); } }
#[verifier::external_body] pub fn at(d: &dyn Tr) opens_invariants none no_unwind { d.m(); }
impl Tr for W { #[verifier::external_body] fn m(&self) { hw(false); } }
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
            at(&W(0));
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
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "may drop a `Pd`")
}

test_verify_one_file! {
    // control: a type parameter whose only bound is `Send` gives the callee no code of the user's type; the callee is trusted (m01_marker_send)
    #[test] marker_bound_user_type_is_not_read r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
#[allow(unused_imports)] use std::marker::PhantomData;
#[allow(unused_imports)] use std::any::Any;
pub struct Pd(pub u8);
impl Drop for Pd { fn drop(&mut self) { if self.0 == 1 { panic!("Pd drop"); } } }

verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPd(Pd);
#[verifier::external_body] pub fn mkp() -> (p: Pd) opens_invariants none no_unwind { Pd(1) }
pub struct W(pub u8);
#[verifier::external_body] pub fn cs<T: Send>(_x: &T) opens_invariants none no_unwind { }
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
            cs(&W(0));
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
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // the claimed function has only a `Send` bound, and is read like every generic claimed function: its body drops a value with an unverified `Drop` impl, which the claim says it does not
    #[test] marker_bound_claimed_body_drops_itself r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
#[allow(unused_imports)] use std::marker::PhantomData;
#[allow(unused_imports)] use std::any::Any;
pub struct Pd(pub u8);
impl Drop for Pd { fn drop(&mut self) { if self.0 == 1 { panic!("Pd drop"); } } }

verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPd(Pd);
#[verifier::external_body] pub fn mkp() -> (p: Pd) opens_invariants none no_unwind { Pd(1) }
pub struct W(pub u8);
#[verifier::external_body] pub fn cs<T: Send>(_x: &T) opens_invariants none no_unwind { let _p = mkp(); }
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
            cs(&W(0));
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
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "may drop a `Pd`")
}

test_verify_one_file! {
    // control: bounds by a user's trait without items and by `Sync`, `Unpin` and `Sized` (m02_marker_user_trait)
    #[test] user_marker_trait_bound_is_not_read r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
#[allow(unused_imports)] use std::marker::PhantomData;
#[allow(unused_imports)] use std::any::Any;
pub struct Pd(pub u8);
impl Drop for Pd { fn drop(&mut self) { if self.0 == 1 { panic!("Pd drop"); } } }

verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPd(Pd);
#[verifier::external_body] pub fn mkp() -> (p: Pd) opens_invariants none no_unwind { Pd(1) }
pub struct W(pub u8);
pub trait Mark {}
impl Mark for W {}
#[verifier::external_body] pub fn cs<T: Mark + Send + Sync + Unpin + Sized>(_x: &T) opens_invariants none no_unwind { }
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
            cs(&W(0));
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
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // control: a callee that is not generic names the code that it runs itself (m03_nongeneric_claimed)
    #[test] non_generic_claimed_callee_with_user_type r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
#[allow(unused_imports)] use std::marker::PhantomData;
#[allow(unused_imports)] use std::any::Any;
pub struct Pd(pub u8);
impl Drop for Pd { fn drop(&mut self) { if self.0 == 1 { panic!("Pd drop"); } } }

verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPd(Pd);
#[verifier::external_body] pub fn mkp() -> (p: Pd) opens_invariants none no_unwind { Pd(1) }
pub struct W(pub u8);
#[verifier::external_body] pub fn cn(_x: &W) opens_invariants none no_unwind { }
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
            cn(&W(0));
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
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // control: the type is passed on to a helper whose bound is a marker (m10_passed_on_marker)
    #[test] marker_bound_passed_on_to_marker_helper r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
#[allow(unused_imports)] use std::marker::PhantomData;
#[allow(unused_imports)] use std::any::Any;
pub struct Pd(pub u8);
impl Drop for Pd { fn drop(&mut self) { if self.0 == 1 { panic!("Pd drop"); } } }

verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPd(Pd);
#[verifier::external_body] pub fn mkp() -> (p: Pd) opens_invariants none no_unwind { Pd(1) }
pub struct W(pub u8);
#[verifier::external_body] pub fn h<T: Send>(_x: &T) { }
#[verifier::external_body] pub fn cp<T: Send>(x: &T) opens_invariants none no_unwind { h(x); }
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
            cp(&W(0));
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
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // the claimed function calls a trait method with its type parameter: the blanket impl that it selects is read, and its code makes a value with an unverified `Drop`
    #[test] blanket_impl_code_is_the_same_for_every_type r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
#[allow(unused_imports)] use std::marker::PhantomData;
#[allow(unused_imports)] use std::any::Any;
pub struct Pd(pub u8);
impl Drop for Pd { fn drop(&mut self) { if self.0 == 1 { panic!("Pd drop"); } } }

verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPd(Pd);
#[verifier::external_body] pub fn mkp() -> (p: Pd) opens_invariants none no_unwind { Pd(1) }
pub trait Mk2 { fn mk() -> Pd; }
impl<T: Send> Mk2 for T { fn mk() -> Pd { mkp() } }
pub struct W(pub u8);
#[verifier::external_body] pub fn cg<T: Send>() opens_invariants none no_unwind { let _x = <T as Mk2>::mk(); }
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
            cg::<W>();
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
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "may drop a `Pd`")
}

test_verify_one_file! {
    // control: std functions whose parameters have no bound with methods are trusted with a user type: `Vec::<W>::is_empty` (m12_vec_new_user)
    #[test] std_generic_with_user_type_and_no_bound_methods r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
#[allow(unused_imports)] use std::marker::PhantomData;
#[allow(unused_imports)] use std::any::Any;
pub struct Pd(pub u8);
impl Drop for Pd { fn drop(&mut self) { if self.0 == 1 { panic!("Pd drop"); } } }

verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPd(Pd);
#[verifier::external_body] pub fn mkp() -> (p: Pd) opens_invariants none no_unwind { Pd(1) }
pub struct W(pub u8);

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
        let v: Vec<W> = Vec::new();
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            let _b = v.is_empty();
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
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // control: `mem::swap` of a user type (m19_swap_user)
    #[test] std_swap_with_user_type r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
#[allow(unused_imports)] use std::marker::PhantomData;
#[allow(unused_imports)] use std::any::Any;
pub struct Pd(pub u8);
impl Drop for Pd { fn drop(&mut self) { if self.0 == 1 { panic!("Pd drop"); } } }

verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPd(Pd);
#[verifier::external_body] pub fn mkp() -> (p: Pd) opens_invariants none no_unwind { Pd(1) }
pub struct W(pub u8);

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
        let mut a = W(0); let mut b = W(1);
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            std::mem::swap(&mut a, &mut b);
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
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // control: `Option::<W>::is_some` in a `no_unwind` function (m13_option_is_some_user)
    #[test] std_option_with_user_type r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
#[allow(unused_imports)] use std::marker::PhantomData;
#[allow(unused_imports)] use std::any::Any;
pub struct Pd(pub u8);
impl Drop for Pd { fn drop(&mut self) { if self.0 == 1 { panic!("Pd drop"); } } }

verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPd(Pd);
#[verifier::external_body] pub fn mkp() -> (p: Pd) opens_invariants none no_unwind { Pd(1) }
pub struct W(pub u8);
pub fn nu(o: Option<W>) -> (b: bool) no_unwind { o.is_some() }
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
        let _b = nu(Some(W(0)));
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            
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
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // control: `Option::<W>::unwrap_or` of a user type that has no `Drop` impl (m21_option_unwrap_or_user)
    #[test] std_option_unwrap_or_with_user_type r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
#[allow(unused_imports)] use std::marker::PhantomData;
#[allow(unused_imports)] use std::any::Any;
pub struct Pd(pub u8);
impl Drop for Pd { fn drop(&mut self) { if self.0 == 1 { panic!("Pd drop"); } } }

verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPd(Pd);
#[verifier::external_body] pub fn mkp() -> (p: Pd) opens_invariants none no_unwind { Pd(1) }
pub struct W(pub u8);
pub fn nu(o: Option<W>, d: W) no_unwind { let _w = o.unwrap_or(d); }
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
        nu(Some(W(0)), W(1));
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            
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
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // control: the condition of `no_unwind when b` is checked at the call in verified code (m15_when_depth0_true)
    #[test] conditional_claim_at_depth_zero r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
#[allow(unused_imports)] use std::marker::PhantomData;
#[allow(unused_imports)] use std::any::Any;
pub struct Pd(pub u8);
impl Drop for Pd { fn drop(&mut self) { if self.0 == 1 { panic!("Pd drop"); } } }

verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPd(Pd);
#[verifier::external_body] pub fn mkp() -> (p: Pd) opens_invariants none no_unwind { Pd(1) }
pub struct W(pub u8);
#[verifier::external_body] pub fn hw(b: bool) opens_invariants none no_unwind when b { }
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
            hw(true);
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
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // control: the callee of the unclaimed impl method is read and has nothing to reject (m16_when_in_uncovered_impl)
    #[test] conditional_claim_helper_without_drops_in_unclaimed_impl r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
#[allow(unused_imports)] use std::marker::PhantomData;
#[allow(unused_imports)] use std::any::Any;
pub struct Pd(pub u8);
impl Drop for Pd { fn drop(&mut self) { if self.0 == 1 { panic!("Pd drop"); } } }

verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPd(Pd);
#[verifier::external_body] pub fn mkp() -> (p: Pd) opens_invariants none no_unwind { Pd(1) }
pub trait Tr { fn m(&self); }
pub struct W(pub u8);
#[verifier::external_body] pub fn hw(b: bool) opens_invariants none no_unwind when b { }
#[verifier::external_body] pub fn at(d: &dyn Tr) opens_invariants none no_unwind { d.m(); }
impl Tr for W { #[verifier::external_body] fn m(&self) { hw(true); } }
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
            at(&W(0));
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
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // control: the claimed body names a function with `no_unwind when b` itself: the claim of the body covers it (stated trust; the claim is false here) (m18_when_in_covered_body)
    #[test] conditional_claim_covered_by_enclosing_claim r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
#[allow(unused_imports)] use std::marker::PhantomData;
#[allow(unused_imports)] use std::any::Any;
pub struct Pd(pub u8);
impl Drop for Pd { fn drop(&mut self) { if self.0 == 1 { panic!("Pd drop"); } } }

verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPd(Pd);
#[verifier::external_body] pub fn mkp() -> (p: Pd) opens_invariants none no_unwind { Pd(1) }
pub struct W(pub u8);
#[verifier::external_body] pub fn hw(b: bool) opens_invariants none no_unwind when b { let _x = mkp(); }
#[verifier::external_body] pub fn cg() opens_invariants none no_unwind { hw(false); }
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
            cg();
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
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // the accepted `static` route: a plain function that the claimed body names runs a `dyn` value that it reads from a `static`; the claim covers it (the claim is false here) (f24_static_dyn_via_plain_helper_in_read_body)
    #[test] static_dyn_run_by_plain_helper_of_claimed_body r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
#[allow(unused_imports)] use std::marker::PhantomData;
#[allow(unused_imports)] use std::any::Any;
pub struct Pd(pub u8);
impl Drop for Pd { fn drop(&mut self) { if self.0 == 1 { panic!("Pd drop"); } } }
pub trait Tr { fn m(&self); }
pub struct W(pub u8);
impl Tr for W { fn m(&self) { let _x = Pd(1); } }
pub static S: std::sync::Mutex<Option<Box<dyn Tr + Send>>> = std::sync::Mutex::new(None);
pub fn register() { *S.lock().unwrap() = Some(Box::new(W(0))); }
pub fn call_stored() { if let Some(d) = S.lock().unwrap().as_ref() { d.m(); } }

verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPd(Pd);
#[verifier::external_body] pub fn mkp() -> (p: Pd) opens_invariants none no_unwind { Pd(1) }
pub trait Tz {} pub struct Z; impl Tz for Z {} pub struct Wn(pub Box<dyn Tz>);
#[verifier::external_body] pub fn reg() opens_invariants none no_unwind { register(); }
#[verifier::external_body] pub fn cs2(_x: &dyn Tz) opens_invariants none no_unwind { call_stored(); }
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
            reg(); cs2(&Z);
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
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // a user trait implemented for `u8`, called through a claimed generic function
    #[test] user_trait_on_u8_in_claimed_generic r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
#[allow(unused_imports)] use std::marker::PhantomData;
#[allow(unused_imports)] use std::any::Any;
pub struct Pd(pub u8);
impl Drop for Pd { fn drop(&mut self) { if self.0 == 1 { panic!("Pd drop"); } } }

verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPd(Pd);
#[verifier::external_body] pub fn mkp() -> (p: Pd) opens_invariants none no_unwind { Pd(1) }
pub trait Mk { fn mk() -> Pd; }
impl Mk for u8 { fn mk() -> Pd { mkp() } }
#[verifier::external_body] pub fn cg<T: Mk>() opens_invariants none no_unwind { let _x = T::mk(); }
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
            cg::<u8>();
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
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "may drop a `Pd`")
}

test_verify_one_file! {
    // `Vec<u8>`
    #[test] user_trait_on_vec_u8_in_claimed_generic r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
#[allow(unused_imports)] use std::marker::PhantomData;
#[allow(unused_imports)] use std::any::Any;
pub struct Pd(pub u8);
impl Drop for Pd { fn drop(&mut self) { if self.0 == 1 { panic!("Pd drop"); } } }

verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPd(Pd);
#[verifier::external_body] pub fn mkp() -> (p: Pd) opens_invariants none no_unwind { Pd(1) }
pub trait Mk { fn mk() -> Pd; }
impl Mk for Vec<u8> { fn mk() -> Pd { mkp() } }
#[verifier::external_body] pub fn cg<T: Mk>() opens_invariants none no_unwind { let _x = T::mk(); }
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
            cg::<Vec<u8>>();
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
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "may drop a `Pd`")
}

test_verify_one_file! {
    // a tuple
    #[test] user_trait_on_tuple_in_claimed_generic r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
#[allow(unused_imports)] use std::marker::PhantomData;
#[allow(unused_imports)] use std::any::Any;
pub struct Pd(pub u8);
impl Drop for Pd { fn drop(&mut self) { if self.0 == 1 { panic!("Pd drop"); } } }

verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPd(Pd);
#[verifier::external_body] pub fn mkp() -> (p: Pd) opens_invariants none no_unwind { Pd(1) }
pub trait Mk { fn mk() -> Pd; }
impl Mk for (u8, u8) { fn mk() -> Pd { mkp() } }
#[verifier::external_body] pub fn cg<T: Mk>() opens_invariants none no_unwind { let _x = T::mk(); }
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
            cg::<(u8, u8)>();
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
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "may drop a `Pd`")
}

test_verify_one_file! {
    // `&str`
    #[test] user_trait_on_str_ref_in_claimed_generic r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
#[allow(unused_imports)] use std::marker::PhantomData;
#[allow(unused_imports)] use std::any::Any;
pub struct Pd(pub u8);
impl Drop for Pd { fn drop(&mut self) { if self.0 == 1 { panic!("Pd drop"); } } }

verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPd(Pd);
#[verifier::external_body] pub fn mkp() -> (p: Pd) opens_invariants none no_unwind { Pd(1) }
pub trait Mk { fn mk() -> Pd; }
impl Mk for &'static str { fn mk() -> Pd { mkp() } }
#[verifier::external_body] pub fn cg<T: Mk>() opens_invariants none no_unwind { let _x = T::mk(); }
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
            cg::<&'static str>();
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
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "may drop a `Pd`")
}

test_verify_one_file! {
    // `str`, with `T: ?Sized`
    #[test] user_trait_on_str_in_claimed_generic r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
#[allow(unused_imports)] use std::marker::PhantomData;
#[allow(unused_imports)] use std::any::Any;
pub struct Pd(pub u8);
impl Drop for Pd { fn drop(&mut self) { if self.0 == 1 { panic!("Pd drop"); } } }

verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPd(Pd);
#[verifier::external_body] pub fn mkp() -> (p: Pd) opens_invariants none no_unwind { Pd(1) }
pub trait Mk { fn mk() -> Pd; }
impl Mk for str { fn mk() -> Pd { mkp() } }
#[verifier::external_body] pub fn cg<T: ?Sized + Mk>() opens_invariants none no_unwind { let _x = T::mk(); }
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
            cg::<str>();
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
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "may drop a `Pd`")
}

test_verify_one_file! {
    // `()`
    #[test] user_trait_on_unit_in_claimed_generic r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
#[allow(unused_imports)] use std::marker::PhantomData;
#[allow(unused_imports)] use std::any::Any;
pub struct Pd(pub u8);
impl Drop for Pd { fn drop(&mut self) { if self.0 == 1 { panic!("Pd drop"); } } }

verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPd(Pd);
#[verifier::external_body] pub fn mkp() -> (p: Pd) opens_invariants none no_unwind { Pd(1) }
pub trait Mk { fn mk() -> Pd; }
impl Mk for () { fn mk() -> Pd { mkp() } }
#[verifier::external_body] pub fn cg<T: Mk>() opens_invariants none no_unwind { let _x = T::mk(); }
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
            cg::<()>();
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
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "may drop a `Pd`")
}

test_verify_one_file! {
    // `Option<u8>`
    #[test] user_trait_on_option_in_claimed_generic r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
#[allow(unused_imports)] use std::marker::PhantomData;
#[allow(unused_imports)] use std::any::Any;
pub struct Pd(pub u8);
impl Drop for Pd { fn drop(&mut self) { if self.0 == 1 { panic!("Pd drop"); } } }

verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPd(Pd);
#[verifier::external_body] pub fn mkp() -> (p: Pd) opens_invariants none no_unwind { Pd(1) }
pub trait Mk { fn mk() -> Pd; }
impl Mk for Option<u8> { fn mk() -> Pd { mkp() } }
#[verifier::external_body] pub fn cg<T: Mk>() opens_invariants none no_unwind { let _x = T::mk(); }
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
            cg::<Option<u8>>();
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
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "may drop a `Pd`")
}

test_verify_one_file! {
    // a default method of the user trait that calls the impl for `u8`
    #[test] user_trait_default_method_on_u8 r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
#[allow(unused_imports)] use std::marker::PhantomData;
#[allow(unused_imports)] use std::any::Any;
pub struct Pd(pub u8);
impl Drop for Pd { fn drop(&mut self) { if self.0 == 1 { panic!("Pd drop"); } } }

verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPd(Pd);
#[verifier::external_body] pub fn mkp() -> (p: Pd) opens_invariants none no_unwind { Pd(1) }
pub trait Tr { fn m(&self); fn go(&self) { self.m(); } }
impl Tr for u8 { #[verifier::external_body] fn m(&self) { let _x = mkp(); } }
#[verifier::external_body] pub fn cg<T: Tr>(x: &T) opens_invariants none no_unwind { x.go(); }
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
            cg(&0u8);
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
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "calls a verified function that may unwind")
}

test_verify_one_file! {
    // the parameter is on the impl block of the claimed method
    #[test] user_trait_on_u8_impl_block_param r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
#[allow(unused_imports)] use std::marker::PhantomData;
#[allow(unused_imports)] use std::any::Any;
pub struct Pd(pub u8);
impl Drop for Pd { fn drop(&mut self) { if self.0 == 1 { panic!("Pd drop"); } } }

verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPd(Pd);
#[verifier::external_body] pub fn mkp() -> (p: Pd) opens_invariants none no_unwind { Pd(1) }
pub trait Mk { fn mk() -> Pd; }
impl Mk for u8 { fn mk() -> Pd { mkp() } }
pub struct Hd<T>(PhantomData<T>);
impl<T: Mk> Hd<T> { #[verifier::external_body] pub fn run(&self) opens_invariants none no_unwind { let _x = T::mk(); } }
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
            let h: Hd<u8> = Hd(PhantomData); h.run();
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
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "may drop a `Pd`")
}

test_verify_one_file! {
    // a `where` clause on an associated type, the user datatype is only in the signature
    #[test] user_trait_on_assoc_type_of_u8 r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
#[allow(unused_imports)] use std::marker::PhantomData;
#[allow(unused_imports)] use std::any::Any;
pub struct Pd(pub u8);
impl Drop for Pd { fn drop(&mut self) { if self.0 == 1 { panic!("Pd drop"); } } }

verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPd(Pd);
#[verifier::external_body] pub fn mkp() -> (p: Pd) opens_invariants none no_unwind { Pd(1) }
pub trait Pr { type Out; }
pub trait Tr { fn m(&self); }
pub struct W(pub u8);
impl Pr for u8 { type Out = W; }
impl Tr for W { #[verifier::external_body] fn m(&self) { let _x = mkp(); } }
#[verifier::external_body] pub fn cg<T: Pr>(x: T::Out) where T::Out: Tr, opens_invariants none no_unwind { x.m(); }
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
            cg::<u8>(W(0));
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
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "may drop a `Pd`")
}

test_verify_one_file! {
    // a user blanket impl, instantiated with `u8`
    #[test] user_blanket_impl_on_u8_in_claimed_generic r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
#[allow(unused_imports)] use std::marker::PhantomData;
#[allow(unused_imports)] use std::any::Any;
pub struct Pd(pub u8);
impl Drop for Pd { fn drop(&mut self) { if self.0 == 1 { panic!("Pd drop"); } } }

verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPd(Pd);
#[verifier::external_body] pub fn mkp() -> (p: Pd) opens_invariants none no_unwind { Pd(1) }
pub trait Mk { fn mk() -> Pd; }
impl<T: Copy> Mk for T { fn mk() -> Pd { mkp() } }
#[verifier::external_body] pub fn cg<T: Mk>() opens_invariants none no_unwind { let _x = T::mk(); }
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
            cg::<u8>();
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
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "may drop a `Pd`")
}

test_verify_one_file! {
    // a user impl for `Vec<T>`, instantiated with `Vec<Vec<u8>>`
    #[test] user_trait_on_nested_vec_in_claimed_generic r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
#[allow(unused_imports)] use std::marker::PhantomData;
#[allow(unused_imports)] use std::any::Any;
pub struct Pd(pub u8);
impl Drop for Pd { fn drop(&mut self) { if self.0 == 1 { panic!("Pd drop"); } } }

verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPd(Pd);
#[verifier::external_body] pub fn mkp() -> (p: Pd) opens_invariants none no_unwind { Pd(1) }
pub trait Mk { fn mk() -> Pd; }
impl<T> Mk for Vec<T> { fn mk() -> Pd { mkp() } }
#[verifier::external_body] pub fn cg<T: Mk>() opens_invariants none no_unwind { let _x = T::mk(); }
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
            cg::<Vec<Vec<u8>>>();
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
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "may drop a `Pd`")
}

test_verify_one_file! {
    // a `where` clause `W: From<T>` whose impl is the user's, `T` is `u8`
    #[test] user_from_impl_selected_by_where_clause r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
#[allow(unused_imports)] use std::marker::PhantomData;
#[allow(unused_imports)] use std::any::Any;
pub struct Pd(pub u8);
impl Drop for Pd { fn drop(&mut self) { if self.0 == 1 { panic!("Pd drop"); } } }

verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPd(Pd);
#[verifier::external_body] pub fn mkp() -> (p: Pd) opens_invariants none no_unwind { Pd(1) }
pub struct W(pub u8);
impl From<u8> for W { #[verifier::external_body] fn from(x: u8) -> W { let _p = mkp(); W(x) } }
#[verifier::external_body] pub fn cg<T>(x: T) where W: From<T>, opens_invariants none no_unwind { let _w: W = W::from(x); }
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
            cg(0u8);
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
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "may drop a `Pd`")
}

test_verify_one_file! {
    // a bound of an associated type of the trait that the user implements for `u8`
    #[test] user_trait_item_bound_on_u8 r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
#[allow(unused_imports)] use std::marker::PhantomData;
#[allow(unused_imports)] use std::any::Any;
pub struct Pd(pub u8);
impl Drop for Pd { fn drop(&mut self) { if self.0 == 1 { panic!("Pd drop"); } } }

verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPd(Pd);
#[verifier::external_body] pub fn mkp() -> (p: Pd) opens_invariants none no_unwind { Pd(1) }
pub trait Mk { fn mk() -> Pd; }
pub trait Pr { type Out: Mk; }
impl Mk for u8 { fn mk() -> Pd { mkp() } }
impl Pr for u8 { type Out = u8; }
#[verifier::external_body] pub fn cg<T: Pr>() opens_invariants none no_unwind { let _x = <T::Out as Mk>::mk(); }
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
            cg::<u8>();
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
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "may drop a `Pd`")
}

test_verify_one_file! {
    // the claim is an `assume_specification` of an `external` function
    #[test] user_trait_on_u8_assume_specification r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
#[allow(unused_imports)] use std::marker::PhantomData;
#[allow(unused_imports)] use std::any::Any;
pub struct Pd(pub u8);
impl Drop for Pd { fn drop(&mut self) { if self.0 == 1 { panic!("Pd drop"); } } }

verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPd(Pd);
#[verifier::external_body] pub fn mkp() -> (p: Pd) opens_invariants none no_unwind { Pd(1) }
pub trait Mk { fn mk() -> Pd; }
impl Mk for u8 { fn mk() -> Pd { mkp() } }
#[verifier::external] pub fn cg<T: Mk>() { let _x = T::mk(); }
pub assume_specification<T: Mk> [ cg::<T> ] () opens_invariants none no_unwind;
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
            cg::<u8>();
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
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "may drop a `Pd`")
}

test_verify_one_file! {
    // a `no_unwind when` claim does not exclude the read of a body that is given a user type: the condition is checked at the call, the body is read without it (stated cost)
    #[test] when_claim_generic_user_type_is_read r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
#[allow(unused_imports)] use std::marker::PhantomData;
#[allow(unused_imports)] use std::any::Any;
pub struct Pd(pub u8);
impl Drop for Pd { fn drop(&mut self) { if self.0 == 1 { panic!("Pd drop"); } } }

verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPd(Pd);
#[verifier::external_body] pub fn mkp() -> (p: Pd) opens_invariants none no_unwind { Pd(1) }
pub trait Mk { fn mk() -> Pd; }
pub struct W(pub u8);
impl Mk for W { fn mk() -> Pd { mkp() } }
#[verifier::external_body] pub fn cg<T: Mk>(b: bool) opens_invariants none no_unwind when b { if !b { let _x = T::mk(); } }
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
            cg::<W>(true);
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
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "may drop a `Pd`")
}

test_verify_one_file! {
    // a `no_unwind when` claim below a call that is not in verified code is not a claim there: the callee is read (stated cost)
    #[test] when_claim_below_dyn_impl_is_read r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
#[allow(unused_imports)] use std::marker::PhantomData;
#[allow(unused_imports)] use std::any::Any;
pub struct Pd(pub u8);
impl Drop for Pd { fn drop(&mut self) { if self.0 == 1 { panic!("Pd drop"); } } }

verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPd(Pd);
#[verifier::external_body] pub fn mkp() -> (p: Pd) opens_invariants none no_unwind { Pd(1) }
pub trait T2 { fn m(&self); }
pub struct W(pub u8);
#[verifier::external_body] pub fn hw(b: bool) opens_invariants none no_unwind when b { let _s = format!("{}", b); }
#[verifier::external_body] pub fn at(d: &dyn T2) opens_invariants none no_unwind { d.m(); }
impl T2 for W { #[verifier::external_body] fn m(&self) { hw(true); } }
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
            at(&W(0));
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
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "is not available")
}

test_verify_one_file! {
    // an atomic claim: the user trait impl for `u8` runs a `Drop` inside the atomic block
    #[test] user_trait_on_u8_atomic_in_claimed_generic r#"use vstd::prelude::*;
use vstd::invariant::*;
#[allow(unused_imports)] use std::marker::PhantomData;
pub struct Pd(pub u8);
impl Drop for Pd { fn drop(&mut self) { if self.0 == 1 { panic!("Pd drop"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body] pub struct ExPd(Pd);
pub struct P;
impl InvariantPredicate<int, u8> for P { open spec fn inv(k: int, v: u8) -> bool { true } }
pub trait Tr { fn m(&self); }

impl Tr for u8 { #[verifier::external_body] fn m(&self) { let _x = Pd(0); } }
#[verifier::external_body] #[verifier::atomic] pub fn ca<T: Tr>(x: &T) opens_invariants none no_unwind { x.m(); }
pub fn go(Tracked(i): Tracked<&AtomicInvariant<int, u8, P>>) {
    open_atomic_invariant!(i => inner => { ca(&0u8); });
}
} // verus!
fn main() {}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "not one atomic step")
}

test_verify_one_file! {
    // control: a std callee with a std trait bound and `u8`
    #[test] std_trait_std_type_in_std_callee r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
#[allow(unused_imports)] use std::marker::PhantomData;
#[allow(unused_imports)] use std::any::Any;
pub struct Pd(pub u8);
impl Drop for Pd { fn drop(&mut self) { if self.0 == 1 { panic!("Pd drop"); } } }

verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPd(Pd);
#[verifier::external_body] pub fn mkp() -> (p: Pd) opens_invariants none no_unwind { Pd(1) }
pub struct K;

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
        let v: Vec<u8> = Vec::new();
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            let _b = v.is_empty();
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
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // control: a claimed generic function with `T: Clone`, called with `u8`
    #[test] std_trait_clone_on_u8_in_claimed_generic r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
#[allow(unused_imports)] use std::marker::PhantomData;
#[allow(unused_imports)] use std::any::Any;
pub struct Pd(pub u8);
impl Drop for Pd { fn drop(&mut self) { if self.0 == 1 { panic!("Pd drop"); } } }

verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPd(Pd);
#[verifier::external_body] pub fn mkp() -> (p: Pd) opens_invariants none no_unwind { Pd(1) }
#[verifier::external_body] pub fn cg<T: Clone>(x: &T) opens_invariants none no_unwind { let _y = x.clone(); }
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
            cg(&0u8);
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
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // control: a user trait is implemented for `u8`, the bound of the claimed function is `Send`
    #[test] marker_bound_with_user_trait_on_u8 r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
#[allow(unused_imports)] use std::marker::PhantomData;
#[allow(unused_imports)] use std::any::Any;
pub struct Pd(pub u8);
impl Drop for Pd { fn drop(&mut self) { if self.0 == 1 { panic!("Pd drop"); } } }

verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPd(Pd);
#[verifier::external_body] pub fn mkp() -> (p: Pd) opens_invariants none no_unwind { Pd(1) }
pub trait Mk { fn mk() -> Pd; }
impl Mk for u8 { fn mk() -> Pd { mkp() } }
#[verifier::external_body] pub fn cg<T: Send>(x: &T) opens_invariants none no_unwind { }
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
            cg(&0u8);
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
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // control: a user marker trait (no items) implemented for `u8`
    #[test] user_marker_trait_on_u8 r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
#[allow(unused_imports)] use std::marker::PhantomData;
#[allow(unused_imports)] use std::any::Any;
pub struct Pd(pub u8);
impl Drop for Pd { fn drop(&mut self) { if self.0 == 1 { panic!("Pd drop"); } } }

verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPd(Pd);
#[verifier::external_body] pub fn mkp() -> (p: Pd) opens_invariants none no_unwind { Pd(1) }
pub trait Mark {}
impl Mark for u8 {}
#[verifier::external_body] pub fn cg<T: Mark>(x: &T) opens_invariants none no_unwind { }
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
            cg(&0u8);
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
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // control: a bound that names no type parameter selects the same code for every instance
    #[test] bound_without_parameter_on_u8 r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
#[allow(unused_imports)] use std::marker::PhantomData;
#[allow(unused_imports)] use std::any::Any;
pub struct Pd(pub u8);
impl Drop for Pd { fn drop(&mut self) { if self.0 == 1 { panic!("Pd drop"); } } }

verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPd(Pd);
#[verifier::external_body] pub fn mkp() -> (p: Pd) opens_invariants none no_unwind { Pd(1) }
pub trait Mk { fn mk() -> Pd; }
impl Mk for u8 { fn mk() -> Pd { mkp() } }
#[verifier::external_body] pub fn cg<T>(x: T) where u8: Mk, opens_invariants none no_unwind { let _y = x; }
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
            cg(0u8);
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
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // a trait method with `no_unwind when b` called through `dyn` with `true`: the condition is checked at the call for every implementation, so the vtable entry is covered by it
    #[test] when_claim_dyn_call_true r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
#[allow(unused_imports)] use std::marker::PhantomData;
#[allow(unused_imports)] use std::any::Any;
pub struct Pd(pub u8);
impl Drop for Pd { fn drop(&mut self) { if self.0 == 1 { panic!("Pd drop"); } } }

verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPd(Pd);
#[verifier::external_body] pub fn mkp() -> (p: Pd) opens_invariants none no_unwind { Pd(1) }
pub trait Tr { fn m(&self, b: bool) opens_invariants none no_unwind when b; }
pub struct W(pub u8);
impl Tr for W { #[verifier::external_body] fn m(&self, b: bool) { if !b { let _x = mkp(); } } }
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
            let w = W(0); let d: &dyn Tr = &w; d.m(true);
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
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // the impl method (`external_body`) of a `dyn` call with `true` drops unconditionally: a false claim of an unverified method, accepted as a false unconditional claim is
    #[test] when_claim_dyn_call_false_claim_stated r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
#[allow(unused_imports)] use std::marker::PhantomData;
#[allow(unused_imports)] use std::any::Any;
pub struct Pd(pub u8);
impl Drop for Pd { fn drop(&mut self) { if self.0 == 1 { panic!("Pd drop"); } } }

verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPd(Pd);
#[verifier::external_body] pub fn mkp() -> (p: Pd) opens_invariants none no_unwind { Pd(1) }
pub trait Tr { fn m(&self, b: bool) opens_invariants none no_unwind when b; }
pub struct W(pub u8);
impl Tr for W { #[verifier::external_body] fn m(&self, b: bool) { let _x = mkp(); } }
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
            let w = W(0); let d: &dyn Tr = &w; d.m(true);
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
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // two impls of a trait method with `no_unwind when b`, called through `dyn` with `true`
    #[test] when_claim_dyn_call_two_impls r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
#[allow(unused_imports)] use std::marker::PhantomData;
#[allow(unused_imports)] use std::any::Any;
pub struct Pd(pub u8);
impl Drop for Pd { fn drop(&mut self) { if self.0 == 1 { panic!("Pd drop"); } } }

verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPd(Pd);
#[verifier::external_body] pub fn mkp() -> (p: Pd) opens_invariants none no_unwind { Pd(1) }
pub trait Tr { fn m(&self, b: bool) opens_invariants none no_unwind when b; }
pub struct W(pub u8);
pub struct V(pub u8);
impl Tr for W { #[verifier::external_body] fn m(&self, b: bool) { if !b { let _x = mkp(); } } }
impl Tr for V { fn m(&self, b: bool) { } }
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
            let w = W(0); let d: &dyn Tr = &w; d.m(true); let v = V(0); let e: &dyn Tr = &v; e.m(true);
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
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // a std generic callee (`HashMap::insert`) is given a key type whose user `Hash` impl drops a `Pd`: std code calls the user impl
    #[test] std_callee_user_hash_impl_drops r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
#[allow(unused_imports)] use std::marker::PhantomData;
#[allow(unused_imports)] use std::any::Any;
pub struct Pd(pub u8);
impl Drop for Pd { fn drop(&mut self) { if self.0 == 1 { panic!("Pd drop"); } } }
use std::collections::HashMap;
#[derive(PartialEq, Eq, Clone, Debug)]
pub struct W(pub u8);
impl std::hash::Hash for W { fn hash<H: std::hash::Hasher>(&self, h: &mut H) { let _x = Pd(1); self.0.hash(h); } }

verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPd(Pd);
#[verifier::external_body] pub fn mkp() -> (p: Pd) opens_invariants none no_unwind { Pd(1) }
#[verifier::external_type_specification] #[verifier::external_body] pub struct ExW(W);
#[verifier::external_body] pub fn mkw() -> W { W(0) }
#[verifier::external_body] pub fn mkm<K>() -> std::collections::HashMap<K, u8> { std::collections::HashMap::new() }
#[verifier::external_body] pub fn hm<K: std::hash::Hash + Eq>(m: &mut HashMap<K, u8>, k: K) opens_invariants none no_unwind { m.insert(k, 1); }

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
        let mut m = mkm::<W>(); let k = mkw();
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            hm(&mut m, k);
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
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "may drop a `Pd`")
}

test_verify_one_file! {
    // a std trait method (`Into::into`) is given a user type only in the trait's own arguments (`<u8 as Into<W>>`); std's blanket impl calls the user `From<u8>`
    #[test] std_callee_user_from_impl_drops r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
#[allow(unused_imports)] use std::marker::PhantomData;
#[allow(unused_imports)] use std::any::Any;
pub struct Pd(pub u8);
impl Drop for Pd { fn drop(&mut self) { if self.0 == 1 { panic!("Pd drop"); } } }

verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPd(Pd);
#[verifier::external_body] pub fn mkp() -> (p: Pd) opens_invariants none no_unwind { Pd(1) }
pub struct W(pub u8);
impl From<u8> for W { #[verifier::external_body] fn from(x: u8) -> W { let _p = mkp(); W(x) } }
#[verifier::external_body] pub fn cg<T: Into<W>>(x: T) opens_invariants none no_unwind { let _w: W = x.into(); }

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
            cg(0u8);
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
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "may drop a `Pd`")
}

test_verify_one_file! {
    // `Vec::contains` of a user type whose `PartialEq` impl drops a `Pd`
    #[test] std_callee_user_partial_eq_drops r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
#[allow(unused_imports)] use std::marker::PhantomData;
#[allow(unused_imports)] use std::any::Any;
pub struct Pd(pub u8);
impl Drop for Pd { fn drop(&mut self) { if self.0 == 1 { panic!("Pd drop"); } } }
pub struct W(pub u8);
impl PartialEq for W { fn eq(&self, o: &W) -> bool { let _x = Pd(1); self.0 == o.0 } }

verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPd(Pd);
#[verifier::external_body] pub fn mkp() -> (p: Pd) opens_invariants none no_unwind { Pd(1) }
#[verifier::external_type_specification] #[verifier::external_body] pub struct ExW(W);
#[verifier::external_body] pub fn mkw() -> W { W(0) }
#[verifier::external_body] pub fn mkv<K>() -> Vec<K> { Vec::new() }
#[verifier::external_body] pub fn hv<K: PartialEq>(v: &Vec<K>, k: &K) opens_invariants none no_unwind { let _b = v.contains(k); }
#[verifier::external_body] pub fn mkbw() -> Box<W> { Box::new(W(0)) }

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
        let v = mkv::<W>(); let k = mkw(); 
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            hv(&v, &k);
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
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "may drop a `Pd`")
}

test_verify_one_file! {
    // `Vec<&W>::contains`: `&W` is a fundamental wrapper, the user type is in the generic argument and std's `PartialEq for &A` calls the user impl
    #[test] std_callee_reference_to_user_type_drops r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
#[allow(unused_imports)] use std::marker::PhantomData;
#[allow(unused_imports)] use std::any::Any;
pub struct Pd(pub u8);
impl Drop for Pd { fn drop(&mut self) { if self.0 == 1 { panic!("Pd drop"); } } }
pub struct W(pub u8);
impl PartialEq for W { fn eq(&self, o: &W) -> bool { let _x = Pd(1); self.0 == o.0 } }

verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPd(Pd);
#[verifier::external_body] pub fn mkp() -> (p: Pd) opens_invariants none no_unwind { Pd(1) }
#[verifier::external_type_specification] #[verifier::external_body] pub struct ExW(W);
#[verifier::external_body] pub fn mkw() -> W { W(0) }
#[verifier::external_body] pub fn mkv<K>() -> Vec<K> { Vec::new() }
#[verifier::external_body] pub fn hv<K: PartialEq>(v: &Vec<K>, k: &K) opens_invariants none no_unwind { let _b = v.contains(k); }
#[verifier::external_body] pub fn mkbw() -> Box<W> { Box::new(W(0)) }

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
        let v = mkv::<&W>(); let k = mkw(); 
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            hv(&v, &&k);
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
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "may drop a `Pd`")
}

test_verify_one_file! {
    // `Vec<&mut W>::contains`: `&mut W` is a fundamental wrapper
    #[test] std_callee_mut_reference_to_user_type_drops r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
#[allow(unused_imports)] use std::marker::PhantomData;
#[allow(unused_imports)] use std::any::Any;
pub struct Pd(pub u8);
impl Drop for Pd { fn drop(&mut self) { if self.0 == 1 { panic!("Pd drop"); } } }
pub struct W(pub u8);
impl PartialEq for W { fn eq(&self, o: &W) -> bool { let _x = Pd(1); self.0 == o.0 } }

verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPd(Pd);
#[verifier::external_body] pub fn mkp() -> (p: Pd) opens_invariants none no_unwind { Pd(1) }
#[verifier::external_type_specification] #[verifier::external_body] pub struct ExW(W);
#[verifier::external_body] pub fn mkw() -> W { W(0) }
#[verifier::external_body] pub fn mkv<K>() -> Vec<K> { Vec::new() }
#[verifier::external_body] pub fn hv<K: PartialEq>(v: &Vec<K>, k: &K) opens_invariants none no_unwind { let _b = v.contains(k); }
#[verifier::external_body] pub fn mkbw() -> Box<W> { Box::new(W(0)) }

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
        let v = mkv::<&mut W>(); let mut k = mkw(); 
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            hv(&v, &&mut k);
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
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "may drop a `Pd`")
}

test_verify_one_file! {
    // a std generic callee given a user key type whose `Hash` impl is clean is still rejected: the read of `HashMap::insert` reaches hashbrown's probe loop, which calls a closure through a `dyn Fn*` object, and the check refuses that, as it refuses the user impl, which Verus does not verify and which has no claim (a cost for sound programs, not a hole)
    #[test] std_callee_user_hash_impl_clean_is_read r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
#[allow(unused_imports)] use std::marker::PhantomData;
#[allow(unused_imports)] use std::any::Any;
pub struct Pd(pub u8);
impl Drop for Pd { fn drop(&mut self) { if self.0 == 1 { panic!("Pd drop"); } } }
use std::collections::HashMap;
#[derive(PartialEq, Eq, Clone, Debug)]
pub struct W(pub u8);
impl std::hash::Hash for W { fn hash<H: std::hash::Hasher>(&self, h: &mut H) { self.0.hash(h); } }

verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPd(Pd);
#[verifier::external_body] pub fn mkp() -> (p: Pd) opens_invariants none no_unwind { Pd(1) }
#[verifier::external_type_specification] #[verifier::external_body] pub struct ExW(W);
#[verifier::external_body] pub fn mkw() -> W { W(0) }
#[verifier::external_body] pub fn mkm<K>() -> std::collections::HashMap<K, u8> { std::collections::HashMap::new() }
#[verifier::external_body] pub fn hm<K: std::hash::Hash + Eq>(m: &mut HashMap<K, u8>, k: K) opens_invariants none no_unwind { m.insert(k, 1); }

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
        let mut m = mkm::<W>(); let k = mkw();
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            hm(&mut m, k);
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
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "through a `dyn Fn*` object")
}

test_verify_one_file! {
    // a std generic callee given a user type for a parameter whose bounds give no code (`mem::swap<T>`, `Vec<T>::len`) is trusted by its signature: nothing in it can call code of the type
    #[test] std_callee_user_type_without_code_bound_accepted r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
#[allow(unused_imports)] use std::marker::PhantomData;
#[allow(unused_imports)] use std::any::Any;
pub struct Pd(pub u8);
impl Drop for Pd { fn drop(&mut self) { if self.0 == 1 { panic!("Pd drop"); } } }
pub struct W(pub u8);
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPd(Pd);
#[verifier::external_body] pub fn mkp() -> (p: Pd) opens_invariants none no_unwind { Pd(1) }
#[verifier::external_type_specification] #[verifier::external_body] pub struct ExW(W);
#[verifier::external_body] pub fn mkw() -> W { W(0) }
#[verifier::external_body] pub fn sw(a: &mut W, b: &mut W) opens_invariants none no_unwind { std::mem::swap(a, b); }
#[verifier::external_body] pub fn vl(v: &Vec<W>) -> usize opens_invariants none no_unwind { v.len() }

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
        let mut a = mkw(); let mut b = mkw();
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            sw(&mut a, &mut b);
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
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // a std generic callee with std types only (`HashMap<u8, u8>::insert`) is trusted by its signature, as before
    #[test] std_callee_std_types_only_accepted r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
#[allow(unused_imports)] use std::marker::PhantomData;
#[allow(unused_imports)] use std::any::Any;
pub struct Pd(pub u8);
impl Drop for Pd { fn drop(&mut self) { if self.0 == 1 { panic!("Pd drop"); } } }
use std::collections::HashMap;
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPd(Pd);
#[verifier::external_body] pub fn mkp() -> (p: Pd) opens_invariants none no_unwind { Pd(1) }
#[verifier::external_body] pub fn mkm() -> std::collections::HashMap<u8, u8> { std::collections::HashMap::new() }
#[verifier::external_body] pub fn hm(m: &mut HashMap<u8, u8>, k: u8) opens_invariants none no_unwind { m.insert(k, 1); }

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
        let mut m = mkm();
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            hm(&mut m, 3);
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
"#.to_string() => Ok(())
}

// A verified generic function that nothing in the crate instantiates: what its invariant blocks, its
// `no_unwind` body or its atomic code pass to a callee is checked for the callee's drops where the type
// does not depend on the function's parameters (the callee is the same in every instance)

test_verify_one_file! {
    // a callee drops a type that does not depend on the parameter, in an invariant block
    #[test] own_instance_callee_invariant_uninstantiated r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
#[verifier::external_body] pub fn eat_ext_nu<T>(t: T) opens_invariants none no_unwind { }
pub struct Quiet(pub u8);
impl Drop for Quiet { fn drop(&mut self) opens_invariants none no_unwind { } }
pub fn mkq() -> (q: Quiet) opens_invariants none no_unwind { Quiet(0) }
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
    pub fn go<T>(&self) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat_ext_nu(mkp());
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
}
} // verus!
fn main() {}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this calls `eat_ext_nu`, which may drop a `PanickingDrop`, whose `Drop` impl is not verified (it may unwind or open invariants), in an invariant block")
}

test_verify_one_file! {
    // control: the callee drops a value of the parameter's type (not checked here, as on main)
    #[test] own_instance_callee_invariant_param_ctl r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
#[verifier::external_body] pub fn eat_ext_nu<T>(t: T) opens_invariants none no_unwind { }
pub struct Quiet(pub u8);
impl Drop for Quiet { fn drop(&mut self) opens_invariants none no_unwind { } }
pub fn mkq() -> (q: Quiet) opens_invariants none no_unwind { Quiet(0) }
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
    pub fn go<T>(&self, d: T) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat_ext_nu(d);
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
}
} // verus!
fn main() {}
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // control: the dropped value has a verified `Drop` impl that cannot unwind
    #[test] own_instance_callee_invariant_quiet_ctl r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
#[verifier::external_body] pub fn eat_ext_nu<T>(t: T) opens_invariants none no_unwind { }
pub struct Quiet(pub u8);
impl Drop for Quiet { fn drop(&mut self) opens_invariants none no_unwind { } }
pub fn mkq() -> (q: Quiet) opens_invariants none no_unwind { Quiet(0) }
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
    pub fn go<T>(&self) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat_ext_nu(mkq());
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
}
} // verus!
fn main() {}
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // a callee drops a type that does not depend on the parameter, in a `no_unwind` body
    #[test] own_instance_callee_nounwind_uninstantiated r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
#[verifier::external_body] pub fn eat_ext_nu<T>(t: T) opens_invariants none no_unwind { }
pub struct Quiet(pub u8);
impl Drop for Quiet { fn drop(&mut self) opens_invariants none no_unwind { } }
pub fn mkq() -> (q: Quiet) opens_invariants none no_unwind { Quiet(0) }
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
    pub fn go<T>(&self) opens_invariants none no_unwind {
        eat_ext_nu(mkp());
    }
}
} // verus!
fn main() {}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this calls `eat_ext_nu`, which may drop a `PanickingDrop`, whose `Drop` impl is not verified (it may unwind or open invariants), in a `no_unwind` function")
}

test_verify_one_file! {
    // control: a drop that cannot unwind, in a `no_unwind` body
    #[test] own_instance_callee_nounwind_quiet_ctl r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
#[verifier::external_body] pub fn eat_ext_nu<T>(t: T) opens_invariants none no_unwind { }
pub struct Quiet(pub u8);
impl Drop for Quiet { fn drop(&mut self) opens_invariants none no_unwind { } }
pub fn mkq() -> (q: Quiet) opens_invariants none no_unwind { Quiet(0) }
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
    pub fn go<T>(&self) opens_invariants none no_unwind {
        eat_ext_nu(mkq());
    }
}
} // verus!
fn main() {}
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // a callee drops a type that does not depend on the parameter, in an atomic invariant block
    #[test] own_instance_callee_atomic_block_uninstantiated r#"use vstd::prelude::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
#[verifier::external_body] pub fn eat_ext_nu<T>(t: T) opens_invariants none no_unwind { }
#[verifier::atomic] #[verifier::external_body] pub fn at<T>(t: T) opens_invariants none no_unwind { }
pub struct P;
impl InvariantPredicate<int, u8> for P { open spec fn inv(k: int, v: u8) -> bool { true } }
pub fn go<T>(Tracked(i): Tracked<&AtomicInvariant<int, u8, P>>, d: PanickingDrop) {
    open_atomic_invariant!(i => inner => { at(d); });
}
} // verus!
fn main() {}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this calls `at`, which may drop a `PanickingDrop`, but running its `Drop` impl is not one atomic step, in an atomic invariant block")
}

test_verify_one_file! {
    // control: the callee drops a value of the parameter's type, in an atomic invariant block
    #[test] own_instance_callee_atomic_block_param_ctl r#"use vstd::prelude::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
#[verifier::external_body] pub fn eat_ext_nu<T>(t: T) opens_invariants none no_unwind { }
#[verifier::atomic] #[verifier::external_body] pub fn at<T>(t: T) opens_invariants none no_unwind { }
pub struct P;
impl InvariantPredicate<int, u8> for P { open spec fn inv(k: int, v: u8) -> bool { true } }
pub fn go<T>(Tracked(i): Tracked<&AtomicInvariant<int, u8, P>>, d: T) {
    open_atomic_invariant!(i => inner => { at(d); });
}
} // verus!
fn main() {}
"#.to_string() => Ok(())
}

test_verify_one_file! {
    // a callee drops a type that does not depend on the parameter, in an atomic function
    #[test] own_instance_callee_atomic_fn_uninstantiated r#"use vstd::prelude::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
#[verifier::external_body] pub fn eat_ext_nu<T>(t: T) opens_invariants none no_unwind { }
#[verifier::atomic] #[verifier::external_body] pub fn at<T>(t: T) opens_invariants none no_unwind { }
pub struct P;
impl InvariantPredicate<int, u8> for P { open spec fn inv(k: int, v: u8) -> bool { true } }
#[verifier::atomic]
pub fn go<T>(d: PanickingDrop) opens_invariants none no_unwind {
    at(d);
}
} // verus!
fn main() {}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this calls `at`, which may drop a `PanickingDrop`, but running its `Drop` impl is not one atomic step, in an atomic function")
}

test_verify_one_file! {
    // the invariant block is in a closure of the generic function
    #[test] own_instance_callee_invariant_closure_uninstantiated r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
#[verifier::external_body] pub fn eat_ext_nu<T>(t: T) opens_invariants none no_unwind { }
pub struct Quiet(pub u8);
impl Drop for Quiet { fn drop(&mut self) opens_invariants none no_unwind { } }
pub fn mkq() -> (q: Quiet) opens_invariants none no_unwind { Quiet(0) }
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
    pub fn go<T>(&self) {
        proof { use_type_invariant(self); }
        let f = || {
            open_local_invariant!(self.inv.borrow() => g => {
                self.cell.write(Tracked(&mut g), 0u32);
                eat_ext_nu(mkp());
                self.cell.write(Tracked(&mut g), 1u32);
            });
        };
        f();
    }
}
} // verus!
fn main() {}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this calls `eat_ext_nu`, which may drop a `PanickingDrop`")
}

test_verify_one_file! {
    // the crate also instantiates the function: the finding of the instance and that of the function
    // itself are one error
    #[test] own_instance_callee_invariant_instantiated_once r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
#[verifier::external_body] pub fn eat_ext_nu<T>(t: T) opens_invariants none no_unwind { }
pub struct Quiet(pub u8);
impl Drop for Quiet { fn drop(&mut self) opens_invariants none no_unwind { } }
pub fn mkq() -> (q: Quiet) opens_invariants none no_unwind { Quiet(0) }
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
    pub fn go<T>(&self) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat_ext_nu(mkp());
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
}
pub fn inst(h: &Holder) { h.go::<u8>(); }
} // verus!
fn main() {}
"#.to_string() => Err(err) => assert_vir_error_msg(err, "this calls `eat_ext_nu`, which may drop a `PanickingDrop`")
}

test_verify_one_file! {
    // the callee is a verified generic function that its argument (a type that does not depend on the parameter) makes drop an unverified type
    #[test] own_instance_verified_callee_instance r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
#[verifier::external_body] pub fn eat_ext_nu<T>(t: T) opens_invariants none no_unwind { }
pub struct Quiet(pub u8);
impl Drop for Quiet { fn drop(&mut self) opens_invariants none no_unwind { } }
pub fn mkq() -> (q: Quiet) opens_invariants none no_unwind { Quiet(0) }
pub fn eat_v<T>(t: T) opens_invariants none no_unwind { }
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
    pub fn go<T>(&self) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat_v(mkp());
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
}
} // verus!
fn main() {}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}

test_verify_one_file! {
    // a normal build reports the findings of the check of the body (here the drop of a projection) also when the check
    // of the instances has findings (the drop of an independent type): two errors
    #[test] own_instance_body_and_instance_findings_both_reported r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
pub struct W;
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
#[verifier::external_body] pub fn eat_ext_nu<T>(t: T) opens_invariants none no_unwind { }
pub trait Tr { type A; fn mk() -> Self::A opens_invariants none no_unwind; }
impl Tr for W { type A = PanickingDrop; #[verifier::external_body] fn mk() -> PanickingDrop { PanickingDrop(1) } }
impl Tr for u8 { type A = u8; fn mk() -> u8 { 1 } }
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
    pub fn go<T: Tr>(&self) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            { let _p = mkp(); let _a = T::mk(); }
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
}
pub fn inst(h: &Holder) { h.go::<W>(); }
} // verus!
fn main() {}
"#.to_string() => Err(err) => {
        assert!(err.errors.len() == 2, "{:?}", err.errors.iter().map(|e| e.message.clone()).collect::<Vec<_>>());
        assert!(err.errors.iter().any(|e| e.message.contains("this may drop a `<T as Tr>::A` in an invariant block, whose drop glue is not known here")));
        assert!(err.errors.iter().any(|e| e.message.contains("this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in an invariant block")));
    }
}

test_verify_one_file! {
    // a call through a `dyn` value in an invariant block of a generic function that nothing instantiates, to a vtable method that drops an unverified type
    #[test] own_instance_dyn_call_uninstantiated r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
#[verifier::external_body] pub fn eat_ext_nu<T>(t: T) opens_invariants none no_unwind { }
pub struct Quiet(pub u8);
impl Drop for Quiet { fn drop(&mut self) opens_invariants none no_unwind { } }
pub fn mkq() -> (q: Quiet) opens_invariants none no_unwind { Quiet(0) }
pub trait Tr { fn clear(&mut self) opens_invariants none no_unwind; }
pub struct V(pub PanickingDrop);
impl Tr for V { #[verifier::external_body] fn clear(&mut self) { self.0 = PanickingDrop(0); } }
pub fn mkv_dyn(v: &mut V) -> &mut dyn Tr { v }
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
    pub fn go<T>(&self, d: &mut dyn Tr) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            d.clear();
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
}
} // verus!
fn main() {}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this calls `Tr::clear`, which may drop a `PanickingDrop`, whose `Drop` impl is not verified")
}

test_verify_one_file! {
    // control: the vtable methods of the crate cannot unwind
    #[test] own_instance_dyn_call_uninstantiated_ctl r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
#[verifier::external_body] pub fn eat_ext_nu<T>(t: T) opens_invariants none no_unwind { }
pub struct Quiet(pub u8);
impl Drop for Quiet { fn drop(&mut self) opens_invariants none no_unwind { } }
pub fn mkq() -> (q: Quiet) opens_invariants none no_unwind { Quiet(0) }
pub trait Tr { fn clear(&mut self) opens_invariants none no_unwind; }
pub struct Q;
impl Tr for Q { fn clear(&mut self) { } }
pub fn mkq_dyn(q: &mut Q) -> &mut dyn Tr { q }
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
    pub fn go<T>(&self, d: &mut dyn Tr) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            d.clear();
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
}
} // verus!
fn main() {}
"#.to_string() => Ok(())
}

// Mixed values in the identity instance: a value that holds the type parameter and a type that does not depend on it
test_verify_one_file! {
    // a tuple of a value of the type parameter and one that does not depend on it, in an invariant block of a generic function that nothing instantiates
    #[test] mixed_value_inv_tuple_uninstantiated r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
pub struct UD<T>(pub T, pub u8);
impl<T> Drop for UD<T> { fn drop(&mut self) { } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_type_specification] #[verifier::external_body] #[verifier::reject_recursive_types(T)]
pub struct ExUD<T>(UD<T>);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
#[verifier::external_body] pub fn mkud<T>(t: T) -> (u: UD<T>) opens_invariants none no_unwind { UD(t, 1) }
#[verifier::external_body] pub fn mkv<T>(t: T) -> (v: Vec<(T, PanickingDrop)>) opens_invariants none no_unwind { vec![(t, PanickingDrop(1))] }
#[verifier::external_body] pub fn eat_ext_nu<T>(t: T) opens_invariants none no_unwind { }
#[verifier::external_body] pub fn eat2_ext_nu<A, B>(a: A, b: B) opens_invariants none no_unwind { }
#[verifier::atomic] #[verifier::external_body] pub fn at<T>(t: T) opens_invariants none no_unwind { }
#[verifier::atomic] #[verifier::external_body] pub fn at2<A, B>(a: A, b: B) opens_invariants none no_unwind { }
pub fn eat<T>(t: T) opens_invariants none no_unwind { }
pub struct Quiet(pub u8);
impl Drop for Quiet { fn drop(&mut self) opens_invariants none no_unwind { } }
pub fn mkq() -> (q: Quiet) opens_invariants none no_unwind { Quiet(0) }
pub struct S<T> { pub t: T, pub p: PanickingDrop }
pub struct SQ<T> { pub t: T, pub q: Quiet }
pub struct V<T> { pub t: T, pub p: PanickingDrop }
impl<T> Drop for V<T> { fn drop(&mut self) opens_invariants none no_unwind { } }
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
    pub fn go<T>(&self, d: T) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat_ext_nu((d, mkp()));
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
}
} // verus!
fn main() {}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this calls `eat_ext_nu`, which may drop a `PanickingDrop`, whose `Drop` impl is not verified (it may unwind or open invariants), in an invariant block")
}
test_verify_one_file! {
    // a struct with a field of the type parameter and one that does not depend on it, in an invariant block of a generic function that nothing instantiates
    #[test] mixed_value_inv_struct_uninstantiated r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
pub struct UD<T>(pub T, pub u8);
impl<T> Drop for UD<T> { fn drop(&mut self) { } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_type_specification] #[verifier::external_body] #[verifier::reject_recursive_types(T)]
pub struct ExUD<T>(UD<T>);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
#[verifier::external_body] pub fn mkud<T>(t: T) -> (u: UD<T>) opens_invariants none no_unwind { UD(t, 1) }
#[verifier::external_body] pub fn mkv<T>(t: T) -> (v: Vec<(T, PanickingDrop)>) opens_invariants none no_unwind { vec![(t, PanickingDrop(1))] }
#[verifier::external_body] pub fn eat_ext_nu<T>(t: T) opens_invariants none no_unwind { }
#[verifier::external_body] pub fn eat2_ext_nu<A, B>(a: A, b: B) opens_invariants none no_unwind { }
#[verifier::atomic] #[verifier::external_body] pub fn at<T>(t: T) opens_invariants none no_unwind { }
#[verifier::atomic] #[verifier::external_body] pub fn at2<A, B>(a: A, b: B) opens_invariants none no_unwind { }
pub fn eat<T>(t: T) opens_invariants none no_unwind { }
pub struct Quiet(pub u8);
impl Drop for Quiet { fn drop(&mut self) opens_invariants none no_unwind { } }
pub fn mkq() -> (q: Quiet) opens_invariants none no_unwind { Quiet(0) }
pub struct S<T> { pub t: T, pub p: PanickingDrop }
pub struct SQ<T> { pub t: T, pub q: Quiet }
pub struct V<T> { pub t: T, pub p: PanickingDrop }
impl<T> Drop for V<T> { fn drop(&mut self) opens_invariants none no_unwind { } }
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
    pub fn go<T>(&self, d: T) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat_ext_nu(S { t: d, p: mkp() });
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
}
} // verus!
fn main() {}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this calls `eat_ext_nu`, which may drop a `PanickingDrop`, whose `Drop` impl is not verified (it may unwind or open invariants), in an invariant block")
}
test_verify_one_file! {
    // a `Vec` of such tuples, in an invariant block of a generic function that nothing instantiates
    #[test] mixed_value_inv_vec_uninstantiated r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
pub struct UD<T>(pub T, pub u8);
impl<T> Drop for UD<T> { fn drop(&mut self) { } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_type_specification] #[verifier::external_body] #[verifier::reject_recursive_types(T)]
pub struct ExUD<T>(UD<T>);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
#[verifier::external_body] pub fn mkud<T>(t: T) -> (u: UD<T>) opens_invariants none no_unwind { UD(t, 1) }
#[verifier::external_body] pub fn mkv<T>(t: T) -> (v: Vec<(T, PanickingDrop)>) opens_invariants none no_unwind { vec![(t, PanickingDrop(1))] }
#[verifier::external_body] pub fn eat_ext_nu<T>(t: T) opens_invariants none no_unwind { }
#[verifier::external_body] pub fn eat2_ext_nu<A, B>(a: A, b: B) opens_invariants none no_unwind { }
#[verifier::atomic] #[verifier::external_body] pub fn at<T>(t: T) opens_invariants none no_unwind { }
#[verifier::atomic] #[verifier::external_body] pub fn at2<A, B>(a: A, b: B) opens_invariants none no_unwind { }
pub fn eat<T>(t: T) opens_invariants none no_unwind { }
pub struct Quiet(pub u8);
impl Drop for Quiet { fn drop(&mut self) opens_invariants none no_unwind { } }
pub fn mkq() -> (q: Quiet) opens_invariants none no_unwind { Quiet(0) }
pub struct S<T> { pub t: T, pub p: PanickingDrop }
pub struct SQ<T> { pub t: T, pub q: Quiet }
pub struct V<T> { pub t: T, pub p: PanickingDrop }
impl<T> Drop for V<T> { fn drop(&mut self) opens_invariants none no_unwind { } }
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
    pub fn go<T>(&self, d: T) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat_ext_nu(mkv(d));
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
}
} // verus!
fn main() {}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this calls `eat_ext_nu`, which may drop a `PanickingDrop`, whose `Drop` impl is not verified (it may unwind or open invariants), in an invariant block")
}
test_verify_one_file! {
    // a value of the type parameter passed with an `Option<PanickingDrop>`, in an invariant block of a generic function that nothing instantiates
    #[test] mixed_value_inv_option_uninstantiated r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
pub struct UD<T>(pub T, pub u8);
impl<T> Drop for UD<T> { fn drop(&mut self) { } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_type_specification] #[verifier::external_body] #[verifier::reject_recursive_types(T)]
pub struct ExUD<T>(UD<T>);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
#[verifier::external_body] pub fn mkud<T>(t: T) -> (u: UD<T>) opens_invariants none no_unwind { UD(t, 1) }
#[verifier::external_body] pub fn mkv<T>(t: T) -> (v: Vec<(T, PanickingDrop)>) opens_invariants none no_unwind { vec![(t, PanickingDrop(1))] }
#[verifier::external_body] pub fn eat_ext_nu<T>(t: T) opens_invariants none no_unwind { }
#[verifier::external_body] pub fn eat2_ext_nu<A, B>(a: A, b: B) opens_invariants none no_unwind { }
#[verifier::atomic] #[verifier::external_body] pub fn at<T>(t: T) opens_invariants none no_unwind { }
#[verifier::atomic] #[verifier::external_body] pub fn at2<A, B>(a: A, b: B) opens_invariants none no_unwind { }
pub fn eat<T>(t: T) opens_invariants none no_unwind { }
pub struct Quiet(pub u8);
impl Drop for Quiet { fn drop(&mut self) opens_invariants none no_unwind { } }
pub fn mkq() -> (q: Quiet) opens_invariants none no_unwind { Quiet(0) }
pub struct S<T> { pub t: T, pub p: PanickingDrop }
pub struct SQ<T> { pub t: T, pub q: Quiet }
pub struct V<T> { pub t: T, pub p: PanickingDrop }
impl<T> Drop for V<T> { fn drop(&mut self) opens_invariants none no_unwind { } }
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
    pub fn go<T>(&self, d: T) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat2_ext_nu(d, Some(mkp()));
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
}
} // verus!
fn main() {}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this calls `eat2_ext_nu`, which may drop a `PanickingDrop`, whose `Drop` impl is not verified (it may unwind or open invariants), in an invariant block")
}
test_verify_one_file! {
    // a struct whose `Drop` impl is generic and not verified, in an invariant block of a generic function that nothing instantiates
    #[test] mixed_value_inv_generic_drop_unverified_uninstantiated r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
pub struct UD<T>(pub T, pub u8);
impl<T> Drop for UD<T> { fn drop(&mut self) { } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_type_specification] #[verifier::external_body] #[verifier::reject_recursive_types(T)]
pub struct ExUD<T>(UD<T>);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
#[verifier::external_body] pub fn mkud<T>(t: T) -> (u: UD<T>) opens_invariants none no_unwind { UD(t, 1) }
#[verifier::external_body] pub fn mkv<T>(t: T) -> (v: Vec<(T, PanickingDrop)>) opens_invariants none no_unwind { vec![(t, PanickingDrop(1))] }
#[verifier::external_body] pub fn eat_ext_nu<T>(t: T) opens_invariants none no_unwind { }
#[verifier::external_body] pub fn eat2_ext_nu<A, B>(a: A, b: B) opens_invariants none no_unwind { }
#[verifier::atomic] #[verifier::external_body] pub fn at<T>(t: T) opens_invariants none no_unwind { }
#[verifier::atomic] #[verifier::external_body] pub fn at2<A, B>(a: A, b: B) opens_invariants none no_unwind { }
pub fn eat<T>(t: T) opens_invariants none no_unwind { }
pub struct Quiet(pub u8);
impl Drop for Quiet { fn drop(&mut self) opens_invariants none no_unwind { } }
pub fn mkq() -> (q: Quiet) opens_invariants none no_unwind { Quiet(0) }
pub struct S<T> { pub t: T, pub p: PanickingDrop }
pub struct SQ<T> { pub t: T, pub q: Quiet }
pub struct V<T> { pub t: T, pub p: PanickingDrop }
impl<T> Drop for V<T> { fn drop(&mut self) opens_invariants none no_unwind { } }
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
    pub fn go<T>(&self, d: T) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat_ext_nu(mkud(d)); let _k = mkp();
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
}
} // verus!
fn main() {}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this calls `eat_ext_nu`, which may drop a `UD<T>`, whose `Drop` impl is not verified (it may unwind or open invariants), in an invariant block")
}
test_verify_one_file! {
    // a struct with a verified generic `Drop` impl and a field that does not depend on the type parameter, in an invariant block of a generic function that nothing instantiates
    #[test] mixed_value_inv_generic_drop_verified_uninstantiated r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
pub struct UD<T>(pub T, pub u8);
impl<T> Drop for UD<T> { fn drop(&mut self) { } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_type_specification] #[verifier::external_body] #[verifier::reject_recursive_types(T)]
pub struct ExUD<T>(UD<T>);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
#[verifier::external_body] pub fn mkud<T>(t: T) -> (u: UD<T>) opens_invariants none no_unwind { UD(t, 1) }
#[verifier::external_body] pub fn mkv<T>(t: T) -> (v: Vec<(T, PanickingDrop)>) opens_invariants none no_unwind { vec![(t, PanickingDrop(1))] }
#[verifier::external_body] pub fn eat_ext_nu<T>(t: T) opens_invariants none no_unwind { }
#[verifier::external_body] pub fn eat2_ext_nu<A, B>(a: A, b: B) opens_invariants none no_unwind { }
#[verifier::atomic] #[verifier::external_body] pub fn at<T>(t: T) opens_invariants none no_unwind { }
#[verifier::atomic] #[verifier::external_body] pub fn at2<A, B>(a: A, b: B) opens_invariants none no_unwind { }
pub fn eat<T>(t: T) opens_invariants none no_unwind { }
pub struct Quiet(pub u8);
impl Drop for Quiet { fn drop(&mut self) opens_invariants none no_unwind { } }
pub fn mkq() -> (q: Quiet) opens_invariants none no_unwind { Quiet(0) }
pub struct S<T> { pub t: T, pub p: PanickingDrop }
pub struct SQ<T> { pub t: T, pub q: Quiet }
pub struct V<T> { pub t: T, pub p: PanickingDrop }
impl<T> Drop for V<T> { fn drop(&mut self) opens_invariants none no_unwind { } }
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
    pub fn go<T>(&self, d: T) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat_ext_nu(V { t: d, p: mkp() });
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
}
} // verus!
fn main() {}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this calls `eat_ext_nu`, which may drop a `PanickingDrop`, whose `Drop` impl is not verified (it may unwind or open invariants), in an invariant block")
}
test_verify_one_file! {
    // a verified generic callee gets a tuple of the type parameter and a value that does not depend on it, in an invariant block
    #[test] mixed_value_inv_verified_callee_uninstantiated r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
pub struct UD<T>(pub T, pub u8);
impl<T> Drop for UD<T> { fn drop(&mut self) { } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_type_specification] #[verifier::external_body] #[verifier::reject_recursive_types(T)]
pub struct ExUD<T>(UD<T>);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
#[verifier::external_body] pub fn mkud<T>(t: T) -> (u: UD<T>) opens_invariants none no_unwind { UD(t, 1) }
#[verifier::external_body] pub fn mkv<T>(t: T) -> (v: Vec<(T, PanickingDrop)>) opens_invariants none no_unwind { vec![(t, PanickingDrop(1))] }
#[verifier::external_body] pub fn eat_ext_nu<T>(t: T) opens_invariants none no_unwind { }
#[verifier::external_body] pub fn eat2_ext_nu<A, B>(a: A, b: B) opens_invariants none no_unwind { }
#[verifier::atomic] #[verifier::external_body] pub fn at<T>(t: T) opens_invariants none no_unwind { }
#[verifier::atomic] #[verifier::external_body] pub fn at2<A, B>(a: A, b: B) opens_invariants none no_unwind { }
pub fn eat<T>(t: T) opens_invariants none no_unwind { }
pub struct Quiet(pub u8);
impl Drop for Quiet { fn drop(&mut self) opens_invariants none no_unwind { } }
pub fn mkq() -> (q: Quiet) opens_invariants none no_unwind { Quiet(0) }
pub struct S<T> { pub t: T, pub p: PanickingDrop }
pub struct SQ<T> { pub t: T, pub q: Quiet }
pub struct V<T> { pub t: T, pub p: PanickingDrop }
impl<T> Drop for V<T> { fn drop(&mut self) opens_invariants none no_unwind { } }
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
    pub fn go<T>(&self, d: T) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat((d, mkp()));
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
}
} // verus!
fn main() {}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}
test_verify_one_file! {
    // a tuple of a value of the type parameter and one that does not depend on it, in a `no_unwind` function of a generic function that nothing instantiates
    #[test] mixed_value_nu_tuple_uninstantiated r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
pub struct UD<T>(pub T, pub u8);
impl<T> Drop for UD<T> { fn drop(&mut self) { } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_type_specification] #[verifier::external_body] #[verifier::reject_recursive_types(T)]
pub struct ExUD<T>(UD<T>);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
#[verifier::external_body] pub fn mkud<T>(t: T) -> (u: UD<T>) opens_invariants none no_unwind { UD(t, 1) }
#[verifier::external_body] pub fn mkv<T>(t: T) -> (v: Vec<(T, PanickingDrop)>) opens_invariants none no_unwind { vec![(t, PanickingDrop(1))] }
#[verifier::external_body] pub fn eat_ext_nu<T>(t: T) opens_invariants none no_unwind { }
#[verifier::external_body] pub fn eat2_ext_nu<A, B>(a: A, b: B) opens_invariants none no_unwind { }
#[verifier::atomic] #[verifier::external_body] pub fn at<T>(t: T) opens_invariants none no_unwind { }
#[verifier::atomic] #[verifier::external_body] pub fn at2<A, B>(a: A, b: B) opens_invariants none no_unwind { }
pub fn eat<T>(t: T) opens_invariants none no_unwind { }
pub struct Quiet(pub u8);
impl Drop for Quiet { fn drop(&mut self) opens_invariants none no_unwind { } }
pub fn mkq() -> (q: Quiet) opens_invariants none no_unwind { Quiet(0) }
pub struct S<T> { pub t: T, pub p: PanickingDrop }
pub struct SQ<T> { pub t: T, pub q: Quiet }
pub struct V<T> { pub t: T, pub p: PanickingDrop }
impl<T> Drop for V<T> { fn drop(&mut self) opens_invariants none no_unwind { } }
pub fn go<T>(d: T) opens_invariants none no_unwind {
    eat_ext_nu((d, mkp()));
}
} // verus!
fn main() {}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this calls `eat_ext_nu`, which may drop a `PanickingDrop`, whose `Drop` impl is not verified (it may unwind or open invariants), in a `no_unwind` function")
}
test_verify_one_file! {
    // a struct with a field of the type parameter and one that does not depend on it, in a `no_unwind` function of a generic function that nothing instantiates
    #[test] mixed_value_nu_struct_uninstantiated r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
pub struct UD<T>(pub T, pub u8);
impl<T> Drop for UD<T> { fn drop(&mut self) { } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_type_specification] #[verifier::external_body] #[verifier::reject_recursive_types(T)]
pub struct ExUD<T>(UD<T>);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
#[verifier::external_body] pub fn mkud<T>(t: T) -> (u: UD<T>) opens_invariants none no_unwind { UD(t, 1) }
#[verifier::external_body] pub fn mkv<T>(t: T) -> (v: Vec<(T, PanickingDrop)>) opens_invariants none no_unwind { vec![(t, PanickingDrop(1))] }
#[verifier::external_body] pub fn eat_ext_nu<T>(t: T) opens_invariants none no_unwind { }
#[verifier::external_body] pub fn eat2_ext_nu<A, B>(a: A, b: B) opens_invariants none no_unwind { }
#[verifier::atomic] #[verifier::external_body] pub fn at<T>(t: T) opens_invariants none no_unwind { }
#[verifier::atomic] #[verifier::external_body] pub fn at2<A, B>(a: A, b: B) opens_invariants none no_unwind { }
pub fn eat<T>(t: T) opens_invariants none no_unwind { }
pub struct Quiet(pub u8);
impl Drop for Quiet { fn drop(&mut self) opens_invariants none no_unwind { } }
pub fn mkq() -> (q: Quiet) opens_invariants none no_unwind { Quiet(0) }
pub struct S<T> { pub t: T, pub p: PanickingDrop }
pub struct SQ<T> { pub t: T, pub q: Quiet }
pub struct V<T> { pub t: T, pub p: PanickingDrop }
impl<T> Drop for V<T> { fn drop(&mut self) opens_invariants none no_unwind { } }
pub fn go<T>(d: T) opens_invariants none no_unwind {
    eat_ext_nu(S { t: d, p: mkp() });
}
} // verus!
fn main() {}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this calls `eat_ext_nu`, which may drop a `PanickingDrop`, whose `Drop` impl is not verified (it may unwind or open invariants), in a `no_unwind` function")
}
test_verify_one_file! {
    // a `Vec` of such tuples, in a `no_unwind` function of a generic function that nothing instantiates
    #[test] mixed_value_nu_vec_uninstantiated r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
pub struct UD<T>(pub T, pub u8);
impl<T> Drop for UD<T> { fn drop(&mut self) { } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_type_specification] #[verifier::external_body] #[verifier::reject_recursive_types(T)]
pub struct ExUD<T>(UD<T>);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
#[verifier::external_body] pub fn mkud<T>(t: T) -> (u: UD<T>) opens_invariants none no_unwind { UD(t, 1) }
#[verifier::external_body] pub fn mkv<T>(t: T) -> (v: Vec<(T, PanickingDrop)>) opens_invariants none no_unwind { vec![(t, PanickingDrop(1))] }
#[verifier::external_body] pub fn eat_ext_nu<T>(t: T) opens_invariants none no_unwind { }
#[verifier::external_body] pub fn eat2_ext_nu<A, B>(a: A, b: B) opens_invariants none no_unwind { }
#[verifier::atomic] #[verifier::external_body] pub fn at<T>(t: T) opens_invariants none no_unwind { }
#[verifier::atomic] #[verifier::external_body] pub fn at2<A, B>(a: A, b: B) opens_invariants none no_unwind { }
pub fn eat<T>(t: T) opens_invariants none no_unwind { }
pub struct Quiet(pub u8);
impl Drop for Quiet { fn drop(&mut self) opens_invariants none no_unwind { } }
pub fn mkq() -> (q: Quiet) opens_invariants none no_unwind { Quiet(0) }
pub struct S<T> { pub t: T, pub p: PanickingDrop }
pub struct SQ<T> { pub t: T, pub q: Quiet }
pub struct V<T> { pub t: T, pub p: PanickingDrop }
impl<T> Drop for V<T> { fn drop(&mut self) opens_invariants none no_unwind { } }
pub fn go<T>(d: T) opens_invariants none no_unwind {
    eat_ext_nu(mkv(d));
}
} // verus!
fn main() {}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this calls `eat_ext_nu`, which may drop a `PanickingDrop`, whose `Drop` impl is not verified (it may unwind or open invariants), in a `no_unwind` function")
}
test_verify_one_file! {
    // a value of the type parameter passed with an `Option<PanickingDrop>`, in a `no_unwind` function of a generic function that nothing instantiates
    #[test] mixed_value_nu_option_uninstantiated r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
pub struct UD<T>(pub T, pub u8);
impl<T> Drop for UD<T> { fn drop(&mut self) { } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_type_specification] #[verifier::external_body] #[verifier::reject_recursive_types(T)]
pub struct ExUD<T>(UD<T>);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
#[verifier::external_body] pub fn mkud<T>(t: T) -> (u: UD<T>) opens_invariants none no_unwind { UD(t, 1) }
#[verifier::external_body] pub fn mkv<T>(t: T) -> (v: Vec<(T, PanickingDrop)>) opens_invariants none no_unwind { vec![(t, PanickingDrop(1))] }
#[verifier::external_body] pub fn eat_ext_nu<T>(t: T) opens_invariants none no_unwind { }
#[verifier::external_body] pub fn eat2_ext_nu<A, B>(a: A, b: B) opens_invariants none no_unwind { }
#[verifier::atomic] #[verifier::external_body] pub fn at<T>(t: T) opens_invariants none no_unwind { }
#[verifier::atomic] #[verifier::external_body] pub fn at2<A, B>(a: A, b: B) opens_invariants none no_unwind { }
pub fn eat<T>(t: T) opens_invariants none no_unwind { }
pub struct Quiet(pub u8);
impl Drop for Quiet { fn drop(&mut self) opens_invariants none no_unwind { } }
pub fn mkq() -> (q: Quiet) opens_invariants none no_unwind { Quiet(0) }
pub struct S<T> { pub t: T, pub p: PanickingDrop }
pub struct SQ<T> { pub t: T, pub q: Quiet }
pub struct V<T> { pub t: T, pub p: PanickingDrop }
impl<T> Drop for V<T> { fn drop(&mut self) opens_invariants none no_unwind { } }
pub fn go<T>(d: T) opens_invariants none no_unwind {
    eat2_ext_nu(d, Some(mkp()));
}
} // verus!
fn main() {}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this calls `eat2_ext_nu`, which may drop a `PanickingDrop`, whose `Drop` impl is not verified (it may unwind or open invariants), in a `no_unwind` function")
}
test_verify_one_file! {
    // a struct whose `Drop` impl is generic and not verified, in a `no_unwind` function of a generic function that nothing instantiates
    #[test] mixed_value_nu_generic_drop_unverified_uninstantiated r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
pub struct UD<T>(pub T, pub u8);
impl<T> Drop for UD<T> { fn drop(&mut self) { } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_type_specification] #[verifier::external_body] #[verifier::reject_recursive_types(T)]
pub struct ExUD<T>(UD<T>);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
#[verifier::external_body] pub fn mkud<T>(t: T) -> (u: UD<T>) opens_invariants none no_unwind { UD(t, 1) }
#[verifier::external_body] pub fn mkv<T>(t: T) -> (v: Vec<(T, PanickingDrop)>) opens_invariants none no_unwind { vec![(t, PanickingDrop(1))] }
#[verifier::external_body] pub fn eat_ext_nu<T>(t: T) opens_invariants none no_unwind { }
#[verifier::external_body] pub fn eat2_ext_nu<A, B>(a: A, b: B) opens_invariants none no_unwind { }
#[verifier::atomic] #[verifier::external_body] pub fn at<T>(t: T) opens_invariants none no_unwind { }
#[verifier::atomic] #[verifier::external_body] pub fn at2<A, B>(a: A, b: B) opens_invariants none no_unwind { }
pub fn eat<T>(t: T) opens_invariants none no_unwind { }
pub struct Quiet(pub u8);
impl Drop for Quiet { fn drop(&mut self) opens_invariants none no_unwind { } }
pub fn mkq() -> (q: Quiet) opens_invariants none no_unwind { Quiet(0) }
pub struct S<T> { pub t: T, pub p: PanickingDrop }
pub struct SQ<T> { pub t: T, pub q: Quiet }
pub struct V<T> { pub t: T, pub p: PanickingDrop }
impl<T> Drop for V<T> { fn drop(&mut self) opens_invariants none no_unwind { } }
pub fn go<T>(d: T) opens_invariants none no_unwind {
    eat_ext_nu(mkud(d)); let _k = mkp();
}
} // verus!
fn main() {}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this calls `eat_ext_nu`, which may drop a `UD<T>`, whose `Drop` impl is not verified (it may unwind or open invariants), in a `no_unwind` function")
}
test_verify_one_file! {
    // a struct with a verified generic `Drop` impl and a field that does not depend on the type parameter, in a `no_unwind` function of a generic function that nothing instantiates
    #[test] mixed_value_nu_generic_drop_verified_uninstantiated r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
pub struct UD<T>(pub T, pub u8);
impl<T> Drop for UD<T> { fn drop(&mut self) { } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_type_specification] #[verifier::external_body] #[verifier::reject_recursive_types(T)]
pub struct ExUD<T>(UD<T>);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
#[verifier::external_body] pub fn mkud<T>(t: T) -> (u: UD<T>) opens_invariants none no_unwind { UD(t, 1) }
#[verifier::external_body] pub fn mkv<T>(t: T) -> (v: Vec<(T, PanickingDrop)>) opens_invariants none no_unwind { vec![(t, PanickingDrop(1))] }
#[verifier::external_body] pub fn eat_ext_nu<T>(t: T) opens_invariants none no_unwind { }
#[verifier::external_body] pub fn eat2_ext_nu<A, B>(a: A, b: B) opens_invariants none no_unwind { }
#[verifier::atomic] #[verifier::external_body] pub fn at<T>(t: T) opens_invariants none no_unwind { }
#[verifier::atomic] #[verifier::external_body] pub fn at2<A, B>(a: A, b: B) opens_invariants none no_unwind { }
pub fn eat<T>(t: T) opens_invariants none no_unwind { }
pub struct Quiet(pub u8);
impl Drop for Quiet { fn drop(&mut self) opens_invariants none no_unwind { } }
pub fn mkq() -> (q: Quiet) opens_invariants none no_unwind { Quiet(0) }
pub struct S<T> { pub t: T, pub p: PanickingDrop }
pub struct SQ<T> { pub t: T, pub q: Quiet }
pub struct V<T> { pub t: T, pub p: PanickingDrop }
impl<T> Drop for V<T> { fn drop(&mut self) opens_invariants none no_unwind { } }
pub fn go<T>(d: T) opens_invariants none no_unwind {
    eat_ext_nu(V { t: d, p: mkp() });
}
} // verus!
fn main() {}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this calls `eat_ext_nu`, which may drop a `PanickingDrop`, whose `Drop` impl is not verified (it may unwind or open invariants), in a `no_unwind` function")
}
test_verify_one_file! {
    // a verified generic callee gets a tuple of the type parameter and a value that does not depend on it, in a `no_unwind` function
    #[test] mixed_value_nu_verified_callee_uninstantiated r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
pub struct UD<T>(pub T, pub u8);
impl<T> Drop for UD<T> { fn drop(&mut self) { } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_type_specification] #[verifier::external_body] #[verifier::reject_recursive_types(T)]
pub struct ExUD<T>(UD<T>);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
#[verifier::external_body] pub fn mkud<T>(t: T) -> (u: UD<T>) opens_invariants none no_unwind { UD(t, 1) }
#[verifier::external_body] pub fn mkv<T>(t: T) -> (v: Vec<(T, PanickingDrop)>) opens_invariants none no_unwind { vec![(t, PanickingDrop(1))] }
#[verifier::external_body] pub fn eat_ext_nu<T>(t: T) opens_invariants none no_unwind { }
#[verifier::external_body] pub fn eat2_ext_nu<A, B>(a: A, b: B) opens_invariants none no_unwind { }
#[verifier::atomic] #[verifier::external_body] pub fn at<T>(t: T) opens_invariants none no_unwind { }
#[verifier::atomic] #[verifier::external_body] pub fn at2<A, B>(a: A, b: B) opens_invariants none no_unwind { }
pub fn eat<T>(t: T) opens_invariants none no_unwind { }
pub struct Quiet(pub u8);
impl Drop for Quiet { fn drop(&mut self) opens_invariants none no_unwind { } }
pub fn mkq() -> (q: Quiet) opens_invariants none no_unwind { Quiet(0) }
pub struct S<T> { pub t: T, pub p: PanickingDrop }
pub struct SQ<T> { pub t: T, pub q: Quiet }
pub struct V<T> { pub t: T, pub p: PanickingDrop }
impl<T> Drop for V<T> { fn drop(&mut self) opens_invariants none no_unwind { } }
pub fn go<T>(d: T) opens_invariants none no_unwind {
    eat((d, mkp()));
}
} // verus!
fn main() {}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}
test_verify_one_file! {
    // a tuple of a value of the type parameter and one that does not depend on it, in an atomic function of a generic function that nothing instantiates
    #[test] mixed_value_atomic_tuple_uninstantiated r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
pub struct UD<T>(pub T, pub u8);
impl<T> Drop for UD<T> { fn drop(&mut self) { } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_type_specification] #[verifier::external_body] #[verifier::reject_recursive_types(T)]
pub struct ExUD<T>(UD<T>);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
#[verifier::external_body] pub fn mkud<T>(t: T) -> (u: UD<T>) opens_invariants none no_unwind { UD(t, 1) }
#[verifier::external_body] pub fn mkv<T>(t: T) -> (v: Vec<(T, PanickingDrop)>) opens_invariants none no_unwind { vec![(t, PanickingDrop(1))] }
#[verifier::external_body] pub fn eat_ext_nu<T>(t: T) opens_invariants none no_unwind { }
#[verifier::external_body] pub fn eat2_ext_nu<A, B>(a: A, b: B) opens_invariants none no_unwind { }
#[verifier::atomic] #[verifier::external_body] pub fn at<T>(t: T) opens_invariants none no_unwind { }
#[verifier::atomic] #[verifier::external_body] pub fn at2<A, B>(a: A, b: B) opens_invariants none no_unwind { }
pub fn eat<T>(t: T) opens_invariants none no_unwind { }
pub struct Quiet(pub u8);
impl Drop for Quiet { fn drop(&mut self) opens_invariants none no_unwind { } }
pub fn mkq() -> (q: Quiet) opens_invariants none no_unwind { Quiet(0) }
pub struct S<T> { pub t: T, pub p: PanickingDrop }
pub struct SQ<T> { pub t: T, pub q: Quiet }
pub struct V<T> { pub t: T, pub p: PanickingDrop }
impl<T> Drop for V<T> { fn drop(&mut self) opens_invariants none no_unwind { } }
#[verifier::atomic]
pub fn go<T>(d: T, p: PanickingDrop) opens_invariants none no_unwind {
    at((d, p));
}
} // verus!
fn main() {}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this calls `at`, which may drop a `PanickingDrop`, but running its `Drop` impl is not one atomic step, in an atomic function")
}
test_verify_one_file! {
    // a struct of a value of the type parameter and one that does not depend on it, in an atomic function of a generic function that nothing instantiates
    #[test] mixed_value_atomic_struct_uninstantiated r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
pub struct UD<T>(pub T, pub u8);
impl<T> Drop for UD<T> { fn drop(&mut self) { } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_type_specification] #[verifier::external_body] #[verifier::reject_recursive_types(T)]
pub struct ExUD<T>(UD<T>);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
#[verifier::external_body] pub fn mkud<T>(t: T) -> (u: UD<T>) opens_invariants none no_unwind { UD(t, 1) }
#[verifier::external_body] pub fn mkv<T>(t: T) -> (v: Vec<(T, PanickingDrop)>) opens_invariants none no_unwind { vec![(t, PanickingDrop(1))] }
#[verifier::external_body] pub fn eat_ext_nu<T>(t: T) opens_invariants none no_unwind { }
#[verifier::external_body] pub fn eat2_ext_nu<A, B>(a: A, b: B) opens_invariants none no_unwind { }
#[verifier::atomic] #[verifier::external_body] pub fn at<T>(t: T) opens_invariants none no_unwind { }
#[verifier::atomic] #[verifier::external_body] pub fn at2<A, B>(a: A, b: B) opens_invariants none no_unwind { }
pub fn eat<T>(t: T) opens_invariants none no_unwind { }
pub struct Quiet(pub u8);
impl Drop for Quiet { fn drop(&mut self) opens_invariants none no_unwind { } }
pub fn mkq() -> (q: Quiet) opens_invariants none no_unwind { Quiet(0) }
pub struct S<T> { pub t: T, pub p: PanickingDrop }
pub struct SQ<T> { pub t: T, pub q: Quiet }
pub struct V<T> { pub t: T, pub p: PanickingDrop }
impl<T> Drop for V<T> { fn drop(&mut self) opens_invariants none no_unwind { } }
#[verifier::atomic]
pub fn go<T>(d: T, p: PanickingDrop) opens_invariants none no_unwind {
    at(S { t: d, p: p });
}
} // verus!
fn main() {}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this calls `at`, which may drop a `PanickingDrop`, but running its `Drop` impl is not one atomic step, in an atomic function")
}
test_verify_one_file! {
    // an `Option<PanickingDrop>` of a value of the type parameter and one that does not depend on it, in an atomic function of a generic function that nothing instantiates
    #[test] mixed_value_atomic_option_uninstantiated r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
pub struct UD<T>(pub T, pub u8);
impl<T> Drop for UD<T> { fn drop(&mut self) { } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_type_specification] #[verifier::external_body] #[verifier::reject_recursive_types(T)]
pub struct ExUD<T>(UD<T>);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
#[verifier::external_body] pub fn mkud<T>(t: T) -> (u: UD<T>) opens_invariants none no_unwind { UD(t, 1) }
#[verifier::external_body] pub fn mkv<T>(t: T) -> (v: Vec<(T, PanickingDrop)>) opens_invariants none no_unwind { vec![(t, PanickingDrop(1))] }
#[verifier::external_body] pub fn eat_ext_nu<T>(t: T) opens_invariants none no_unwind { }
#[verifier::external_body] pub fn eat2_ext_nu<A, B>(a: A, b: B) opens_invariants none no_unwind { }
#[verifier::atomic] #[verifier::external_body] pub fn at<T>(t: T) opens_invariants none no_unwind { }
#[verifier::atomic] #[verifier::external_body] pub fn at2<A, B>(a: A, b: B) opens_invariants none no_unwind { }
pub fn eat<T>(t: T) opens_invariants none no_unwind { }
pub struct Quiet(pub u8);
impl Drop for Quiet { fn drop(&mut self) opens_invariants none no_unwind { } }
pub fn mkq() -> (q: Quiet) opens_invariants none no_unwind { Quiet(0) }
pub struct S<T> { pub t: T, pub p: PanickingDrop }
pub struct SQ<T> { pub t: T, pub q: Quiet }
pub struct V<T> { pub t: T, pub p: PanickingDrop }
impl<T> Drop for V<T> { fn drop(&mut self) opens_invariants none no_unwind { } }
#[verifier::atomic]
pub fn go<T>(d: T, p: PanickingDrop) opens_invariants none no_unwind {
    at2(d, Some(p));
}
} // verus!
fn main() {}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this calls `at2`, which may drop a `PanickingDrop`, but running its `Drop` impl is not one atomic step, in an atomic function")
}
test_verify_one_file! {
    // a struct with a verified generic `Drop` impl of a value of the type parameter and one that does not depend on it, in an atomic function of a generic function that nothing instantiates
    #[test] mixed_value_atomic_generic_drop_verified_uninstantiated r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
pub struct UD<T>(pub T, pub u8);
impl<T> Drop for UD<T> { fn drop(&mut self) { } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_type_specification] #[verifier::external_body] #[verifier::reject_recursive_types(T)]
pub struct ExUD<T>(UD<T>);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
#[verifier::external_body] pub fn mkud<T>(t: T) -> (u: UD<T>) opens_invariants none no_unwind { UD(t, 1) }
#[verifier::external_body] pub fn mkv<T>(t: T) -> (v: Vec<(T, PanickingDrop)>) opens_invariants none no_unwind { vec![(t, PanickingDrop(1))] }
#[verifier::external_body] pub fn eat_ext_nu<T>(t: T) opens_invariants none no_unwind { }
#[verifier::external_body] pub fn eat2_ext_nu<A, B>(a: A, b: B) opens_invariants none no_unwind { }
#[verifier::atomic] #[verifier::external_body] pub fn at<T>(t: T) opens_invariants none no_unwind { }
#[verifier::atomic] #[verifier::external_body] pub fn at2<A, B>(a: A, b: B) opens_invariants none no_unwind { }
pub fn eat<T>(t: T) opens_invariants none no_unwind { }
pub struct Quiet(pub u8);
impl Drop for Quiet { fn drop(&mut self) opens_invariants none no_unwind { } }
pub fn mkq() -> (q: Quiet) opens_invariants none no_unwind { Quiet(0) }
pub struct S<T> { pub t: T, pub p: PanickingDrop }
pub struct SQ<T> { pub t: T, pub q: Quiet }
pub struct V<T> { pub t: T, pub p: PanickingDrop }
impl<T> Drop for V<T> { fn drop(&mut self) opens_invariants none no_unwind { } }
#[verifier::atomic]
pub fn go<T>(d: T, p: PanickingDrop) opens_invariants none no_unwind {
    at(V { t: d, p: p });
}
} // verus!
fn main() {}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this calls `at`, which may drop a `V<T>`, but running its `Drop` impl is not one atomic step, in an atomic function")
}
test_verify_one_file! {
    // control: only a value of the type parameter, in an invariant block
    #[test] mixed_value_inv_ctl_param_only r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
pub struct UD<T>(pub T, pub u8);
impl<T> Drop for UD<T> { fn drop(&mut self) { } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_type_specification] #[verifier::external_body] #[verifier::reject_recursive_types(T)]
pub struct ExUD<T>(UD<T>);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
#[verifier::external_body] pub fn mkud<T>(t: T) -> (u: UD<T>) opens_invariants none no_unwind { UD(t, 1) }
#[verifier::external_body] pub fn mkv<T>(t: T) -> (v: Vec<(T, PanickingDrop)>) opens_invariants none no_unwind { vec![(t, PanickingDrop(1))] }
#[verifier::external_body] pub fn eat_ext_nu<T>(t: T) opens_invariants none no_unwind { }
#[verifier::external_body] pub fn eat2_ext_nu<A, B>(a: A, b: B) opens_invariants none no_unwind { }
#[verifier::atomic] #[verifier::external_body] pub fn at<T>(t: T) opens_invariants none no_unwind { }
#[verifier::atomic] #[verifier::external_body] pub fn at2<A, B>(a: A, b: B) opens_invariants none no_unwind { }
pub fn eat<T>(t: T) opens_invariants none no_unwind { }
pub struct Quiet(pub u8);
impl Drop for Quiet { fn drop(&mut self) opens_invariants none no_unwind { } }
pub fn mkq() -> (q: Quiet) opens_invariants none no_unwind { Quiet(0) }
pub struct S<T> { pub t: T, pub p: PanickingDrop }
pub struct SQ<T> { pub t: T, pub q: Quiet }
pub struct V<T> { pub t: T, pub p: PanickingDrop }
impl<T> Drop for V<T> { fn drop(&mut self) opens_invariants none no_unwind { } }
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
    pub fn go<T>(&self, d: T) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat_ext_nu(d);
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
}
} // verus!
fn main() {}
"#.to_string() => Ok(())
}
test_verify_one_file! {
    // control: a tuple of the type parameter and a `u8`, in an invariant block
    #[test] mixed_value_inv_ctl_tuple_quiet r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
pub struct UD<T>(pub T, pub u8);
impl<T> Drop for UD<T> { fn drop(&mut self) { } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_type_specification] #[verifier::external_body] #[verifier::reject_recursive_types(T)]
pub struct ExUD<T>(UD<T>);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
#[verifier::external_body] pub fn mkud<T>(t: T) -> (u: UD<T>) opens_invariants none no_unwind { UD(t, 1) }
#[verifier::external_body] pub fn mkv<T>(t: T) -> (v: Vec<(T, PanickingDrop)>) opens_invariants none no_unwind { vec![(t, PanickingDrop(1))] }
#[verifier::external_body] pub fn eat_ext_nu<T>(t: T) opens_invariants none no_unwind { }
#[verifier::external_body] pub fn eat2_ext_nu<A, B>(a: A, b: B) opens_invariants none no_unwind { }
#[verifier::atomic] #[verifier::external_body] pub fn at<T>(t: T) opens_invariants none no_unwind { }
#[verifier::atomic] #[verifier::external_body] pub fn at2<A, B>(a: A, b: B) opens_invariants none no_unwind { }
pub fn eat<T>(t: T) opens_invariants none no_unwind { }
pub struct Quiet(pub u8);
impl Drop for Quiet { fn drop(&mut self) opens_invariants none no_unwind { } }
pub fn mkq() -> (q: Quiet) opens_invariants none no_unwind { Quiet(0) }
pub struct S<T> { pub t: T, pub p: PanickingDrop }
pub struct SQ<T> { pub t: T, pub q: Quiet }
pub struct V<T> { pub t: T, pub p: PanickingDrop }
impl<T> Drop for V<T> { fn drop(&mut self) opens_invariants none no_unwind { } }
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
    pub fn go<T>(&self, d: T) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat_ext_nu((d, 1u8));
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
}
} // verus!
fn main() {}
"#.to_string() => Ok(())
}
test_verify_one_file! {
    // control: a struct of the type parameter and a type whose `Drop` impl cannot unwind, in an invariant block
    #[test] mixed_value_inv_ctl_struct_quiet r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
pub struct UD<T>(pub T, pub u8);
impl<T> Drop for UD<T> { fn drop(&mut self) { } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_type_specification] #[verifier::external_body] #[verifier::reject_recursive_types(T)]
pub struct ExUD<T>(UD<T>);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
#[verifier::external_body] pub fn mkud<T>(t: T) -> (u: UD<T>) opens_invariants none no_unwind { UD(t, 1) }
#[verifier::external_body] pub fn mkv<T>(t: T) -> (v: Vec<(T, PanickingDrop)>) opens_invariants none no_unwind { vec![(t, PanickingDrop(1))] }
#[verifier::external_body] pub fn eat_ext_nu<T>(t: T) opens_invariants none no_unwind { }
#[verifier::external_body] pub fn eat2_ext_nu<A, B>(a: A, b: B) opens_invariants none no_unwind { }
#[verifier::atomic] #[verifier::external_body] pub fn at<T>(t: T) opens_invariants none no_unwind { }
#[verifier::atomic] #[verifier::external_body] pub fn at2<A, B>(a: A, b: B) opens_invariants none no_unwind { }
pub fn eat<T>(t: T) opens_invariants none no_unwind { }
pub struct Quiet(pub u8);
impl Drop for Quiet { fn drop(&mut self) opens_invariants none no_unwind { } }
pub fn mkq() -> (q: Quiet) opens_invariants none no_unwind { Quiet(0) }
pub struct S<T> { pub t: T, pub p: PanickingDrop }
pub struct SQ<T> { pub t: T, pub q: Quiet }
pub struct V<T> { pub t: T, pub p: PanickingDrop }
impl<T> Drop for V<T> { fn drop(&mut self) opens_invariants none no_unwind { } }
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
    pub fn go<T>(&self, d: T) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat_ext_nu(SQ { t: d, q: mkq() });
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
}
} // verus!
fn main() {}
"#.to_string() => Ok(())
}
test_verify_one_file! {
    // control: a value of the type parameter with an `Option<u8>`, in an invariant block
    #[test] mixed_value_inv_ctl_option_u8 r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
pub struct UD<T>(pub T, pub u8);
impl<T> Drop for UD<T> { fn drop(&mut self) { } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_type_specification] #[verifier::external_body] #[verifier::reject_recursive_types(T)]
pub struct ExUD<T>(UD<T>);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
#[verifier::external_body] pub fn mkud<T>(t: T) -> (u: UD<T>) opens_invariants none no_unwind { UD(t, 1) }
#[verifier::external_body] pub fn mkv<T>(t: T) -> (v: Vec<(T, PanickingDrop)>) opens_invariants none no_unwind { vec![(t, PanickingDrop(1))] }
#[verifier::external_body] pub fn eat_ext_nu<T>(t: T) opens_invariants none no_unwind { }
#[verifier::external_body] pub fn eat2_ext_nu<A, B>(a: A, b: B) opens_invariants none no_unwind { }
#[verifier::atomic] #[verifier::external_body] pub fn at<T>(t: T) opens_invariants none no_unwind { }
#[verifier::atomic] #[verifier::external_body] pub fn at2<A, B>(a: A, b: B) opens_invariants none no_unwind { }
pub fn eat<T>(t: T) opens_invariants none no_unwind { }
pub struct Quiet(pub u8);
impl Drop for Quiet { fn drop(&mut self) opens_invariants none no_unwind { } }
pub fn mkq() -> (q: Quiet) opens_invariants none no_unwind { Quiet(0) }
pub struct S<T> { pub t: T, pub p: PanickingDrop }
pub struct SQ<T> { pub t: T, pub q: Quiet }
pub struct V<T> { pub t: T, pub p: PanickingDrop }
impl<T> Drop for V<T> { fn drop(&mut self) opens_invariants none no_unwind { } }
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
    pub fn go<T>(&self, d: T) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat2_ext_nu(d, Some(1u8));
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
}
} // verus!
fn main() {}
"#.to_string() => Ok(())
}
test_verify_one_file! {
    // control: a verified generic callee that gets only a value of the type parameter, in an invariant block
    #[test] mixed_value_inv_ctl_verified_callee_param r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
pub struct UD<T>(pub T, pub u8);
impl<T> Drop for UD<T> { fn drop(&mut self) { } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_type_specification] #[verifier::external_body] #[verifier::reject_recursive_types(T)]
pub struct ExUD<T>(UD<T>);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
#[verifier::external_body] pub fn mkud<T>(t: T) -> (u: UD<T>) opens_invariants none no_unwind { UD(t, 1) }
#[verifier::external_body] pub fn mkv<T>(t: T) -> (v: Vec<(T, PanickingDrop)>) opens_invariants none no_unwind { vec![(t, PanickingDrop(1))] }
#[verifier::external_body] pub fn eat_ext_nu<T>(t: T) opens_invariants none no_unwind { }
#[verifier::external_body] pub fn eat2_ext_nu<A, B>(a: A, b: B) opens_invariants none no_unwind { }
#[verifier::atomic] #[verifier::external_body] pub fn at<T>(t: T) opens_invariants none no_unwind { }
#[verifier::atomic] #[verifier::external_body] pub fn at2<A, B>(a: A, b: B) opens_invariants none no_unwind { }
pub fn eat<T>(t: T) opens_invariants none no_unwind { }
pub struct Quiet(pub u8);
impl Drop for Quiet { fn drop(&mut self) opens_invariants none no_unwind { } }
pub fn mkq() -> (q: Quiet) opens_invariants none no_unwind { Quiet(0) }
pub struct S<T> { pub t: T, pub p: PanickingDrop }
pub struct SQ<T> { pub t: T, pub q: Quiet }
pub struct V<T> { pub t: T, pub p: PanickingDrop }
impl<T> Drop for V<T> { fn drop(&mut self) opens_invariants none no_unwind { } }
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
    pub fn go<T>(&self, d: T) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat(d);
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
}
} // verus!
fn main() {}
"#.to_string() => Ok(())
}
test_verify_one_file! {
    // control: only a value of the type parameter, in a `no_unwind` function
    #[test] mixed_value_nu_ctl_param_only r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
pub struct UD<T>(pub T, pub u8);
impl<T> Drop for UD<T> { fn drop(&mut self) { } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_type_specification] #[verifier::external_body] #[verifier::reject_recursive_types(T)]
pub struct ExUD<T>(UD<T>);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
#[verifier::external_body] pub fn mkud<T>(t: T) -> (u: UD<T>) opens_invariants none no_unwind { UD(t, 1) }
#[verifier::external_body] pub fn mkv<T>(t: T) -> (v: Vec<(T, PanickingDrop)>) opens_invariants none no_unwind { vec![(t, PanickingDrop(1))] }
#[verifier::external_body] pub fn eat_ext_nu<T>(t: T) opens_invariants none no_unwind { }
#[verifier::external_body] pub fn eat2_ext_nu<A, B>(a: A, b: B) opens_invariants none no_unwind { }
#[verifier::atomic] #[verifier::external_body] pub fn at<T>(t: T) opens_invariants none no_unwind { }
#[verifier::atomic] #[verifier::external_body] pub fn at2<A, B>(a: A, b: B) opens_invariants none no_unwind { }
pub fn eat<T>(t: T) opens_invariants none no_unwind { }
pub struct Quiet(pub u8);
impl Drop for Quiet { fn drop(&mut self) opens_invariants none no_unwind { } }
pub fn mkq() -> (q: Quiet) opens_invariants none no_unwind { Quiet(0) }
pub struct S<T> { pub t: T, pub p: PanickingDrop }
pub struct SQ<T> { pub t: T, pub q: Quiet }
pub struct V<T> { pub t: T, pub p: PanickingDrop }
impl<T> Drop for V<T> { fn drop(&mut self) opens_invariants none no_unwind { } }
pub fn go<T>(d: T) opens_invariants none no_unwind {
    eat_ext_nu(d);
}
} // verus!
fn main() {}
"#.to_string() => Ok(())
}
test_verify_one_file! {
    // control: a tuple of the type parameter and a `u8`, in a `no_unwind` function
    #[test] mixed_value_nu_ctl_tuple_quiet r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
pub struct UD<T>(pub T, pub u8);
impl<T> Drop for UD<T> { fn drop(&mut self) { } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_type_specification] #[verifier::external_body] #[verifier::reject_recursive_types(T)]
pub struct ExUD<T>(UD<T>);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
#[verifier::external_body] pub fn mkud<T>(t: T) -> (u: UD<T>) opens_invariants none no_unwind { UD(t, 1) }
#[verifier::external_body] pub fn mkv<T>(t: T) -> (v: Vec<(T, PanickingDrop)>) opens_invariants none no_unwind { vec![(t, PanickingDrop(1))] }
#[verifier::external_body] pub fn eat_ext_nu<T>(t: T) opens_invariants none no_unwind { }
#[verifier::external_body] pub fn eat2_ext_nu<A, B>(a: A, b: B) opens_invariants none no_unwind { }
#[verifier::atomic] #[verifier::external_body] pub fn at<T>(t: T) opens_invariants none no_unwind { }
#[verifier::atomic] #[verifier::external_body] pub fn at2<A, B>(a: A, b: B) opens_invariants none no_unwind { }
pub fn eat<T>(t: T) opens_invariants none no_unwind { }
pub struct Quiet(pub u8);
impl Drop for Quiet { fn drop(&mut self) opens_invariants none no_unwind { } }
pub fn mkq() -> (q: Quiet) opens_invariants none no_unwind { Quiet(0) }
pub struct S<T> { pub t: T, pub p: PanickingDrop }
pub struct SQ<T> { pub t: T, pub q: Quiet }
pub struct V<T> { pub t: T, pub p: PanickingDrop }
impl<T> Drop for V<T> { fn drop(&mut self) opens_invariants none no_unwind { } }
pub fn go<T>(d: T) opens_invariants none no_unwind {
    eat_ext_nu((d, 1u8));
}
} // verus!
fn main() {}
"#.to_string() => Ok(())
}
test_verify_one_file! {
    // control: a struct of the type parameter and a type whose `Drop` impl cannot unwind, in a `no_unwind` function
    #[test] mixed_value_nu_ctl_struct_quiet r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
pub struct UD<T>(pub T, pub u8);
impl<T> Drop for UD<T> { fn drop(&mut self) { } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_type_specification] #[verifier::external_body] #[verifier::reject_recursive_types(T)]
pub struct ExUD<T>(UD<T>);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
#[verifier::external_body] pub fn mkud<T>(t: T) -> (u: UD<T>) opens_invariants none no_unwind { UD(t, 1) }
#[verifier::external_body] pub fn mkv<T>(t: T) -> (v: Vec<(T, PanickingDrop)>) opens_invariants none no_unwind { vec![(t, PanickingDrop(1))] }
#[verifier::external_body] pub fn eat_ext_nu<T>(t: T) opens_invariants none no_unwind { }
#[verifier::external_body] pub fn eat2_ext_nu<A, B>(a: A, b: B) opens_invariants none no_unwind { }
#[verifier::atomic] #[verifier::external_body] pub fn at<T>(t: T) opens_invariants none no_unwind { }
#[verifier::atomic] #[verifier::external_body] pub fn at2<A, B>(a: A, b: B) opens_invariants none no_unwind { }
pub fn eat<T>(t: T) opens_invariants none no_unwind { }
pub struct Quiet(pub u8);
impl Drop for Quiet { fn drop(&mut self) opens_invariants none no_unwind { } }
pub fn mkq() -> (q: Quiet) opens_invariants none no_unwind { Quiet(0) }
pub struct S<T> { pub t: T, pub p: PanickingDrop }
pub struct SQ<T> { pub t: T, pub q: Quiet }
pub struct V<T> { pub t: T, pub p: PanickingDrop }
impl<T> Drop for V<T> { fn drop(&mut self) opens_invariants none no_unwind { } }
pub fn go<T>(d: T) opens_invariants none no_unwind {
    eat_ext_nu(SQ { t: d, q: mkq() });
}
} // verus!
fn main() {}
"#.to_string() => Ok(())
}
test_verify_one_file! {
    // control: a value of the type parameter with an `Option<u8>`, in a `no_unwind` function
    #[test] mixed_value_nu_ctl_option_u8 r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
pub struct UD<T>(pub T, pub u8);
impl<T> Drop for UD<T> { fn drop(&mut self) { } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_type_specification] #[verifier::external_body] #[verifier::reject_recursive_types(T)]
pub struct ExUD<T>(UD<T>);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
#[verifier::external_body] pub fn mkud<T>(t: T) -> (u: UD<T>) opens_invariants none no_unwind { UD(t, 1) }
#[verifier::external_body] pub fn mkv<T>(t: T) -> (v: Vec<(T, PanickingDrop)>) opens_invariants none no_unwind { vec![(t, PanickingDrop(1))] }
#[verifier::external_body] pub fn eat_ext_nu<T>(t: T) opens_invariants none no_unwind { }
#[verifier::external_body] pub fn eat2_ext_nu<A, B>(a: A, b: B) opens_invariants none no_unwind { }
#[verifier::atomic] #[verifier::external_body] pub fn at<T>(t: T) opens_invariants none no_unwind { }
#[verifier::atomic] #[verifier::external_body] pub fn at2<A, B>(a: A, b: B) opens_invariants none no_unwind { }
pub fn eat<T>(t: T) opens_invariants none no_unwind { }
pub struct Quiet(pub u8);
impl Drop for Quiet { fn drop(&mut self) opens_invariants none no_unwind { } }
pub fn mkq() -> (q: Quiet) opens_invariants none no_unwind { Quiet(0) }
pub struct S<T> { pub t: T, pub p: PanickingDrop }
pub struct SQ<T> { pub t: T, pub q: Quiet }
pub struct V<T> { pub t: T, pub p: PanickingDrop }
impl<T> Drop for V<T> { fn drop(&mut self) opens_invariants none no_unwind { } }
pub fn go<T>(d: T) opens_invariants none no_unwind {
    eat2_ext_nu(d, Some(1u8));
}
} // verus!
fn main() {}
"#.to_string() => Ok(())
}
test_verify_one_file! {
    // control: a verified generic callee that gets only a value of the type parameter, in a `no_unwind` function
    #[test] mixed_value_nu_ctl_verified_callee_param r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
pub struct UD<T>(pub T, pub u8);
impl<T> Drop for UD<T> { fn drop(&mut self) { } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_type_specification] #[verifier::external_body] #[verifier::reject_recursive_types(T)]
pub struct ExUD<T>(UD<T>);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
#[verifier::external_body] pub fn mkud<T>(t: T) -> (u: UD<T>) opens_invariants none no_unwind { UD(t, 1) }
#[verifier::external_body] pub fn mkv<T>(t: T) -> (v: Vec<(T, PanickingDrop)>) opens_invariants none no_unwind { vec![(t, PanickingDrop(1))] }
#[verifier::external_body] pub fn eat_ext_nu<T>(t: T) opens_invariants none no_unwind { }
#[verifier::external_body] pub fn eat2_ext_nu<A, B>(a: A, b: B) opens_invariants none no_unwind { }
#[verifier::atomic] #[verifier::external_body] pub fn at<T>(t: T) opens_invariants none no_unwind { }
#[verifier::atomic] #[verifier::external_body] pub fn at2<A, B>(a: A, b: B) opens_invariants none no_unwind { }
pub fn eat<T>(t: T) opens_invariants none no_unwind { }
pub struct Quiet(pub u8);
impl Drop for Quiet { fn drop(&mut self) opens_invariants none no_unwind { } }
pub fn mkq() -> (q: Quiet) opens_invariants none no_unwind { Quiet(0) }
pub struct S<T> { pub t: T, pub p: PanickingDrop }
pub struct SQ<T> { pub t: T, pub q: Quiet }
pub struct V<T> { pub t: T, pub p: PanickingDrop }
impl<T> Drop for V<T> { fn drop(&mut self) opens_invariants none no_unwind { } }
pub fn go<T>(d: T) opens_invariants none no_unwind {
    eat(d);
}
} // verus!
fn main() {}
"#.to_string() => Ok(())
}
test_verify_one_file! {
    // control: only a value of the type parameter, in an atomic function
    #[test] mixed_value_atomic_ctl_param_only r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
pub struct UD<T>(pub T, pub u8);
impl<T> Drop for UD<T> { fn drop(&mut self) { } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_type_specification] #[verifier::external_body] #[verifier::reject_recursive_types(T)]
pub struct ExUD<T>(UD<T>);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
#[verifier::external_body] pub fn mkud<T>(t: T) -> (u: UD<T>) opens_invariants none no_unwind { UD(t, 1) }
#[verifier::external_body] pub fn mkv<T>(t: T) -> (v: Vec<(T, PanickingDrop)>) opens_invariants none no_unwind { vec![(t, PanickingDrop(1))] }
#[verifier::external_body] pub fn eat_ext_nu<T>(t: T) opens_invariants none no_unwind { }
#[verifier::external_body] pub fn eat2_ext_nu<A, B>(a: A, b: B) opens_invariants none no_unwind { }
#[verifier::atomic] #[verifier::external_body] pub fn at<T>(t: T) opens_invariants none no_unwind { }
#[verifier::atomic] #[verifier::external_body] pub fn at2<A, B>(a: A, b: B) opens_invariants none no_unwind { }
pub fn eat<T>(t: T) opens_invariants none no_unwind { }
pub struct Quiet(pub u8);
impl Drop for Quiet { fn drop(&mut self) opens_invariants none no_unwind { } }
pub fn mkq() -> (q: Quiet) opens_invariants none no_unwind { Quiet(0) }
pub struct S<T> { pub t: T, pub p: PanickingDrop }
pub struct SQ<T> { pub t: T, pub q: Quiet }
pub struct V<T> { pub t: T, pub p: PanickingDrop }
impl<T> Drop for V<T> { fn drop(&mut self) opens_invariants none no_unwind { } }
#[verifier::atomic]
pub fn go<T>(d: T) opens_invariants none no_unwind {
    at(d);
}
} // verus!
fn main() {}
"#.to_string() => Ok(())
}
test_verify_one_file! {
    // control: a tuple of the type parameter and a `u8`, in an atomic function
    #[test] mixed_value_atomic_ctl_tuple_quiet r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
pub struct UD<T>(pub T, pub u8);
impl<T> Drop for UD<T> { fn drop(&mut self) { } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_type_specification] #[verifier::external_body] #[verifier::reject_recursive_types(T)]
pub struct ExUD<T>(UD<T>);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
#[verifier::external_body] pub fn mkud<T>(t: T) -> (u: UD<T>) opens_invariants none no_unwind { UD(t, 1) }
#[verifier::external_body] pub fn mkv<T>(t: T) -> (v: Vec<(T, PanickingDrop)>) opens_invariants none no_unwind { vec![(t, PanickingDrop(1))] }
#[verifier::external_body] pub fn eat_ext_nu<T>(t: T) opens_invariants none no_unwind { }
#[verifier::external_body] pub fn eat2_ext_nu<A, B>(a: A, b: B) opens_invariants none no_unwind { }
#[verifier::atomic] #[verifier::external_body] pub fn at<T>(t: T) opens_invariants none no_unwind { }
#[verifier::atomic] #[verifier::external_body] pub fn at2<A, B>(a: A, b: B) opens_invariants none no_unwind { }
pub fn eat<T>(t: T) opens_invariants none no_unwind { }
pub struct Quiet(pub u8);
impl Drop for Quiet { fn drop(&mut self) opens_invariants none no_unwind { } }
pub fn mkq() -> (q: Quiet) opens_invariants none no_unwind { Quiet(0) }
pub struct S<T> { pub t: T, pub p: PanickingDrop }
pub struct SQ<T> { pub t: T, pub q: Quiet }
pub struct V<T> { pub t: T, pub p: PanickingDrop }
impl<T> Drop for V<T> { fn drop(&mut self) opens_invariants none no_unwind { } }
#[verifier::atomic]
pub fn go<T>(d: T) opens_invariants none no_unwind {
    at((d, 1u8));
}
} // verus!
fn main() {}
"#.to_string() => Ok(())
}
test_verify_one_file! {
    // control: a value of the type parameter with an `Option<u8>`, in an atomic function
    #[test] mixed_value_atomic_ctl_option_u8 r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
pub struct UD<T>(pub T, pub u8);
impl<T> Drop for UD<T> { fn drop(&mut self) { } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_type_specification] #[verifier::external_body] #[verifier::reject_recursive_types(T)]
pub struct ExUD<T>(UD<T>);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
#[verifier::external_body] pub fn mkud<T>(t: T) -> (u: UD<T>) opens_invariants none no_unwind { UD(t, 1) }
#[verifier::external_body] pub fn mkv<T>(t: T) -> (v: Vec<(T, PanickingDrop)>) opens_invariants none no_unwind { vec![(t, PanickingDrop(1))] }
#[verifier::external_body] pub fn eat_ext_nu<T>(t: T) opens_invariants none no_unwind { }
#[verifier::external_body] pub fn eat2_ext_nu<A, B>(a: A, b: B) opens_invariants none no_unwind { }
#[verifier::atomic] #[verifier::external_body] pub fn at<T>(t: T) opens_invariants none no_unwind { }
#[verifier::atomic] #[verifier::external_body] pub fn at2<A, B>(a: A, b: B) opens_invariants none no_unwind { }
pub fn eat<T>(t: T) opens_invariants none no_unwind { }
pub struct Quiet(pub u8);
impl Drop for Quiet { fn drop(&mut self) opens_invariants none no_unwind { } }
pub fn mkq() -> (q: Quiet) opens_invariants none no_unwind { Quiet(0) }
pub struct S<T> { pub t: T, pub p: PanickingDrop }
pub struct SQ<T> { pub t: T, pub q: Quiet }
pub struct V<T> { pub t: T, pub p: PanickingDrop }
impl<T> Drop for V<T> { fn drop(&mut self) opens_invariants none no_unwind { } }
#[verifier::atomic]
pub fn go<T>(d: T) opens_invariants none no_unwind {
    at2(d, Some(1u8));
}
} // verus!
fn main() {}
"#.to_string() => Ok(())
}
test_verify_one_file! {
    // the crate also instantiates the function with a tuple: one error, not two
    #[test] mixed_value_mixed_tuple_instantiated_once r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
pub struct UD<T>(pub T, pub u8);
impl<T> Drop for UD<T> { fn drop(&mut self) { } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_type_specification] #[verifier::external_body] #[verifier::reject_recursive_types(T)]
pub struct ExUD<T>(UD<T>);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
#[verifier::external_body] pub fn mkud<T>(t: T) -> (u: UD<T>) opens_invariants none no_unwind { UD(t, 1) }
#[verifier::external_body] pub fn mkv<T>(t: T) -> (v: Vec<(T, PanickingDrop)>) opens_invariants none no_unwind { vec![(t, PanickingDrop(1))] }
#[verifier::external_body] pub fn eat_ext_nu<T>(t: T) opens_invariants none no_unwind { }
#[verifier::external_body] pub fn eat2_ext_nu<A, B>(a: A, b: B) opens_invariants none no_unwind { }
#[verifier::atomic] #[verifier::external_body] pub fn at<T>(t: T) opens_invariants none no_unwind { }
#[verifier::atomic] #[verifier::external_body] pub fn at2<A, B>(a: A, b: B) opens_invariants none no_unwind { }
pub fn eat<T>(t: T) opens_invariants none no_unwind { }
pub struct Quiet(pub u8);
impl Drop for Quiet { fn drop(&mut self) opens_invariants none no_unwind { } }
pub fn mkq() -> (q: Quiet) opens_invariants none no_unwind { Quiet(0) }
pub struct S<T> { pub t: T, pub p: PanickingDrop }
pub struct SQ<T> { pub t: T, pub q: Quiet }
pub struct V<T> { pub t: T, pub p: PanickingDrop }
impl<T> Drop for V<T> { fn drop(&mut self) opens_invariants none no_unwind { } }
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
    pub fn go<T>(&self, d: T) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat_ext_nu((d, mkp()));
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
}pub fn run(h: &Holder) { h.go::<u8>(1u8); }
} // verus!
fn main() {}
"#.to_string() => Err(err) => {
        assert!(err.errors.len() == 1, "{:?}", err.errors.iter().map(|e| e.message.clone()).collect::<Vec<_>>());
        assert_any_vir_error_msg(err, "this calls `eat_ext_nu`, which may drop a `PanickingDrop`");
    }
}
test_verify_one_file! {
    // the crate also instantiates the function that passes a tuple to a verified generic callee: one error, not two
    #[test] mixed_value_mixed_verified_callee_instantiated_once r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
pub struct UD<T>(pub T, pub u8);
impl<T> Drop for UD<T> { fn drop(&mut self) { } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_type_specification] #[verifier::external_body] #[verifier::reject_recursive_types(T)]
pub struct ExUD<T>(UD<T>);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
#[verifier::external_body] pub fn mkud<T>(t: T) -> (u: UD<T>) opens_invariants none no_unwind { UD(t, 1) }
#[verifier::external_body] pub fn mkv<T>(t: T) -> (v: Vec<(T, PanickingDrop)>) opens_invariants none no_unwind { vec![(t, PanickingDrop(1))] }
#[verifier::external_body] pub fn eat_ext_nu<T>(t: T) opens_invariants none no_unwind { }
#[verifier::external_body] pub fn eat2_ext_nu<A, B>(a: A, b: B) opens_invariants none no_unwind { }
#[verifier::atomic] #[verifier::external_body] pub fn at<T>(t: T) opens_invariants none no_unwind { }
#[verifier::atomic] #[verifier::external_body] pub fn at2<A, B>(a: A, b: B) opens_invariants none no_unwind { }
pub fn eat<T>(t: T) opens_invariants none no_unwind { }
pub struct Quiet(pub u8);
impl Drop for Quiet { fn drop(&mut self) opens_invariants none no_unwind { } }
pub fn mkq() -> (q: Quiet) opens_invariants none no_unwind { Quiet(0) }
pub struct S<T> { pub t: T, pub p: PanickingDrop }
pub struct SQ<T> { pub t: T, pub q: Quiet }
pub struct V<T> { pub t: T, pub p: PanickingDrop }
impl<T> Drop for V<T> { fn drop(&mut self) opens_invariants none no_unwind { } }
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
    pub fn go<T>(&self, d: T) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat((d, mkp()));
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
}pub fn run(h: &Holder) { h.go::<u8>(1u8); }
} // verus!
fn main() {}
"#.to_string() => Err(err) => {
        assert!(err.errors.len() == 1, "{:?}", err.errors.iter().map(|e| e.message.clone()).collect::<Vec<_>>());
        assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function");
    }
}
test_verify_one_file! {
    // a verified generic function that calls itself with a tuple of its parameter and a value of a type of the user has endless instances: the check ends with an error that names the function
    #[test] endless_instances_tuple_with_user_type_is_rejected r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
#[verifier::external_body] pub fn eat_ext_nu<T>(t: T) opens_invariants none no_unwind { }
pub struct Quiet(pub u8);
impl Drop for Quiet { fn drop(&mut self) opens_invariants none no_unwind { } }
pub fn mkq() -> (q: Quiet) opens_invariants none no_unwind { Quiet(0) }
pub fn rec<T>(n: u64, t: T) decreases n no_unwind { if n > 0 { rec(n - 1, (t, mkp())); } }
} // verus!
fn main() {}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "the drop check of the verified function `rec` cannot follow the recursion")
}
test_verify_one_file! {
    // the same with the parameter and the type of the user in separate type arguments
    #[test] endless_instances_separate_arguments_is_rejected r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
#[verifier::external_body] pub fn eat_ext_nu<T>(t: T) opens_invariants none no_unwind { }
pub struct Quiet(pub u8);
impl Drop for Quiet { fn drop(&mut self) opens_invariants none no_unwind { } }
pub fn mkq() -> (q: Quiet) opens_invariants none no_unwind { Quiet(0) }
pub fn rec<A, B>(n: u64, a: A, b: B) decreases n no_unwind { if n > 0 { rec(n - 1, a, (b, mkp())); } }
} // verus!
fn main() {}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "the drop check of the verified function `rec` cannot follow the recursion")
}
test_verify_one_file! {
    // the same with a wrapper type of the user that grows with every call
    #[test] endless_instances_wrapper_of_user_type_is_rejected r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
#[verifier::external_body] pub fn eat_ext_nu<T>(t: T) opens_invariants none no_unwind { }
pub struct Quiet(pub u8);
impl Drop for Quiet { fn drop(&mut self) opens_invariants none no_unwind { } }
pub fn mkq() -> (q: Quiet) opens_invariants none no_unwind { Quiet(0) }
pub struct Wr<T>(pub T);
pub fn rec<T>(n: u64, t: T) decreases n no_unwind { if n > 0 { rec(n - 1, Wr(t)); } }
} // verus!
fn main() {}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "the drop check of the verified function `rec` cannot follow the recursion")
}
test_verify_one_file! {
    // the same through two functions that call each other
    #[test] endless_instances_through_a_second_function_is_rejected r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
#[verifier::external_body] pub fn eat_ext_nu<T>(t: T) opens_invariants none no_unwind { }
pub struct Quiet(pub u8);
impl Drop for Quiet { fn drop(&mut self) opens_invariants none no_unwind { } }
pub fn mkq() -> (q: Quiet) opens_invariants none no_unwind { Quiet(0) }
pub struct Wr<T>(pub T);
pub fn rec<T>(n: u64, t: T) decreases n, 1int no_unwind { if n > 0 { other(n - 1, Wr(t)); } }
pub fn other<T>(n: u64, t: T) decreases n, 0int no_unwind { rec(n, t); }
} // verus!
fn main() {}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "cannot follow the recursion")
}
test_verify_one_file! {
    // a function that Verus does not verify, which calls itself with a larger type, is followed from verified code: the walk ends with an error that names the function
    #[test] endless_instances_unverified_callee_is_rejected r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
#[verifier::external_body] pub fn eat_ext_nu<T>(t: T) opens_invariants none no_unwind { }
pub struct Quiet(pub u8);
impl Drop for Quiet { fn drop(&mut self) opens_invariants none no_unwind { } }
pub fn mkq() -> (q: Quiet) opens_invariants none no_unwind { Quiet(0) }
pub struct Wr<T>(pub T);
#[verifier::external_body] pub fn rec<T>(n: u64, t: T) opens_invariants none no_unwind { if n > 0 { rec(n - 1, Wr(t)); } }
pub fn user<T>(t: T) no_unwind { rec(3, t); }
} // verus!
fn main() {}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "calls itself, directly or through other functions, with types that hold those of an earlier call and more")
}
test_verify_one_file! {
    // control: the type grows, but holds no type of the user: nothing is read for it
    #[test] endless_instances_control_growth_without_user_type_is_accepted r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
#[verifier::external_body] pub fn eat_ext_nu<T>(t: T) opens_invariants none no_unwind { }
pub struct Quiet(pub u8);
impl Drop for Quiet { fn drop(&mut self) opens_invariants none no_unwind { } }
pub fn mkq() -> (q: Quiet) opens_invariants none no_unwind { Quiet(0) }
pub fn rec<T>(n: u64, t: T) decreases n no_unwind { if n > 0 { rec(n - 1, (t,)); } }
} // verus!
fn main() {}
"#.to_string() => Ok(())
}
test_verify_one_file! {
    // control: the function calls itself with the same type
    #[test] endless_instances_control_same_type_is_accepted r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
#[verifier::external_body] pub fn eat_ext_nu<T>(t: T) opens_invariants none no_unwind { }
pub struct Quiet(pub u8);
impl Drop for Quiet { fn drop(&mut self) opens_invariants none no_unwind { } }
pub fn mkq() -> (q: Quiet) opens_invariants none no_unwind { Quiet(0) }
pub fn rec<T>(n: u64, t: T) decreases n no_unwind { if n > 0 { rec(n - 1, t); } }
} // verus!
fn main() {}
"#.to_string() => Ok(())
}
test_verify_one_file! {
    // control: a verified recursive function that is given a deeply nested value, with the same type at every call, ends
    #[test] endless_instances_control_smaller_types_are_accepted r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
#[verifier::external_body] pub fn eat_ext_nu<T>(t: T) opens_invariants none no_unwind { }
pub struct Quiet(pub u8);
impl Drop for Quiet { fn drop(&mut self) opens_invariants none no_unwind { } }
pub fn mkq() -> (q: Quiet) opens_invariants none no_unwind { Quiet(0) }
pub fn rec<T>(n: u64, t: Option<T>) decreases n no_unwind { if n > 0 { rec(n - 1, None::<T>); } }
pub fn go(n: u64) no_unwind { rec(n, Some(Some(Some(Some(Some(Some(1u8))))))); }
} // verus!
fn main() {}
"#.to_string() => Ok(())
}
test_verify_one_file! {
    // a verified generic callee gets the type parameter and a type of the user as two arguments, in an invariant block of a generic function that nothing instantiates
    #[test] separate_arguments_callee_in_invariant_block_uninstantiated r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
#[verifier::external_body] pub fn eat_ext_nu<T>(t: T) opens_invariants none no_unwind { }
pub struct Quiet(pub u8);
impl Drop for Quiet { fn drop(&mut self) opens_invariants none no_unwind { } }
pub fn mkq() -> (q: Quiet) opens_invariants none no_unwind { Quiet(0) }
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
}
pub fn go5<A, B>(a: A, b: B) opens_invariants none no_unwind { }
pub fn go4<T>(h: &Holder, d: T) { proof { use_type_invariant(h); } open_local_invariant!(h.inv.borrow() => g => {
            h.cell.write(Tracked(&mut g), 0u32);
            go5(d, mkp());
            h.cell.write(Tracked(&mut g), 1u32);
        }); }
} // verus!
fn main() {}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this may drop a `PanickingDrop`, whose `Drop` impl is not verified, in a `no_unwind` function")
}
test_verify_one_file! {
    // the generic function calls a verified generic function with the type parameter and a type of the user, outside a place that relies on anything; the callee has the invariant block
    #[test] separate_arguments_callee_with_its_own_block_uninstantiated r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
#[verifier::external_body] pub fn eat_ext_nu<T>(t: T) opens_invariants none no_unwind { }
pub struct Quiet(pub u8);
impl Drop for Quiet { fn drop(&mut self) opens_invariants none no_unwind { } }
pub fn mkq() -> (q: Quiet) opens_invariants none no_unwind { Quiet(0) }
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
}
pub fn go4<T>(h: &Holder, d: T) { go5(h, d, mkp()); }
pub fn go5<A, B>(h: &Holder, a: A, b: B) {
        proof { use_type_invariant(h); }
        open_local_invariant!(h.inv.borrow() => g => {
            h.cell.write(Tracked(&mut g), 0u32);
            eat_ext_nu(b);
            h.cell.write(Tracked(&mut g), 1u32);
        });
    }
} // verus!
fn main() {}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this calls `eat_ext_nu`, which may drop a `PanickingDrop`, whose `Drop` impl is not verified")
}
test_verify_one_file! {
    // control: the second argument is a type whose `Drop` impl cannot unwind
    #[test] separate_arguments_control_quiet_type_is_accepted r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
#[verifier::external_body] pub fn eat_ext_nu<T>(t: T) opens_invariants none no_unwind { }
pub struct Quiet(pub u8);
impl Drop for Quiet { fn drop(&mut self) opens_invariants none no_unwind { } }
pub fn mkq() -> (q: Quiet) opens_invariants none no_unwind { Quiet(0) }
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
}
pub fn go5<A, B>(a: A, b: B) opens_invariants none no_unwind { }
pub fn go4<T>(h: &Holder, d: T) { proof { use_type_invariant(h); } open_local_invariant!(h.inv.borrow() => g => {
            h.cell.write(Tracked(&mut g), 0u32);
            go5(d, mkq());
            h.cell.write(Tracked(&mut g), 1u32);
        }); }
} // verus!
fn main() {}
"#.to_string() => Ok(())
}
test_verify_one_file! {
    // control: the callee gets only type parameters and a type of std
    #[test] separate_arguments_control_only_parameters_is_accepted r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
#[verifier::external_body] pub fn eat_ext_nu<T>(t: T) opens_invariants none no_unwind { }
pub struct Quiet(pub u8);
impl Drop for Quiet { fn drop(&mut self) opens_invariants none no_unwind { } }
pub fn mkq() -> (q: Quiet) opens_invariants none no_unwind { Quiet(0) }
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
}
pub fn go5<A, B>(a: A, b: B) opens_invariants none no_unwind { }
pub fn go4<T>(h: &Holder, d: T) { proof { use_type_invariant(h); } open_local_invariant!(h.inv.borrow() => g => {
            h.cell.write(Tracked(&mut g), 0u32);
            go5(d, 1u8);
            h.cell.write(Tracked(&mut g), 1u32);
        }); }
} // verus!
fn main() {}
"#.to_string() => Ok(())
}
test_verify_one_file! {
    // a `dyn` value is made, from a type that does not mention the type parameter, in an invariant block of a generic function that nothing instantiates: the vtable method that drops an unverified type is found
    #[test] dyn_from_uninstantiated_generic_function_independent_of_parameter r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
#[verifier::external_body] pub fn eat_ext_nu<T>(t: T) opens_invariants none no_unwind { }
pub struct Quiet(pub u8);
impl Drop for Quiet { fn drop(&mut self) opens_invariants none no_unwind { } }
pub fn mkq() -> (q: Quiet) opens_invariants none no_unwind { Quiet(0) }
pub trait Dy { fn m(&self) opens_invariants none no_unwind; }
pub struct Sd<T>(pub T);
impl<T> Dy for Sd<T> { #[verifier::external_body] fn m(&self) { let _p = PanickingDrop(1); } }
pub struct Sq<T>(pub T);
impl<T> Dy for Sq<T> { #[verifier::external_body] fn m(&self) { } }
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
    pub fn go<T>(&self, d: T) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            let s = Sd(1u8); let r: &dyn Dy = &s; r.m();
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
}
} // verus!
fn main() {}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this calls `Dy::m`, which may drop a `PanickingDrop`, whose `Drop` impl is not verified")
}
test_verify_one_file! {
    // the same in a `no_unwind` body
    #[test] dyn_from_uninstantiated_generic_function_independent_of_parameter_nounwind r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
#[verifier::external_body] pub fn eat_ext_nu<T>(t: T) opens_invariants none no_unwind { }
pub struct Quiet(pub u8);
impl Drop for Quiet { fn drop(&mut self) opens_invariants none no_unwind { } }
pub fn mkq() -> (q: Quiet) opens_invariants none no_unwind { Quiet(0) }
pub trait Dy { fn m(&self) opens_invariants none no_unwind; }
pub struct Sd<T>(pub T);
impl<T> Dy for Sd<T> { #[verifier::external_body] fn m(&self) { let _p = PanickingDrop(1); } }
pub struct Sq<T>(pub T);
impl<T> Dy for Sq<T> { #[verifier::external_body] fn m(&self) { } }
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
    pub fn go<T>(&self, d: T) no_unwind {
        proof { use_type_invariant(self); }
            let s = Sd(1u8); let r: &dyn Dy = &s; r.m();
    }
}
} // verus!
fn main() {}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this calls `Dy::m`, which may drop a `PanickingDrop`, whose `Drop` impl is not verified")
}
test_verify_one_file! {
    // control: the vtable method of the type does not drop anything
    #[test] dyn_from_uninstantiated_generic_function_control_quiet_method_is_accepted r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
#[verifier::external_body] pub fn eat_ext_nu<T>(t: T) opens_invariants none no_unwind { }
pub struct Quiet(pub u8);
impl Drop for Quiet { fn drop(&mut self) opens_invariants none no_unwind { } }
pub fn mkq() -> (q: Quiet) opens_invariants none no_unwind { Quiet(0) }
pub trait Dy { fn m(&self) opens_invariants none no_unwind; }
pub struct Sd<T>(pub T);
impl<T> Dy for Sd<T> { #[verifier::external_body] fn m(&self) { let _p = PanickingDrop(1); } }
pub struct Sq<T>(pub T);
impl<T> Dy for Sq<T> { #[verifier::external_body] fn m(&self) { } }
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
    pub fn go<T>(&self, d: T) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            let s = Sq(1u8); let r: &dyn Dy = &s; r.m();
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
}
} // verus!
fn main() {}
"#.to_string() => Ok(())
}
test_verify_one_file! {
    // control: the type that is coerced has no method that drops an unverified type (the other type with such a method is not coerced here)
    #[test] dyn_from_uninstantiated_generic_function_control_other_type_is_accepted r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
#[verifier::external_body] pub fn eat_ext_nu<T>(t: T) opens_invariants none no_unwind { }
pub struct Quiet(pub u8);
impl Drop for Quiet { fn drop(&mut self) opens_invariants none no_unwind { } }
pub fn mkq() -> (q: Quiet) opens_invariants none no_unwind { Quiet(0) }
pub trait Dy { fn m(&self) opens_invariants none no_unwind; }
pub struct Sd<T>(pub T);
impl<T> Dy for Sd<T> { #[verifier::external_body] fn m(&self) { let _p = PanickingDrop(1); } }
pub struct Sq<T>(pub T);
impl<T> Dy for Sq<T> { #[verifier::external_body] fn m(&self) { } }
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
    pub fn go<T>(&self, d: T) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            let s = Sq(d); let r: &dyn Dy = &s; r.m();
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
}
} // verus!
fn main() {}
"#.to_string() => Ok(())
}
test_verify_one_file! {
    // a generic function with bounds on its parameter calls a function with arguments that do not mention the parameter: the callee is read as in a function that is not generic, whatever the bounds say
    #[test] where_clause_of_generic_function_callee_without_parameter_is_read_as_in_any_instance r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
#[verifier::external_body] pub fn eat_ext_nu<T>(t: T) opens_invariants none no_unwind { }
pub struct Quiet(pub u8);
impl Drop for Quiet { fn drop(&mut self) opens_invariants none no_unwind { } }
pub fn mkq() -> (q: Quiet) opens_invariants none no_unwind { Quiet(0) }
pub trait Tr { type A; fn make() -> Self::A; }
pub struct W;
impl Tr for W { type A = PanickingDrop; #[verifier::external_body] fn make() -> PanickingDrop { PanickingDrop(1) } }
pub struct Wq;
impl Tr for Wq { type A = Quiet; #[verifier::external_body] fn make() -> Quiet { Quiet(0) } }
pub trait Mark { }
impl Mark for u8 { }
#[verifier::external_body] pub fn mk<U: Tr>() -> (a: U::A) opens_invariants none no_unwind { U::make() }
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
    pub fn go<T>(&self, d: T) where T: Mark + Copy {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat_ext_nu(mk::<W>());
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
}
} // verus!
fn main() {}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this calls `eat_ext_nu`, which may drop a")
}
test_verify_one_file! {
    // control: the associated type of the callee has a `Drop` impl that cannot unwind
    #[test] where_clause_of_generic_function_callee_without_parameter_control_quiet_type_is_accepted r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
#[verifier::external_body] pub fn eat_ext_nu<T>(t: T) opens_invariants none no_unwind { }
pub struct Quiet(pub u8);
impl Drop for Quiet { fn drop(&mut self) opens_invariants none no_unwind { } }
pub fn mkq() -> (q: Quiet) opens_invariants none no_unwind { Quiet(0) }
pub trait Tr { type A; fn make() -> Self::A; }
pub struct W;
impl Tr for W { type A = PanickingDrop; #[verifier::external_body] fn make() -> PanickingDrop { PanickingDrop(1) } }
pub struct Wq;
impl Tr for Wq { type A = Quiet; #[verifier::external_body] fn make() -> Quiet { Quiet(0) } }
pub trait Mark { }
impl Mark for u8 { }
#[verifier::external_body] pub fn mk<U: Tr>() -> (a: U::A) opens_invariants none no_unwind { U::make() }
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
    pub fn go<T>(&self, d: T) where T: Mark + Copy {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            eat_ext_nu(mk::<Wq>());
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
}
} // verus!
fn main() {}
"#.to_string() => Ok(())
}
test_verify_one_file! {
    // a `dyn` value is made, in an invariant block of a generic function that nothing instantiates, from a type that mentions the type parameter (`Sd<T>`): the vtable method of the impl `impl<T> Dy for Sd<T>`, which is selected without knowing `T`, is read with the parameter kept, and drops an unverified type
    #[test] dyn_from_type_that_mentions_parameter_in_invariant_block r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
pub trait Dy { fn m(&self) opens_invariants none no_unwind; }
pub struct Sd<T>(pub T);
impl<T> Dy for Sd<T> { #[verifier::external_body] fn m(&self) { let _p = PanickingDrop(1); } }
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
    pub fn go<T>(&self, d: T) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            let s = Sd(d); let r: &dyn Dy = &s; r.m();
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
}
} // verus!
fn main() {}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this calls `Dy::m`, which may drop a `PanickingDrop`, whose `Drop` impl is not verified")
}
test_verify_one_file! {
    // the same, from a `Box<Sd<T>>` that is borrowed as the `dyn` value
    #[test] dyn_from_type_that_mentions_parameter_in_invariant_block_box r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
pub trait Dy { fn m(&self) opens_invariants none no_unwind; }
pub struct Sd<T>(pub T);
impl<T> Dy for Sd<T> { #[verifier::external_body] fn m(&self) { let _p = PanickingDrop(1); } }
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
    pub fn go<T>(&self, d: T) {
        proof { use_type_invariant(self); }
        let b = Box::new(Sd(d));
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            let r: &dyn Dy = &*b; r.m();
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
}
} // verus!
fn main() {}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this calls `Dy::m`, which may drop a `PanickingDrop`, whose `Drop` impl is not verified")
}
test_verify_one_file! {
    // the same, from a `&mut Sd<T>`
    #[test] dyn_from_type_that_mentions_parameter_in_invariant_block_mut_ref r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
pub trait Dy { fn m(&self) opens_invariants none no_unwind; }
pub struct Sd<T>(pub T);
impl<T> Dy for Sd<T> { #[verifier::external_body] fn m(&self) { let _p = PanickingDrop(1); } }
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
    pub fn go<T>(&self, d: T) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            let mut s = Sd(d); let r: &mut dyn Dy = &mut s; r.m();
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
}
} // verus!
fn main() {}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this calls `Dy::m`, which may drop a `PanickingDrop`, whose `Drop` impl is not verified")
}
test_verify_one_file! {
    // the same in a `no_unwind` body
    #[test] dyn_from_type_that_mentions_parameter_in_nounwind_body r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
pub trait Dy { fn m(&self) opens_invariants none no_unwind; }
pub struct Sd<T>(pub T);
impl<T> Dy for Sd<T> { #[verifier::external_body] fn m(&self) { let _p = PanickingDrop(1); } }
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
    pub fn go<T>(&self, d: T) no_unwind {
        let s = Sd(d); let r: &dyn Dy = &s; r.m();
    }
}
} // verus!
fn main() {}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this calls `Dy::m`, which may drop a `PanickingDrop`, whose `Drop` impl is not verified")
}
test_verify_one_file! {
    // the `dyn` value is made in the generic function and called in another function, whose invariant block relies on no unwinding: the vtable method is one that every `dyn` call of the trait method may reach
    #[test] dyn_from_type_that_mentions_parameter_called_in_other_function r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
pub trait Dy { fn m(&self) opens_invariants none no_unwind; }
pub struct Sd<T>(pub T);
impl<T> Dy for Sd<T> { #[verifier::external_body] fn m(&self) { let _p = PanickingDrop(1); } }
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
    pub fn zap(&self, r: &dyn Dy) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            r.m();
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
    pub fn go<T>(&self, d: T) { let s = Sd(d); let r: &dyn Dy = &s; self.zap(r); }
}
} // verus!
fn main() {}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this calls `Dy::m`, which may drop a `PanickingDrop`, whose `Drop` impl is not verified")
}
test_verify_one_file! {
    // the vtable of a trait lists the methods of its supertraits: the method of the supertrait impl is read too
    #[test] dyn_from_type_that_mentions_parameter_supertrait_method r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
pub trait Dy { fn m(&self) opens_invariants none no_unwind; }
pub struct Sd<T>(pub T);
pub trait Sup { fn s(&self) opens_invariants none no_unwind; }
pub trait Dz: Sup { fn m(&self) opens_invariants none no_unwind; }
impl<T> Sup for Sd<T> { #[verifier::external_body] fn s(&self) { let _p = PanickingDrop(1); } }
impl<T> Dz for Sd<T> { #[verifier::external_body] fn m(&self) { } }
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
    pub fn go<T>(&self, d: T) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            let s = Sd(d); let r: &dyn Dz = &s; r.s();
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
}
} // verus!
fn main() {}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this calls `Sup::s`, which may drop a `PanickingDrop`, whose `Drop` impl is not verified")
}
test_verify_one_file! {
    // the impl needs a bound that the function states (`T: Tr2`): it is selected in every instance, so its method is read
    #[test] dyn_from_type_that_mentions_parameter_impl_with_bound_on_parameter r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
pub trait Dy { fn m(&self) opens_invariants none no_unwind; }
pub struct Sd<T>(pub T);
pub trait Tr2 {}
impl Tr2 for u8 {}
impl<T: Tr2> Dy for Sd<T> { #[verifier::external_body] fn m(&self) { let _p = PanickingDrop(1); } }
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
    pub fn go<T: Tr2 + 'static>(&self, d: T) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            let s = Sd(d); let r: &dyn Dy = &s; r.m();
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
}
} // verus!
fn main() {}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this calls `Dy::m`, which may drop a `PanickingDrop`, whose `Drop` impl is not verified")
}
test_verify_one_file! {
    // control: the vtable method drops only a value of the type parameter, which the check does not see (the instances decide it)
    #[test] dyn_from_type_that_mentions_parameter_control_method_drops_only_the_parameter r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
pub trait Dy { fn m(&self) opens_invariants none no_unwind; }
pub struct Sd<T>(pub T);
impl<T> Dy for Sd<T> { #[verifier::external_body] fn m(&self) { let _o: Option<T> = None; } }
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
    pub fn go<T>(&self, d: T) {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            let s = Sd(d); let r: &dyn Dy = &s; r.m();
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
}
} // verus!
fn main() {}
"#.to_string() => Ok(())
}
test_verify_one_file! {
    // control: the only impl is for `Sd<u8>` and the function says `Sd<T>: Dy` in a bound, so the impl cannot be selected without the parameter: not seen
    #[test] dyn_from_type_that_mentions_parameter_control_impl_selected_by_the_parameter r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
pub trait Dy { fn m(&self) opens_invariants none no_unwind; }
pub struct Sd<T>(pub T);
impl Dy for Sd<u8> { #[verifier::external_body] fn m(&self) { let _p = PanickingDrop(1); } }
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
    pub fn go<T>(&self, d: T) where Sd<T>: Dy {
        proof { use_type_invariant(self); }
        open_local_invariant!(self.inv.borrow() => g => {
            self.cell.write(Tracked(&mut g), 0u32);
            let s = Sd(d); let r: &dyn Dy = &s; r.m();
            self.cell.write(Tracked(&mut g), 1u32);
        });
    }
}
} // verus!
fn main() {}
"#.to_string() => Ok(())
}
test_verify_one_file! {
    // the same in an atomic invariant block, where running a `Drop` impl is not one atomic step
    #[test] dyn_from_type_that_mentions_parameter_in_atomic_invariant_block r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
pub trait Dy { fn m(&self) opens_invariants none no_unwind; }
pub struct Sd<T>(pub T);
impl<T> Dy for Sd<T> { #[verifier::external_body] fn m(&self) { let _p = PanickingDrop(1); } }
#[verifier::atomic] #[verifier::external_body]
pub fn atdy(d: &dyn Dy) opens_invariants none no_unwind { d.m(); }
pub struct P;
impl InvariantPredicate<int, u8> for P { open spec fn inv(k: int, v: u8) -> bool { true } }
pub fn go_atomic<T>(Tracked(i): Tracked<&AtomicInvariant<int, u8, P>>, d: T) {
    open_atomic_invariant!(i => inner => { let s = Sd(d); let r: &dyn Dy = &s; atdy(r); });
}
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
}
} // verus!
fn main() {}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "this calls `atdy`, which may drop a `PanickingDrop`, but running its `Drop` impl is not one atomic step")
}
test_verify_one_file! {
    // a function that calls itself with its two type arguments swapped has two instances, not endless ones
    #[test] finite_recursion_swapping_type_arguments_is_accepted r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
use std::marker::PhantomData;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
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
}
pub struct Quiet(pub u8);
impl Drop for Quiet { fn drop(&mut self) opens_invariants none no_unwind { } }
pub fn mkq() -> (q: Quiet) opens_invariants none no_unwind { Quiet(0) }
pub fn sw<A, B>(n: u64, a: PhantomData<A>, b: PhantomData<B>) decreases n opens_invariants none no_unwind { if n > 0 { sw(n - 1, b, a); } }
pub fn go4<T>(h: &Holder, d: T) { proof { use_type_invariant(h); } open_local_invariant!(h.inv.borrow() => g => {
 h.cell.write(Tracked(&mut g), 0u32);
 sw(3, PhantomData::<T>, PhantomData::<PanickingDrop>);
 h.cell.write(Tracked(&mut g), 1u32);
 }); }
} // verus!
fn main() {}
"#.to_string() => Ok(())
}
test_verify_one_file! {
    // a function that calls itself with a fixed type for one argument has two instances
    #[test] finite_recursion_calling_a_base_instance_is_accepted r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
use std::marker::PhantomData;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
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
}
pub struct Quiet(pub u8);
impl Drop for Quiet { fn drop(&mut self) opens_invariants none no_unwind { } }
pub fn mkq() -> (q: Quiet) opens_invariants none no_unwind { Quiet(0) }
pub fn sw<A, B>(n: u64, a: PhantomData<A>, b: PhantomData<B>) decreases n opens_invariants none no_unwind { if n > 0 { sw::<A, Quiet>(n - 1, PhantomData, PhantomData); } }
pub fn go4<T>(h: &Holder, d: T) { proof { use_type_invariant(h); } open_local_invariant!(h.inv.borrow() => g => {
 h.cell.write(Tracked(&mut g), 0u32);
 sw(3, PhantomData::<T>, PhantomData::<PanickingDrop>);
 h.cell.write(Tracked(&mut g), 1u32);
 }); }
} // verus!
fn main() {}
"#.to_string() => Ok(())
}
test_verify_one_file! {
    // the same with values
    #[test] finite_recursion_swapping_values_is_accepted r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
use std::marker::PhantomData;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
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
}
pub struct Quiet(pub u8);
impl Drop for Quiet { fn drop(&mut self) opens_invariants none no_unwind { } }
pub fn mkq() -> (q: Quiet) opens_invariants none no_unwind { Quiet(0) }
pub fn sv<A, B>(n: u64, a: A, b: B) -> (r: (A, B)) decreases n opens_invariants none no_unwind { if n > 0 { let (y, x) = sv(n - 1, b, a); (x, y) } else { (a, b) } }
pub fn go4<T>(h: &Holder, d: T) { proof { use_type_invariant(h); } open_local_invariant!(h.inv.borrow() => g => {
 h.cell.write(Tracked(&mut g), 0u32);
 let _r = sv(3, d, mkq());
 h.cell.write(Tracked(&mut g), 1u32);
 }); }
} // verus!
fn main() {}
"#.to_string() => Ok(())
}
test_verify_one_file! {
    // the swap where the caller is a `no_unwind` function
    #[test] finite_recursion_swapping_type_arguments_in_no_unwind_body_is_accepted r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
use std::marker::PhantomData;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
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
}
pub fn sw<A, B>(n: u64, a: PhantomData<A>, b: PhantomData<B>) decreases n opens_invariants none no_unwind { if n > 0 { sw(n - 1, b, a); } }
pub fn go4<T>(h: &Holder, d: T) opens_invariants none no_unwind { sw(3, PhantomData::<T>, PhantomData::<PanickingDrop>); }
} // verus!
fn main() {}
"#.to_string() => Ok(())
}
test_verify_one_file! {
    // control: the instances are finite, and one of them drops a value whose `Drop` impl is not verified: the finding is that of the drop
    #[test] finite_recursion_swap_that_reaches_a_drop_is_rejected r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
use std::marker::PhantomData;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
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
}
#[verifier::external_body] pub fn mkp() -> (p: PanickingDrop) opens_invariants none no_unwind { PanickingDrop(1) }
pub fn sw<A, B>(n: u64, a: A, b: B) decreases n opens_invariants none no_unwind { if n > 0 { sw(n - 1, b, a); } }
pub fn go4<T>(h: &Holder, d: T) { proof { use_type_invariant(h); } open_local_invariant!(h.inv.borrow() => g => {
 h.cell.write(Tracked(&mut g), 0u32);
 sw(3, d, mkp());
 h.cell.write(Tracked(&mut g), 1u32);
 }); }
} // verus!
fn main() {}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "may drop a `PanickingDrop`")
}
test_verify_one_file! {
    // the arguments swap and one of them also grows: the instances do not end, and the check says so
    #[test] endless_instances_swap_that_also_grows_is_rejected r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
use std::marker::PhantomData;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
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
}
pub struct Quiet(pub u8);
impl Drop for Quiet { fn drop(&mut self) opens_invariants none no_unwind { } }
pub fn mkq() -> (q: Quiet) opens_invariants none no_unwind { Quiet(0) }
pub fn sg<A, B>(n: u64, a: A, b: B) decreases n opens_invariants none no_unwind { if n > 0 { sg(n - 1, b, (a,)); } }
pub fn go4<T>(h: &Holder, d: T) { proof { use_type_invariant(h); } open_local_invariant!(h.inv.borrow() => g => {
 h.cell.write(Tracked(&mut g), 0u32);
 sg(3, d, mkq());
 h.cell.write(Tracked(&mut g), 1u32);
 }); }
} // verus!
fn main() {}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "cannot follow the recursion")
}
test_verify_one_file! {
    // a verified generic function that nothing instantiates calls an unverified generic callee that makes a `dyn` value from a type that mentions the parameter, and calls the method through it in an invariant block
    #[test] own_instance_dyn_made_in_unverified_callee_from_parameter r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
use std::marker::PhantomData;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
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
}
pub trait Dy { fn m(&self) opens_invariants none no_unwind; }
pub struct Sd<T>(pub T);
impl<T> Dy for Sd<T> { #[verifier::external_body] fn m(&self) { let _p = PanickingDrop(1); } }
#[verifier::external_body] pub fn mkdr<U: 'static>(u: U) -> (r: &'static dyn Dy) opens_invariants none no_unwind { Box::leak(Box::new(Sd(u))) }
pub fn go4<T: 'static>(h: &Holder, d: T) { proof { use_type_invariant(h); } open_local_invariant!(h.inv.borrow() => g => {
 h.cell.write(Tracked(&mut g), 0u32);
 let r = mkdr(d); r.m();
 h.cell.write(Tracked(&mut g), 1u32);
 }); }
} // verus!
fn main() {}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "which may drop a `PanickingDrop`, whose `Drop` impl is not verified")
}
test_verify_one_file! {
    // the callee makes the `dyn` value from a type that does not mention its parameter
    #[test] own_instance_dyn_made_in_unverified_callee_from_type_independent_of_parameter r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
use std::marker::PhantomData;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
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
}
pub trait Dy { fn m(&self) opens_invariants none no_unwind; }
pub struct Sd<T>(pub T);
impl<T> Dy for Sd<T> { #[verifier::external_body] fn m(&self) { let _p = PanickingDrop(1); } }
#[verifier::external_body] pub fn mkdi<U>(u: U) -> (r: &'static dyn Dy) opens_invariants none no_unwind { Box::leak(Box::new(Sd(1u8))) }
pub fn go4<T: 'static>(h: &Holder, d: T) { proof { use_type_invariant(h); } open_local_invariant!(h.inv.borrow() => g => {
 h.cell.write(Tracked(&mut g), 0u32);
 let r = mkdi(d); r.m();
 h.cell.write(Tracked(&mut g), 1u32);
 }); }
} // verus!
fn main() {}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "which may drop a `PanickingDrop`, whose `Drop` impl is not verified")
}
test_verify_one_file! {
    // the callee makes a `Box<dyn Tr>` and leaks it
    #[test] own_instance_box_dyn_made_in_unverified_callee_from_parameter r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
use std::marker::PhantomData;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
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
}
pub trait Dy { fn m(&self) opens_invariants none no_unwind; }
pub struct Sd<T>(pub T);
impl<T> Dy for Sd<T> { #[verifier::external_body] fn m(&self) { let _p = PanickingDrop(1); } }
#[verifier::external_body] pub fn conv<U: 'static>(u: U) -> (r: &'static dyn Dy) opens_invariants none no_unwind { let b: Box<dyn Dy> = Box::new(Sd(u)); Box::leak(b) }
pub fn go4<T: 'static>(h: &Holder, d: T) { proof { use_type_invariant(h); } open_local_invariant!(h.inv.borrow() => g => {
 h.cell.write(Tracked(&mut g), 0u32);
 let r = conv(d); r.m();
 h.cell.write(Tracked(&mut g), 1u32);
 }); }
} // verus!
fn main() {}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "which may drop a `PanickingDrop`, whose `Drop` impl is not verified")
}
test_verify_one_file! {
    // control: the method that the vtable lists does not drop anything that panics
    #[test] own_instance_dyn_made_in_unverified_callee_control_quiet_method r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
use std::marker::PhantomData;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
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
}
pub trait Dy { fn m(&self) opens_invariants none no_unwind; }
pub struct Sd<T>(pub T);
impl<T> Dy for Sd<T> { #[verifier::external_body] fn m(&self) { } }
#[verifier::external_body] pub fn mkdr<U: 'static>(u: U) -> (r: &'static dyn Dy) opens_invariants none no_unwind { Box::leak(Box::new(Sd(u))) }
pub fn go4<T: 'static>(h: &Holder, d: T) { proof { use_type_invariant(h); } open_local_invariant!(h.inv.borrow() => g => {
 h.cell.write(Tracked(&mut g), 0u32);
 let r = mkdr(d); r.m();
 h.cell.write(Tracked(&mut g), 1u32);
 }); }
} // verus!
fn main() {}
"#.to_string() => Ok(())
}
test_verify_one_file! {
    // the `dyn` value is made two calls away from the function
    #[test] own_instance_dyn_made_in_callee_of_callee r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
use std::marker::PhantomData;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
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
}
pub trait Dy { fn m(&self) opens_invariants none no_unwind; }
pub struct Sd<T>(pub T);
impl<T> Dy for Sd<T> { #[verifier::external_body] fn m(&self) { let _p = PanickingDrop(1); } }
#[verifier::external_body] pub fn mkdr<U: 'static>(u: U) -> (r: &'static dyn Dy) opens_invariants none no_unwind { Box::leak(Box::new(Sd(u))) }
#[verifier::external_body] pub fn via<U: 'static>(u: U) -> (r: &'static dyn Dy) opens_invariants none no_unwind { mkdr(u) }
pub fn go4<T: 'static>(h: &Holder, d: T) { proof { use_type_invariant(h); } open_local_invariant!(h.inv.borrow() => g => {
 h.cell.write(Tracked(&mut g), 0u32);
 let r = via(d); r.m();
 h.cell.write(Tracked(&mut g), 1u32);
 }); }
} // verus!
fn main() {}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "which may drop a `PanickingDrop`, whose `Drop` impl is not verified")
}
test_verify_one_file! {
    // a `Box<dyn Tr>` next to the parameter in one argument of a verified generic callee that drops it, in a function that nothing instantiates
    #[test] own_instance_box_dyn_next_to_parameter_in_one_argument r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
use std::marker::PhantomData;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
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
}
pub trait Dd2 { }
impl Dd2 for PanickingDrop { }
pub fn eat2<A, B>(a: A, b: B) opens_invariants none no_unwind { }
#[verifier::external_body] pub fn mkd() -> (x: Box<dyn Dd2>) opens_invariants none no_unwind { Box::new(PanickingDrop(1)) }
pub fn go4<T>(h: &Holder, d: T) { proof { use_type_invariant(h); } open_local_invariant!(h.inv.borrow() => g => {
 h.cell.write(Tracked(&mut g), 0u32);
 eat2((d, mkd()), 1u8);
 h.cell.write(Tracked(&mut g), 1u32);
 }); }
} // verus!
fn main() {}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "whose drop glue is not known here")
}
test_verify_one_file! {
    // the same in separate arguments, in a function that nothing instantiates
    #[test] own_instance_box_dyn_next_to_parameter_in_separate_arguments r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
use std::marker::PhantomData;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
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
}
pub trait Dd2 { }
impl Dd2 for PanickingDrop { }
pub fn eat2<A, B>(a: A, b: B) opens_invariants none no_unwind { }
#[verifier::external_body] pub fn mkd() -> (x: Box<dyn Dd2>) opens_invariants none no_unwind { Box::new(PanickingDrop(1)) }
pub fn go4<T>(h: &Holder, d: T) { proof { use_type_invariant(h); } open_local_invariant!(h.inv.borrow() => g => {
 h.cell.write(Tracked(&mut g), 0u32);
 eat2(d, mkd());
 h.cell.write(Tracked(&mut g), 1u32);
 }); }
} // verus!
fn main() {}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "whose drop glue is not known here")
}
test_verify_one_file! {
    // an `Rc<dyn Tr>`, in a function that nothing instantiates
    #[test] own_instance_rc_dyn_next_to_parameter r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
use std::marker::PhantomData;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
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
}
pub trait Dd2 { }
impl Dd2 for PanickingDrop { }
pub fn eat2<A, B>(a: A, b: B) opens_invariants none no_unwind { }
#[verifier::external_body] pub fn mkd() -> (x: std::rc::Rc<dyn Dd2>) opens_invariants none no_unwind { std::rc::Rc::new(PanickingDrop(1)) }
pub fn go4<T>(h: &Holder, d: T) { proof { use_type_invariant(h); } open_local_invariant!(h.inv.borrow() => g => {
 h.cell.write(Tracked(&mut g), 0u32);
 eat2(d, mkd());
 h.cell.write(Tracked(&mut g), 1u32);
 }); }
} // verus!
fn main() {}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "whose drop glue is not known here")
}
test_verify_one_file! {
    // a `Vec<Box<dyn Tr>>`, in a function that nothing instantiates
    #[test] own_instance_vec_of_box_dyn_next_to_parameter r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
use std::marker::PhantomData;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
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
}
pub trait Dd2 { }
impl Dd2 for PanickingDrop { }
pub fn eat2<A, B>(a: A, b: B) opens_invariants none no_unwind { }
#[verifier::external_body] pub fn mkd() -> (x: Vec<Box<dyn Dd2>>) opens_invariants none no_unwind { vec![Box::new(PanickingDrop(1))] }
pub fn go4<T>(h: &Holder, d: T) { proof { use_type_invariant(h); } open_local_invariant!(h.inv.borrow() => g => {
 h.cell.write(Tracked(&mut g), 0u32);
 eat2(d, mkd());
 h.cell.write(Tracked(&mut g), 1u32);
 }); }
} // verus!
fn main() {}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "whose drop glue is not known here")
}
test_verify_one_file! {
    // an `Option<Box<dyn Tr>>`, in a function that nothing instantiates
    #[test] own_instance_option_box_dyn_next_to_parameter r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
use std::marker::PhantomData;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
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
}
pub trait Dd2 { }
impl Dd2 for PanickingDrop { }
pub fn eat2<A, B>(a: A, b: B) opens_invariants none no_unwind { }
#[verifier::external_body] pub fn mkd() -> (x: Option<Box<dyn Dd2>>) opens_invariants none no_unwind { Some(Box::new(PanickingDrop(1))) }
pub fn go4<T>(h: &Holder, d: T) { proof { use_type_invariant(h); } open_local_invariant!(h.inv.borrow() => g => {
 h.cell.write(Tracked(&mut g), 0u32);
 eat2(d, mkd());
 h.cell.write(Tracked(&mut g), 1u32);
 }); }
} // verus!
fn main() {}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "whose drop glue is not known here")
}
test_verify_one_file! {
    // a `Box<dyn Tr + Send>`, in a function that nothing instantiates
    #[test] own_instance_box_dyn_send_next_to_parameter r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
use std::marker::PhantomData;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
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
}
pub trait Dd2 { }
impl Dd2 for PanickingDrop { }
pub fn eat2<A, B>(a: A, b: B) opens_invariants none no_unwind { }
#[verifier::external_body] pub fn mkd() -> (x: Box<dyn Dd2 + Send>) opens_invariants none no_unwind { Box::new(PanickingDrop(1)) }
pub fn go4<T>(h: &Holder, d: T) { proof { use_type_invariant(h); } open_local_invariant!(h.inv.borrow() => g => {
 h.cell.write(Tracked(&mut g), 0u32);
 eat2(d, mkd());
 h.cell.write(Tracked(&mut g), 1u32);
 }); }
} // verus!
fn main() {}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "whose drop glue is not known here")
}
test_verify_one_file! {
    // the `Box<dyn Tr>` is the type argument of a generic method of a type that holds the parameter
    #[test] own_instance_box_dyn_next_to_parameter_in_generic_method r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
use std::marker::PhantomData;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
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
}
pub trait Dd2 { }
impl Dd2 for PanickingDrop { }
pub fn eat2<A, B>(a: A, b: B) opens_invariants none no_unwind { }
#[verifier::external_body] pub fn mkd() -> (x: Box<dyn Dd2>) opens_invariants none no_unwind { Box::new(PanickingDrop(1)) }
pub struct Hh<U>(pub U);
impl<U> Hh<U> { pub fn run<B>(self, b: B) opens_invariants none no_unwind { } }
pub fn go4<T>(h: &Holder, d: T) { proof { use_type_invariant(h); } open_local_invariant!(h.inv.borrow() => g => {
 h.cell.write(Tracked(&mut g), 0u32);
 Hh(d).run(mkd());
 h.cell.write(Tracked(&mut g), 1u32);
 }); }
} // verus!
fn main() {}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "whose drop glue is not known here")
}
test_verify_one_file! {
    // the method is called through a `dyn Tr<T>` value made in the function: the trait arguments mention the parameter
    #[test] own_instance_call_through_dyn_with_trait_argument_of_parameter r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
use std::marker::PhantomData;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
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
}
pub trait Dg<U> { fn m(&self) opens_invariants none no_unwind; }
pub struct Sd<T>(pub T);
impl<T, U> Dg<U> for Sd<T> { #[verifier::external_body] fn m(&self) { let _p = PanickingDrop(1); } }
pub fn go4<T>(h: &Holder, d: T) { proof { use_type_invariant(h); } open_local_invariant!(h.inv.borrow() => g => {
 h.cell.write(Tracked(&mut g), 0u32);
 let s = Sd(d); let r: &dyn Dg<T> = &s; r.m();
 h.cell.write(Tracked(&mut g), 1u32);
 }); }
} // verus!
fn main() {}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "Dg::m")
}
test_verify_one_file! {
    // control: the method does not drop anything that panics
    #[test] own_instance_call_through_dyn_with_trait_argument_of_parameter_control_quiet_method r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
use std::marker::PhantomData;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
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
}
pub trait Dg<U> { fn m(&self) opens_invariants none no_unwind; }
pub struct Sd<T>(pub T);
impl<T, U> Dg<U> for Sd<T> { #[verifier::external_body] fn m(&self) { } }
pub fn go4<T>(h: &Holder, d: T) { proof { use_type_invariant(h); } open_local_invariant!(h.inv.borrow() => g => {
 h.cell.write(Tracked(&mut g), 0u32);
 let s = Sd(d); let r: &dyn Dg<T> = &s; r.m();
 h.cell.write(Tracked(&mut g), 1u32);
 }); }
} // verus!
fn main() {}
"#.to_string() => Ok(())
}
test_verify_one_file! {
    // the call is in a generic callee that gets the `dyn Tr<U>` value
    #[test] own_instance_call_through_dyn_with_trait_argument_in_generic_callee r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
use std::marker::PhantomData;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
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
}
pub trait Dg<U> { fn m(&self) opens_invariants none no_unwind; }
pub struct Sd<T>(pub T);
impl<T, U> Dg<U> for Sd<T> { #[verifier::external_body] fn m(&self) { let _p = PanickingDrop(1); } }
pub fn callg<U>(r: &dyn Dg<U>) opens_invariants none no_unwind { r.m(); }
pub fn go4<T>(h: &Holder, d: T) { proof { use_type_invariant(h); } open_local_invariant!(h.inv.borrow() => g => {
 h.cell.write(Tracked(&mut g), 0u32);
 let s = Sd(d); let r: &dyn Dg<T> = &s; callg(r);
 h.cell.write(Tracked(&mut g), 1u32);
 }); }
} // verus!
fn main() {}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "Dg::m")
}

test_verify_one_file! {
    // the callee returns a `dyn` value from a constant
    #[test] const_dyn_in_unverified_callee_of_uninstantiated_generic r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
use std::marker::PhantomData;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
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
}
pub trait Dy { fn m(&self) opens_invariants none no_unwind; }
pub struct Sq;
impl Dy for Sq { #[verifier::external_body] fn m(&self) { } }
pub struct Sd<T>(pub T);
impl<T> Dy for Sd<T> { #[verifier::external_body] fn m(&self) { let _p = PanickingDrop(1); } }
#[verifier::external_body] pub fn mkqd() -> (r: &'static dyn Dy) opens_invariants none no_unwind { &Sq }
#[verifier::external] const SPC: &dyn Dy = &Sd(1u8);
#[verifier::external_body] pub fn mk<U: 'static>(u: U) -> (r: &'static dyn Dy) opens_invariants none no_unwind { SPC }
pub fn go4<T: 'static>(h: &Holder, d: T) { proof { use_type_invariant(h); } let q = mkqd(); open_local_invariant!(h.inv.borrow() => g => {
 h.cell.write(Tracked(&mut g), 0u32);
 let r = mk(d); r.m(); q.m();
 h.cell.write(Tracked(&mut g), 1u32);
 }); }
} // verus!
fn main() {}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "which may drop a `PanickingDrop`, whose `Drop` impl is not verified")
}
test_verify_one_file! {
    // the constant holds a `dyn` value of a type whose method is quiet
    #[test] const_dyn_in_unverified_callee_control_quiet r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
use std::marker::PhantomData;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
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
}
pub trait Dy { fn m(&self) opens_invariants none no_unwind; }
pub struct Sq;
impl Dy for Sq { #[verifier::external_body] fn m(&self) { } }
pub struct Sd<T>(pub T);
impl<T> Dy for Sd<T> { #[verifier::external_body] fn m(&self) { let _p = PanickingDrop(1); } }
#[verifier::external_body] pub fn mkqd() -> (r: &'static dyn Dy) opens_invariants none no_unwind { &Sq }
#[verifier::external] const SPC: &dyn Dy = &Sq;
#[verifier::external_body] pub fn mk<U: 'static>(u: U) -> (r: &'static dyn Dy) opens_invariants none no_unwind { SPC }
pub fn go4<T: 'static>(h: &Holder, d: T) { proof { use_type_invariant(h); } let q = mkqd(); open_local_invariant!(h.inv.borrow() => g => {
 h.cell.write(Tracked(&mut g), 0u32);
 let r = mk(d); r.m(); q.m();
 h.cell.write(Tracked(&mut g), 1u32);
 }); }
} // verus!
fn main() {}
"#.to_string() => Ok(())
}
test_verify_one_file! {
    // the `dyn` value is in an array in a constant
    #[test] const_dyn_array_in_unverified_callee r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
use std::marker::PhantomData;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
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
}
pub trait Dy { fn m(&self) opens_invariants none no_unwind; }
pub struct Sq;
impl Dy for Sq { #[verifier::external_body] fn m(&self) { } }
pub struct Sd<T>(pub T);
impl<T> Dy for Sd<T> { #[verifier::external_body] fn m(&self) { let _p = PanickingDrop(1); } }
#[verifier::external_body] pub fn mkqd() -> (r: &'static dyn Dy) opens_invariants none no_unwind { &Sq }
#[verifier::external] const SPA: [&dyn Dy; 1] = [&Sd(1u8)];
#[verifier::external_body] pub fn mk<U: 'static>(u: U) -> (r: &'static dyn Dy) opens_invariants none no_unwind { SPA[0] }
pub fn go4<T: 'static>(h: &Holder, d: T) { proof { use_type_invariant(h); } let q = mkqd(); open_local_invariant!(h.inv.borrow() => g => {
 h.cell.write(Tracked(&mut g), 0u32);
 let r = mk(d); r.m(); q.m();
 h.cell.write(Tracked(&mut g), 1u32);
 }); }
} // verus!
fn main() {}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "which may drop a `PanickingDrop`, whose `Drop` impl is not verified")
}
test_verify_one_file! {
    // the constant is the result of a `const fn`
    #[test] const_dyn_from_const_fn_in_unverified_callee r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
use std::marker::PhantomData;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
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
}
pub trait Dy { fn m(&self) opens_invariants none no_unwind; }
pub struct Sq;
impl Dy for Sq { #[verifier::external_body] fn m(&self) { } }
pub struct Sd<T>(pub T);
impl<T> Dy for Sd<T> { #[verifier::external_body] fn m(&self) { let _p = PanickingDrop(1); } }
#[verifier::external_body] pub fn mkqd() -> (r: &'static dyn Dy) opens_invariants none no_unwind { &Sq }
#[verifier::external] const fn mkc() -> &'static dyn Dy { &Sd(1u8) }
#[verifier::external] const SPC: &dyn Dy = mkc();
#[verifier::external_body] pub fn mk<U: 'static>(u: U) -> (r: &'static dyn Dy) opens_invariants none no_unwind { SPC }
pub fn go4<T: 'static>(h: &Holder, d: T) { proof { use_type_invariant(h); } let q = mkqd(); open_local_invariant!(h.inv.borrow() => g => {
 h.cell.write(Tracked(&mut g), 0u32);
 let r = mk(d); r.m(); q.m();
 h.cell.write(Tracked(&mut g), 1u32);
 }); }
} // verus!
fn main() {}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "which may drop a `PanickingDrop`, whose `Drop` impl is not verified")
}
test_verify_one_file! {
    // an inline constant makes the `dyn` value
    #[test] const_dyn_inline_in_unverified_callee r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
use std::marker::PhantomData;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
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
}
pub trait Dy { fn m(&self) opens_invariants none no_unwind; }
pub struct Sq;
impl Dy for Sq { #[verifier::external_body] fn m(&self) { } }
pub struct Sd<T>(pub T);
impl<T> Dy for Sd<T> { #[verifier::external_body] fn m(&self) { let _p = PanickingDrop(1); } }
#[verifier::external_body] pub fn mkqd() -> (r: &'static dyn Dy) opens_invariants none no_unwind { &Sq }
#[verifier::external_body] pub fn mk<U: 'static>(u: U) -> (r: &'static dyn Dy) opens_invariants none no_unwind { const { &Sd(1u8) as &dyn Dy } }
pub fn go4<T: 'static>(h: &Holder, d: T) { proof { use_type_invariant(h); } let q = mkqd(); open_local_invariant!(h.inv.borrow() => g => {
 h.cell.write(Tracked(&mut g), 0u32);
 let r = mk(d); r.m(); q.m();
 h.cell.write(Tracked(&mut g), 1u32);
 }); }
} // verus!
fn main() {}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "which may drop a `PanickingDrop`, whose `Drop` impl is not verified")
}
test_verify_one_file! {
    // an associated constant of a trait impl
    #[test] const_dyn_associated_in_unverified_callee r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
use std::marker::PhantomData;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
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
}
pub trait Dy { fn m(&self) opens_invariants none no_unwind; }
pub struct Sq;
impl Dy for Sq { #[verifier::external_body] fn m(&self) { } }
pub struct Sd<T>(pub T);
impl<T> Dy for Sd<T> { #[verifier::external_body] fn m(&self) { let _p = PanickingDrop(1); } }
#[verifier::external_body] pub fn mkqd() -> (r: &'static dyn Dy) opens_invariants none no_unwind { &Sq }
#[verifier::external] pub trait HasD { const D: &'static dyn Dy; }
#[verifier::external] pub struct Hd;
#[verifier::external] impl HasD for Hd { const D: &'static dyn Dy = &Sd(1u8); }
#[verifier::external_body] pub fn mk<U: 'static>(u: U) -> (r: &'static dyn Dy) opens_invariants none no_unwind { <Hd as HasD>::D }
pub fn go4<T: 'static>(h: &Holder, d: T) { proof { use_type_invariant(h); } let q = mkqd(); open_local_invariant!(h.inv.borrow() => g => {
 h.cell.write(Tracked(&mut g), 0u32);
 let r = mk(d); r.m(); q.m();
 h.cell.write(Tracked(&mut g), 1u32);
 }); }
} // verus!
fn main() {}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "which may drop a `PanickingDrop`, whose `Drop` impl is not verified")
}
test_verify_one_file! {
    // an associated constant of an impl with a parameter, used with the callee's parameter
    #[test] const_dyn_associated_of_generic_impl_in_unverified_callee r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
use std::marker::PhantomData;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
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
}
pub trait Dy { fn m(&self) opens_invariants none no_unwind; }
pub struct Sq;
impl Dy for Sq { #[verifier::external_body] fn m(&self) { } }
pub struct Sd<T>(pub T);
impl<T> Dy for Sd<T> { #[verifier::external_body] fn m(&self) { let _p = PanickingDrop(1); } }
#[verifier::external_body] pub fn mkqd() -> (r: &'static dyn Dy) opens_invariants none no_unwind { &Sq }
#[verifier::external] pub struct Gd<T>(pub PhantomData<T>);
#[verifier::external] impl<T> Gd<T> { const D: &'static dyn Dy = &Sd(1u8); }
#[verifier::external_body] pub fn mk<U: 'static>(u: U) -> (r: &'static dyn Dy) opens_invariants none no_unwind { Gd::<U>::D }
pub fn go4<T: 'static>(h: &Holder, d: T) { proof { use_type_invariant(h); } let q = mkqd(); open_local_invariant!(h.inv.borrow() => g => {
 h.cell.write(Tracked(&mut g), 0u32);
 let r = mk(d); r.m(); q.m();
 h.cell.write(Tracked(&mut g), 1u32);
 }); }
} // verus!
fn main() {}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "which may drop a `PanickingDrop`, whose `Drop` impl is not verified")
}
test_verify_one_file! {
    // the constant is two calls away
    #[test] const_dyn_in_callee_of_callee r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
use std::marker::PhantomData;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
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
}
pub trait Dy { fn m(&self) opens_invariants none no_unwind; }
pub struct Sq;
impl Dy for Sq { #[verifier::external_body] fn m(&self) { } }
pub struct Sd<T>(pub T);
impl<T> Dy for Sd<T> { #[verifier::external_body] fn m(&self) { let _p = PanickingDrop(1); } }
#[verifier::external_body] pub fn mkqd() -> (r: &'static dyn Dy) opens_invariants none no_unwind { &Sq }
#[verifier::external] const SPC: &dyn Dy = &Sd(1u8);
#[verifier::external] pub fn deep1<U: 'static>(u: U) -> &'static dyn Dy { SPC }
#[verifier::external_body] pub fn mk<U: 'static>(u: U) -> (r: &'static dyn Dy) opens_invariants none no_unwind { deep1(u) }
pub fn go4<T: 'static>(h: &Holder, d: T) { proof { use_type_invariant(h); } let q = mkqd(); open_local_invariant!(h.inv.borrow() => g => {
 h.cell.write(Tracked(&mut g), 0u32);
 let r = mk(d); r.m(); q.m();
 h.cell.write(Tracked(&mut g), 1u32);
 }); }
} // verus!
fn main() {}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "which may drop a `PanickingDrop`, whose `Drop` impl is not verified")
}
test_verify_one_file! {
    // the constant depends on the parameter (its size): it cannot be evaluated without the parameter, so the code that computes it is read, and the `dyn` value that it makes is found
    #[test] const_depending_on_parameter_that_may_hold_dyn_is_rejected r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
use std::marker::PhantomData;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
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
}
pub trait Dy { fn m(&self) opens_invariants none no_unwind; }
pub struct Sq;
impl Dy for Sq { #[verifier::external_body] fn m(&self) { } }
pub struct Sd<T>(pub T);
impl<T> Dy for Sd<T> { #[verifier::external_body] fn m(&self) { let _p = PanickingDrop(1); } }
#[verifier::external_body] pub fn mkqd() -> (r: &'static dyn Dy) opens_invariants none no_unwind { &Sq }
#[verifier::external] pub struct Gd<T>(pub PhantomData<T>);
#[verifier::external] impl<T> Gd<T> { const D: &'static dyn Dy = &Sd(std::mem::size_of::<T>()); }
#[verifier::external_body] pub fn mk<U: 'static>(u: U) -> (r: &'static dyn Dy) opens_invariants none no_unwind { Gd::<U>::D }
pub fn go4<T: 'static>(h: &Holder, d: T) { proof { use_type_invariant(h); } let q = mkqd(); open_local_invariant!(h.inv.borrow() => g => {
 h.cell.write(Tracked(&mut g), 0u32);
 let r = mk(d); r.m(); q.m();
 h.cell.write(Tracked(&mut g), 1u32);
 }); }
} // verus!
fn main() {}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "which may drop a `PanickingDrop`, whose `Drop` impl is not verified")
}
test_verify_one_file! {
    // a constant that depends on the parameter and has an integer type cannot hold a `dyn` value: it is skipped
    #[test] const_depending_on_parameter_of_integer_type_is_accepted r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
use std::marker::PhantomData;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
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
}
pub trait Dy { fn m(&self) opens_invariants none no_unwind; }
pub struct Sq;
impl Dy for Sq { #[verifier::external_body] fn m(&self) { } }
pub struct Sd<T>(pub T);
impl<T> Dy for Sd<T> { #[verifier::external_body] fn m(&self) { let _p = PanickingDrop(1); } }
#[verifier::external_body] pub fn mkqd() -> (r: &'static dyn Dy) opens_invariants none no_unwind { &Sq }
#[verifier::external] pub struct Gd<T>(pub PhantomData<T>);
#[verifier::external] impl<T> Gd<T> { const N: usize = std::mem::size_of::<T>(); }
#[verifier::external_body] pub fn mk<U: 'static>(u: U) -> (r: &'static dyn Dy) opens_invariants none no_unwind { if Gd::<U>::N > 0 { &Sq } else { &Sq } }
pub fn go4<T: 'static>(h: &Holder, d: T) { proof { use_type_invariant(h); } let q = mkqd(); open_local_invariant!(h.inv.borrow() => g => {
 h.cell.write(Tracked(&mut g), 0u32);
 let r = mk(d); r.m(); q.m();
 h.cell.write(Tracked(&mut g), 1u32);
 }); }
} // verus!
fn main() {}
"#.to_string() => Ok(())
}
test_verify_one_file! {
    // a tree of 31 generic functions: the `dyn` value that the last one makes is found
    #[test] walk_limit_small_tree_makes_the_finding r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
use std::marker::PhantomData;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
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
}
pub trait Dy { fn m(&self) opens_invariants none no_unwind; }
pub struct Sd<T>(pub T);
impl<T> Dy for Sd<T> { #[verifier::external_body] fn m(&self) { let _p = PanickingDrop(1); } }
#[verifier::external] pub static mut LK: Option<&'static dyn Dy> = None;
#[verifier::external_body] pub fn grab() -> (r: &'static dyn Dy) opens_invariants none no_unwind { unsafe { LK.unwrap() } }
#[verifier::external_body] pub fn ext<T: 'static>() { l1::<T>(); }
pub fn go4<T: 'static>(h: &Holder, d: T) { proof { use_type_invariant(h); } ext::<T>(); open_local_invariant!(h.inv.borrow() => g => {
 h.cell.write(Tracked(&mut g), 0u32);
 let r = grab(); r.m();
 h.cell.write(Tracked(&mut g), 1u32);
 }); }
} // verus!
fn main() {}
pub struct A0;
pub struct A1;
fn l1<T: 'static>() { l2::<T, A0>(); l2::<T, A1>(); }
fn l2<T: 'static, X1: 'static>() { l3::<T, X1, A0>(); l3::<T, X1, A1>(); }
fn l3<T: 'static, X1: 'static, X2: 'static>() { l4::<T, X1, X2, A0>(); l4::<T, X1, X2, A1>(); }
fn l4<T: 'static, X1: 'static, X2: 'static, X3: 'static>() { l5::<T, X1, X2, X3, A0>(); l5::<T, X1, X2, X3, A1>(); }
fn l5<T: 'static, X1: 'static, X2: 'static, X3: 'static, X4: 'static>() { unsafe { LK = Some(Box::leak(Box::new(Sd(PhantomData::<T>)))); } }
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "which may drop a `PanickingDrop`, whose `Drop` impl is not verified")
}
test_verify_one_file! {
    // a tree of 4681 instances of generic functions, which the walk reads to its end: the `dyn` value that the last layer makes is found
    #[test] walk_limit_large_tree_fails_closed r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
use std::marker::PhantomData;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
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
}
pub trait Dy { fn m(&self) opens_invariants none no_unwind; }
pub struct Sd<T>(pub T);
impl<T> Dy for Sd<T> { #[verifier::external_body] fn m(&self) { let _p = PanickingDrop(1); } }
#[verifier::external] pub static mut LK: Option<&'static dyn Dy> = None;
#[verifier::external_body] pub fn grab() -> (r: &'static dyn Dy) opens_invariants none no_unwind { unsafe { LK.unwrap() } }
#[verifier::external_body] pub fn ext<T: 'static>() { l1::<T>(); }
pub fn go4<T: 'static>(h: &Holder, d: T) { proof { use_type_invariant(h); } ext::<T>(); open_local_invariant!(h.inv.borrow() => g => {
 h.cell.write(Tracked(&mut g), 0u32);
 let r = grab(); r.m();
 h.cell.write(Tracked(&mut g), 1u32);
 }); }
} // verus!
fn main() {}
pub struct A0;
pub struct A1;
pub struct A2;
pub struct A3;
pub struct A4;
pub struct A5;
pub struct A6;
pub struct A7;
fn l1<T: 'static>() { l2::<T, A0>(); l2::<T, A1>(); l2::<T, A2>(); l2::<T, A3>(); l2::<T, A4>(); l2::<T, A5>(); l2::<T, A6>(); l2::<T, A7>(); }
fn l2<T: 'static, X1: 'static>() { l3::<T, X1, A0>(); l3::<T, X1, A1>(); l3::<T, X1, A2>(); l3::<T, X1, A3>(); l3::<T, X1, A4>(); l3::<T, X1, A5>(); l3::<T, X1, A6>(); l3::<T, X1, A7>(); }
fn l3<T: 'static, X1: 'static, X2: 'static>() { l4::<T, X1, X2, A0>(); l4::<T, X1, X2, A1>(); l4::<T, X1, X2, A2>(); l4::<T, X1, X2, A3>(); l4::<T, X1, X2, A4>(); l4::<T, X1, X2, A5>(); l4::<T, X1, X2, A6>(); l4::<T, X1, X2, A7>(); }
fn l4<T: 'static, X1: 'static, X2: 'static, X3: 'static>() { l5::<T, X1, X2, X3, A0>(); l5::<T, X1, X2, X3, A1>(); l5::<T, X1, X2, X3, A2>(); l5::<T, X1, X2, X3, A3>(); l5::<T, X1, X2, X3, A4>(); l5::<T, X1, X2, X3, A5>(); l5::<T, X1, X2, X3, A6>(); l5::<T, X1, X2, X3, A7>(); }
fn l5<T: 'static, X1: 'static, X2: 'static, X3: 'static, X4: 'static>() { unsafe { LK = Some(Box::leak(Box::new(Sd(PhantomData::<T>)))); } }
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "which may drop a `PanickingDrop`, whose `Drop` impl is not verified")
}
test_verify_one_file! {
    // a finite chain of 130 different generic functions is not an endless recursion: rustc's limit counts how often one function is on the chain
    #[test] finite_chain_of_130_generic_functions_is_accepted r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
use std::marker::PhantomData;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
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
}
#[verifier::external_body] pub fn inert<T>(t: T) opens_invariants none no_unwind { std::mem::forget(t); }
#[verifier::external_body] pub fn f0<T>(t: T) opens_invariants none no_unwind { f1(t); }
#[verifier::external_body] pub fn f1<T>(t: T) opens_invariants none no_unwind { f2(t); }
#[verifier::external_body] pub fn f2<T>(t: T) opens_invariants none no_unwind { f3(t); }
#[verifier::external_body] pub fn f3<T>(t: T) opens_invariants none no_unwind { f4(t); }
#[verifier::external_body] pub fn f4<T>(t: T) opens_invariants none no_unwind { f5(t); }
#[verifier::external_body] pub fn f5<T>(t: T) opens_invariants none no_unwind { f6(t); }
#[verifier::external_body] pub fn f6<T>(t: T) opens_invariants none no_unwind { f7(t); }
#[verifier::external_body] pub fn f7<T>(t: T) opens_invariants none no_unwind { f8(t); }
#[verifier::external_body] pub fn f8<T>(t: T) opens_invariants none no_unwind { f9(t); }
#[verifier::external_body] pub fn f9<T>(t: T) opens_invariants none no_unwind { f10(t); }
#[verifier::external_body] pub fn f10<T>(t: T) opens_invariants none no_unwind { f11(t); }
#[verifier::external_body] pub fn f11<T>(t: T) opens_invariants none no_unwind { f12(t); }
#[verifier::external_body] pub fn f12<T>(t: T) opens_invariants none no_unwind { f13(t); }
#[verifier::external_body] pub fn f13<T>(t: T) opens_invariants none no_unwind { f14(t); }
#[verifier::external_body] pub fn f14<T>(t: T) opens_invariants none no_unwind { f15(t); }
#[verifier::external_body] pub fn f15<T>(t: T) opens_invariants none no_unwind { f16(t); }
#[verifier::external_body] pub fn f16<T>(t: T) opens_invariants none no_unwind { f17(t); }
#[verifier::external_body] pub fn f17<T>(t: T) opens_invariants none no_unwind { f18(t); }
#[verifier::external_body] pub fn f18<T>(t: T) opens_invariants none no_unwind { f19(t); }
#[verifier::external_body] pub fn f19<T>(t: T) opens_invariants none no_unwind { f20(t); }
#[verifier::external_body] pub fn f20<T>(t: T) opens_invariants none no_unwind { f21(t); }
#[verifier::external_body] pub fn f21<T>(t: T) opens_invariants none no_unwind { f22(t); }
#[verifier::external_body] pub fn f22<T>(t: T) opens_invariants none no_unwind { f23(t); }
#[verifier::external_body] pub fn f23<T>(t: T) opens_invariants none no_unwind { f24(t); }
#[verifier::external_body] pub fn f24<T>(t: T) opens_invariants none no_unwind { f25(t); }
#[verifier::external_body] pub fn f25<T>(t: T) opens_invariants none no_unwind { f26(t); }
#[verifier::external_body] pub fn f26<T>(t: T) opens_invariants none no_unwind { f27(t); }
#[verifier::external_body] pub fn f27<T>(t: T) opens_invariants none no_unwind { f28(t); }
#[verifier::external_body] pub fn f28<T>(t: T) opens_invariants none no_unwind { f29(t); }
#[verifier::external_body] pub fn f29<T>(t: T) opens_invariants none no_unwind { f30(t); }
#[verifier::external_body] pub fn f30<T>(t: T) opens_invariants none no_unwind { f31(t); }
#[verifier::external_body] pub fn f31<T>(t: T) opens_invariants none no_unwind { f32(t); }
#[verifier::external_body] pub fn f32<T>(t: T) opens_invariants none no_unwind { f33(t); }
#[verifier::external_body] pub fn f33<T>(t: T) opens_invariants none no_unwind { f34(t); }
#[verifier::external_body] pub fn f34<T>(t: T) opens_invariants none no_unwind { f35(t); }
#[verifier::external_body] pub fn f35<T>(t: T) opens_invariants none no_unwind { f36(t); }
#[verifier::external_body] pub fn f36<T>(t: T) opens_invariants none no_unwind { f37(t); }
#[verifier::external_body] pub fn f37<T>(t: T) opens_invariants none no_unwind { f38(t); }
#[verifier::external_body] pub fn f38<T>(t: T) opens_invariants none no_unwind { f39(t); }
#[verifier::external_body] pub fn f39<T>(t: T) opens_invariants none no_unwind { f40(t); }
#[verifier::external_body] pub fn f40<T>(t: T) opens_invariants none no_unwind { f41(t); }
#[verifier::external_body] pub fn f41<T>(t: T) opens_invariants none no_unwind { f42(t); }
#[verifier::external_body] pub fn f42<T>(t: T) opens_invariants none no_unwind { f43(t); }
#[verifier::external_body] pub fn f43<T>(t: T) opens_invariants none no_unwind { f44(t); }
#[verifier::external_body] pub fn f44<T>(t: T) opens_invariants none no_unwind { f45(t); }
#[verifier::external_body] pub fn f45<T>(t: T) opens_invariants none no_unwind { f46(t); }
#[verifier::external_body] pub fn f46<T>(t: T) opens_invariants none no_unwind { f47(t); }
#[verifier::external_body] pub fn f47<T>(t: T) opens_invariants none no_unwind { f48(t); }
#[verifier::external_body] pub fn f48<T>(t: T) opens_invariants none no_unwind { f49(t); }
#[verifier::external_body] pub fn f49<T>(t: T) opens_invariants none no_unwind { f50(t); }
#[verifier::external_body] pub fn f50<T>(t: T) opens_invariants none no_unwind { f51(t); }
#[verifier::external_body] pub fn f51<T>(t: T) opens_invariants none no_unwind { f52(t); }
#[verifier::external_body] pub fn f52<T>(t: T) opens_invariants none no_unwind { f53(t); }
#[verifier::external_body] pub fn f53<T>(t: T) opens_invariants none no_unwind { f54(t); }
#[verifier::external_body] pub fn f54<T>(t: T) opens_invariants none no_unwind { f55(t); }
#[verifier::external_body] pub fn f55<T>(t: T) opens_invariants none no_unwind { f56(t); }
#[verifier::external_body] pub fn f56<T>(t: T) opens_invariants none no_unwind { f57(t); }
#[verifier::external_body] pub fn f57<T>(t: T) opens_invariants none no_unwind { f58(t); }
#[verifier::external_body] pub fn f58<T>(t: T) opens_invariants none no_unwind { f59(t); }
#[verifier::external_body] pub fn f59<T>(t: T) opens_invariants none no_unwind { f60(t); }
#[verifier::external_body] pub fn f60<T>(t: T) opens_invariants none no_unwind { f61(t); }
#[verifier::external_body] pub fn f61<T>(t: T) opens_invariants none no_unwind { f62(t); }
#[verifier::external_body] pub fn f62<T>(t: T) opens_invariants none no_unwind { f63(t); }
#[verifier::external_body] pub fn f63<T>(t: T) opens_invariants none no_unwind { f64(t); }
#[verifier::external_body] pub fn f64<T>(t: T) opens_invariants none no_unwind { f65(t); }
#[verifier::external_body] pub fn f65<T>(t: T) opens_invariants none no_unwind { f66(t); }
#[verifier::external_body] pub fn f66<T>(t: T) opens_invariants none no_unwind { f67(t); }
#[verifier::external_body] pub fn f67<T>(t: T) opens_invariants none no_unwind { f68(t); }
#[verifier::external_body] pub fn f68<T>(t: T) opens_invariants none no_unwind { f69(t); }
#[verifier::external_body] pub fn f69<T>(t: T) opens_invariants none no_unwind { f70(t); }
#[verifier::external_body] pub fn f70<T>(t: T) opens_invariants none no_unwind { f71(t); }
#[verifier::external_body] pub fn f71<T>(t: T) opens_invariants none no_unwind { f72(t); }
#[verifier::external_body] pub fn f72<T>(t: T) opens_invariants none no_unwind { f73(t); }
#[verifier::external_body] pub fn f73<T>(t: T) opens_invariants none no_unwind { f74(t); }
#[verifier::external_body] pub fn f74<T>(t: T) opens_invariants none no_unwind { f75(t); }
#[verifier::external_body] pub fn f75<T>(t: T) opens_invariants none no_unwind { f76(t); }
#[verifier::external_body] pub fn f76<T>(t: T) opens_invariants none no_unwind { f77(t); }
#[verifier::external_body] pub fn f77<T>(t: T) opens_invariants none no_unwind { f78(t); }
#[verifier::external_body] pub fn f78<T>(t: T) opens_invariants none no_unwind { f79(t); }
#[verifier::external_body] pub fn f79<T>(t: T) opens_invariants none no_unwind { f80(t); }
#[verifier::external_body] pub fn f80<T>(t: T) opens_invariants none no_unwind { f81(t); }
#[verifier::external_body] pub fn f81<T>(t: T) opens_invariants none no_unwind { f82(t); }
#[verifier::external_body] pub fn f82<T>(t: T) opens_invariants none no_unwind { f83(t); }
#[verifier::external_body] pub fn f83<T>(t: T) opens_invariants none no_unwind { f84(t); }
#[verifier::external_body] pub fn f84<T>(t: T) opens_invariants none no_unwind { f85(t); }
#[verifier::external_body] pub fn f85<T>(t: T) opens_invariants none no_unwind { f86(t); }
#[verifier::external_body] pub fn f86<T>(t: T) opens_invariants none no_unwind { f87(t); }
#[verifier::external_body] pub fn f87<T>(t: T) opens_invariants none no_unwind { f88(t); }
#[verifier::external_body] pub fn f88<T>(t: T) opens_invariants none no_unwind { f89(t); }
#[verifier::external_body] pub fn f89<T>(t: T) opens_invariants none no_unwind { f90(t); }
#[verifier::external_body] pub fn f90<T>(t: T) opens_invariants none no_unwind { f91(t); }
#[verifier::external_body] pub fn f91<T>(t: T) opens_invariants none no_unwind { f92(t); }
#[verifier::external_body] pub fn f92<T>(t: T) opens_invariants none no_unwind { f93(t); }
#[verifier::external_body] pub fn f93<T>(t: T) opens_invariants none no_unwind { f94(t); }
#[verifier::external_body] pub fn f94<T>(t: T) opens_invariants none no_unwind { f95(t); }
#[verifier::external_body] pub fn f95<T>(t: T) opens_invariants none no_unwind { f96(t); }
#[verifier::external_body] pub fn f96<T>(t: T) opens_invariants none no_unwind { f97(t); }
#[verifier::external_body] pub fn f97<T>(t: T) opens_invariants none no_unwind { f98(t); }
#[verifier::external_body] pub fn f98<T>(t: T) opens_invariants none no_unwind { f99(t); }
#[verifier::external_body] pub fn f99<T>(t: T) opens_invariants none no_unwind { f100(t); }
#[verifier::external_body] pub fn f100<T>(t: T) opens_invariants none no_unwind { f101(t); }
#[verifier::external_body] pub fn f101<T>(t: T) opens_invariants none no_unwind { f102(t); }
#[verifier::external_body] pub fn f102<T>(t: T) opens_invariants none no_unwind { f103(t); }
#[verifier::external_body] pub fn f103<T>(t: T) opens_invariants none no_unwind { f104(t); }
#[verifier::external_body] pub fn f104<T>(t: T) opens_invariants none no_unwind { f105(t); }
#[verifier::external_body] pub fn f105<T>(t: T) opens_invariants none no_unwind { f106(t); }
#[verifier::external_body] pub fn f106<T>(t: T) opens_invariants none no_unwind { f107(t); }
#[verifier::external_body] pub fn f107<T>(t: T) opens_invariants none no_unwind { f108(t); }
#[verifier::external_body] pub fn f108<T>(t: T) opens_invariants none no_unwind { f109(t); }
#[verifier::external_body] pub fn f109<T>(t: T) opens_invariants none no_unwind { f110(t); }
#[verifier::external_body] pub fn f110<T>(t: T) opens_invariants none no_unwind { f111(t); }
#[verifier::external_body] pub fn f111<T>(t: T) opens_invariants none no_unwind { f112(t); }
#[verifier::external_body] pub fn f112<T>(t: T) opens_invariants none no_unwind { f113(t); }
#[verifier::external_body] pub fn f113<T>(t: T) opens_invariants none no_unwind { f114(t); }
#[verifier::external_body] pub fn f114<T>(t: T) opens_invariants none no_unwind { f115(t); }
#[verifier::external_body] pub fn f115<T>(t: T) opens_invariants none no_unwind { f116(t); }
#[verifier::external_body] pub fn f116<T>(t: T) opens_invariants none no_unwind { f117(t); }
#[verifier::external_body] pub fn f117<T>(t: T) opens_invariants none no_unwind { f118(t); }
#[verifier::external_body] pub fn f118<T>(t: T) opens_invariants none no_unwind { f119(t); }
#[verifier::external_body] pub fn f119<T>(t: T) opens_invariants none no_unwind { f120(t); }
#[verifier::external_body] pub fn f120<T>(t: T) opens_invariants none no_unwind { f121(t); }
#[verifier::external_body] pub fn f121<T>(t: T) opens_invariants none no_unwind { f122(t); }
#[verifier::external_body] pub fn f122<T>(t: T) opens_invariants none no_unwind { f123(t); }
#[verifier::external_body] pub fn f123<T>(t: T) opens_invariants none no_unwind { f124(t); }
#[verifier::external_body] pub fn f124<T>(t: T) opens_invariants none no_unwind { f125(t); }
#[verifier::external_body] pub fn f125<T>(t: T) opens_invariants none no_unwind { f126(t); }
#[verifier::external_body] pub fn f126<T>(t: T) opens_invariants none no_unwind { f127(t); }
#[verifier::external_body] pub fn f127<T>(t: T) opens_invariants none no_unwind { f128(t); }
#[verifier::external_body] pub fn f128<T>(t: T) opens_invariants none no_unwind { f129(t); }
#[verifier::external_body] pub fn f129<T>(t: T) opens_invariants none no_unwind { inert(t); }
pub fn go4<T>(h: &Holder, d: T) { proof { use_type_invariant(h); } open_local_invariant!(h.inv.borrow() => g => {
 h.cell.write(Tracked(&mut g), 0u32);
 f0(d);
 h.cell.write(Tracked(&mut g), 1u32);
 }); }
} // verus!
fn main() {}
"#.to_string() => Ok(())
}
test_verify_one_file! {
    // the same chain, with a drop that may unwind at its end: the finding is the drop, not a recursion
    #[test] finite_chain_of_130_generic_functions_reports_its_drop r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
use std::marker::PhantomData;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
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
}
#[verifier::external_body] pub fn inert<T>(t: T) opens_invariants none no_unwind { std::mem::forget(t); }
#[verifier::external_body] pub fn f0<T>(t: T) opens_invariants none no_unwind { f1(t); }
#[verifier::external_body] pub fn f1<T>(t: T) opens_invariants none no_unwind { f2(t); }
#[verifier::external_body] pub fn f2<T>(t: T) opens_invariants none no_unwind { f3(t); }
#[verifier::external_body] pub fn f3<T>(t: T) opens_invariants none no_unwind { f4(t); }
#[verifier::external_body] pub fn f4<T>(t: T) opens_invariants none no_unwind { f5(t); }
#[verifier::external_body] pub fn f5<T>(t: T) opens_invariants none no_unwind { f6(t); }
#[verifier::external_body] pub fn f6<T>(t: T) opens_invariants none no_unwind { f7(t); }
#[verifier::external_body] pub fn f7<T>(t: T) opens_invariants none no_unwind { f8(t); }
#[verifier::external_body] pub fn f8<T>(t: T) opens_invariants none no_unwind { f9(t); }
#[verifier::external_body] pub fn f9<T>(t: T) opens_invariants none no_unwind { f10(t); }
#[verifier::external_body] pub fn f10<T>(t: T) opens_invariants none no_unwind { f11(t); }
#[verifier::external_body] pub fn f11<T>(t: T) opens_invariants none no_unwind { f12(t); }
#[verifier::external_body] pub fn f12<T>(t: T) opens_invariants none no_unwind { f13(t); }
#[verifier::external_body] pub fn f13<T>(t: T) opens_invariants none no_unwind { f14(t); }
#[verifier::external_body] pub fn f14<T>(t: T) opens_invariants none no_unwind { f15(t); }
#[verifier::external_body] pub fn f15<T>(t: T) opens_invariants none no_unwind { f16(t); }
#[verifier::external_body] pub fn f16<T>(t: T) opens_invariants none no_unwind { f17(t); }
#[verifier::external_body] pub fn f17<T>(t: T) opens_invariants none no_unwind { f18(t); }
#[verifier::external_body] pub fn f18<T>(t: T) opens_invariants none no_unwind { f19(t); }
#[verifier::external_body] pub fn f19<T>(t: T) opens_invariants none no_unwind { f20(t); }
#[verifier::external_body] pub fn f20<T>(t: T) opens_invariants none no_unwind { f21(t); }
#[verifier::external_body] pub fn f21<T>(t: T) opens_invariants none no_unwind { f22(t); }
#[verifier::external_body] pub fn f22<T>(t: T) opens_invariants none no_unwind { f23(t); }
#[verifier::external_body] pub fn f23<T>(t: T) opens_invariants none no_unwind { f24(t); }
#[verifier::external_body] pub fn f24<T>(t: T) opens_invariants none no_unwind { f25(t); }
#[verifier::external_body] pub fn f25<T>(t: T) opens_invariants none no_unwind { f26(t); }
#[verifier::external_body] pub fn f26<T>(t: T) opens_invariants none no_unwind { f27(t); }
#[verifier::external_body] pub fn f27<T>(t: T) opens_invariants none no_unwind { f28(t); }
#[verifier::external_body] pub fn f28<T>(t: T) opens_invariants none no_unwind { f29(t); }
#[verifier::external_body] pub fn f29<T>(t: T) opens_invariants none no_unwind { f30(t); }
#[verifier::external_body] pub fn f30<T>(t: T) opens_invariants none no_unwind { f31(t); }
#[verifier::external_body] pub fn f31<T>(t: T) opens_invariants none no_unwind { f32(t); }
#[verifier::external_body] pub fn f32<T>(t: T) opens_invariants none no_unwind { f33(t); }
#[verifier::external_body] pub fn f33<T>(t: T) opens_invariants none no_unwind { f34(t); }
#[verifier::external_body] pub fn f34<T>(t: T) opens_invariants none no_unwind { f35(t); }
#[verifier::external_body] pub fn f35<T>(t: T) opens_invariants none no_unwind { f36(t); }
#[verifier::external_body] pub fn f36<T>(t: T) opens_invariants none no_unwind { f37(t); }
#[verifier::external_body] pub fn f37<T>(t: T) opens_invariants none no_unwind { f38(t); }
#[verifier::external_body] pub fn f38<T>(t: T) opens_invariants none no_unwind { f39(t); }
#[verifier::external_body] pub fn f39<T>(t: T) opens_invariants none no_unwind { f40(t); }
#[verifier::external_body] pub fn f40<T>(t: T) opens_invariants none no_unwind { f41(t); }
#[verifier::external_body] pub fn f41<T>(t: T) opens_invariants none no_unwind { f42(t); }
#[verifier::external_body] pub fn f42<T>(t: T) opens_invariants none no_unwind { f43(t); }
#[verifier::external_body] pub fn f43<T>(t: T) opens_invariants none no_unwind { f44(t); }
#[verifier::external_body] pub fn f44<T>(t: T) opens_invariants none no_unwind { f45(t); }
#[verifier::external_body] pub fn f45<T>(t: T) opens_invariants none no_unwind { f46(t); }
#[verifier::external_body] pub fn f46<T>(t: T) opens_invariants none no_unwind { f47(t); }
#[verifier::external_body] pub fn f47<T>(t: T) opens_invariants none no_unwind { f48(t); }
#[verifier::external_body] pub fn f48<T>(t: T) opens_invariants none no_unwind { f49(t); }
#[verifier::external_body] pub fn f49<T>(t: T) opens_invariants none no_unwind { f50(t); }
#[verifier::external_body] pub fn f50<T>(t: T) opens_invariants none no_unwind { f51(t); }
#[verifier::external_body] pub fn f51<T>(t: T) opens_invariants none no_unwind { f52(t); }
#[verifier::external_body] pub fn f52<T>(t: T) opens_invariants none no_unwind { f53(t); }
#[verifier::external_body] pub fn f53<T>(t: T) opens_invariants none no_unwind { f54(t); }
#[verifier::external_body] pub fn f54<T>(t: T) opens_invariants none no_unwind { f55(t); }
#[verifier::external_body] pub fn f55<T>(t: T) opens_invariants none no_unwind { f56(t); }
#[verifier::external_body] pub fn f56<T>(t: T) opens_invariants none no_unwind { f57(t); }
#[verifier::external_body] pub fn f57<T>(t: T) opens_invariants none no_unwind { f58(t); }
#[verifier::external_body] pub fn f58<T>(t: T) opens_invariants none no_unwind { f59(t); }
#[verifier::external_body] pub fn f59<T>(t: T) opens_invariants none no_unwind { f60(t); }
#[verifier::external_body] pub fn f60<T>(t: T) opens_invariants none no_unwind { f61(t); }
#[verifier::external_body] pub fn f61<T>(t: T) opens_invariants none no_unwind { f62(t); }
#[verifier::external_body] pub fn f62<T>(t: T) opens_invariants none no_unwind { f63(t); }
#[verifier::external_body] pub fn f63<T>(t: T) opens_invariants none no_unwind { f64(t); }
#[verifier::external_body] pub fn f64<T>(t: T) opens_invariants none no_unwind { f65(t); }
#[verifier::external_body] pub fn f65<T>(t: T) opens_invariants none no_unwind { f66(t); }
#[verifier::external_body] pub fn f66<T>(t: T) opens_invariants none no_unwind { f67(t); }
#[verifier::external_body] pub fn f67<T>(t: T) opens_invariants none no_unwind { f68(t); }
#[verifier::external_body] pub fn f68<T>(t: T) opens_invariants none no_unwind { f69(t); }
#[verifier::external_body] pub fn f69<T>(t: T) opens_invariants none no_unwind { f70(t); }
#[verifier::external_body] pub fn f70<T>(t: T) opens_invariants none no_unwind { f71(t); }
#[verifier::external_body] pub fn f71<T>(t: T) opens_invariants none no_unwind { f72(t); }
#[verifier::external_body] pub fn f72<T>(t: T) opens_invariants none no_unwind { f73(t); }
#[verifier::external_body] pub fn f73<T>(t: T) opens_invariants none no_unwind { f74(t); }
#[verifier::external_body] pub fn f74<T>(t: T) opens_invariants none no_unwind { f75(t); }
#[verifier::external_body] pub fn f75<T>(t: T) opens_invariants none no_unwind { f76(t); }
#[verifier::external_body] pub fn f76<T>(t: T) opens_invariants none no_unwind { f77(t); }
#[verifier::external_body] pub fn f77<T>(t: T) opens_invariants none no_unwind { f78(t); }
#[verifier::external_body] pub fn f78<T>(t: T) opens_invariants none no_unwind { f79(t); }
#[verifier::external_body] pub fn f79<T>(t: T) opens_invariants none no_unwind { f80(t); }
#[verifier::external_body] pub fn f80<T>(t: T) opens_invariants none no_unwind { f81(t); }
#[verifier::external_body] pub fn f81<T>(t: T) opens_invariants none no_unwind { f82(t); }
#[verifier::external_body] pub fn f82<T>(t: T) opens_invariants none no_unwind { f83(t); }
#[verifier::external_body] pub fn f83<T>(t: T) opens_invariants none no_unwind { f84(t); }
#[verifier::external_body] pub fn f84<T>(t: T) opens_invariants none no_unwind { f85(t); }
#[verifier::external_body] pub fn f85<T>(t: T) opens_invariants none no_unwind { f86(t); }
#[verifier::external_body] pub fn f86<T>(t: T) opens_invariants none no_unwind { f87(t); }
#[verifier::external_body] pub fn f87<T>(t: T) opens_invariants none no_unwind { f88(t); }
#[verifier::external_body] pub fn f88<T>(t: T) opens_invariants none no_unwind { f89(t); }
#[verifier::external_body] pub fn f89<T>(t: T) opens_invariants none no_unwind { f90(t); }
#[verifier::external_body] pub fn f90<T>(t: T) opens_invariants none no_unwind { f91(t); }
#[verifier::external_body] pub fn f91<T>(t: T) opens_invariants none no_unwind { f92(t); }
#[verifier::external_body] pub fn f92<T>(t: T) opens_invariants none no_unwind { f93(t); }
#[verifier::external_body] pub fn f93<T>(t: T) opens_invariants none no_unwind { f94(t); }
#[verifier::external_body] pub fn f94<T>(t: T) opens_invariants none no_unwind { f95(t); }
#[verifier::external_body] pub fn f95<T>(t: T) opens_invariants none no_unwind { f96(t); }
#[verifier::external_body] pub fn f96<T>(t: T) opens_invariants none no_unwind { f97(t); }
#[verifier::external_body] pub fn f97<T>(t: T) opens_invariants none no_unwind { f98(t); }
#[verifier::external_body] pub fn f98<T>(t: T) opens_invariants none no_unwind { f99(t); }
#[verifier::external_body] pub fn f99<T>(t: T) opens_invariants none no_unwind { f100(t); }
#[verifier::external_body] pub fn f100<T>(t: T) opens_invariants none no_unwind { f101(t); }
#[verifier::external_body] pub fn f101<T>(t: T) opens_invariants none no_unwind { f102(t); }
#[verifier::external_body] pub fn f102<T>(t: T) opens_invariants none no_unwind { f103(t); }
#[verifier::external_body] pub fn f103<T>(t: T) opens_invariants none no_unwind { f104(t); }
#[verifier::external_body] pub fn f104<T>(t: T) opens_invariants none no_unwind { f105(t); }
#[verifier::external_body] pub fn f105<T>(t: T) opens_invariants none no_unwind { f106(t); }
#[verifier::external_body] pub fn f106<T>(t: T) opens_invariants none no_unwind { f107(t); }
#[verifier::external_body] pub fn f107<T>(t: T) opens_invariants none no_unwind { f108(t); }
#[verifier::external_body] pub fn f108<T>(t: T) opens_invariants none no_unwind { f109(t); }
#[verifier::external_body] pub fn f109<T>(t: T) opens_invariants none no_unwind { f110(t); }
#[verifier::external_body] pub fn f110<T>(t: T) opens_invariants none no_unwind { f111(t); }
#[verifier::external_body] pub fn f111<T>(t: T) opens_invariants none no_unwind { f112(t); }
#[verifier::external_body] pub fn f112<T>(t: T) opens_invariants none no_unwind { f113(t); }
#[verifier::external_body] pub fn f113<T>(t: T) opens_invariants none no_unwind { f114(t); }
#[verifier::external_body] pub fn f114<T>(t: T) opens_invariants none no_unwind { f115(t); }
#[verifier::external_body] pub fn f115<T>(t: T) opens_invariants none no_unwind { f116(t); }
#[verifier::external_body] pub fn f116<T>(t: T) opens_invariants none no_unwind { f117(t); }
#[verifier::external_body] pub fn f117<T>(t: T) opens_invariants none no_unwind { f118(t); }
#[verifier::external_body] pub fn f118<T>(t: T) opens_invariants none no_unwind { f119(t); }
#[verifier::external_body] pub fn f119<T>(t: T) opens_invariants none no_unwind { f120(t); }
#[verifier::external_body] pub fn f120<T>(t: T) opens_invariants none no_unwind { f121(t); }
#[verifier::external_body] pub fn f121<T>(t: T) opens_invariants none no_unwind { f122(t); }
#[verifier::external_body] pub fn f122<T>(t: T) opens_invariants none no_unwind { f123(t); }
#[verifier::external_body] pub fn f123<T>(t: T) opens_invariants none no_unwind { f124(t); }
#[verifier::external_body] pub fn f124<T>(t: T) opens_invariants none no_unwind { f125(t); }
#[verifier::external_body] pub fn f125<T>(t: T) opens_invariants none no_unwind { f126(t); }
#[verifier::external_body] pub fn f126<T>(t: T) opens_invariants none no_unwind { f127(t); }
#[verifier::external_body] pub fn f127<T>(t: T) opens_invariants none no_unwind { f128(t); }
#[verifier::external_body] pub fn f128<T>(t: T) opens_invariants none no_unwind { f129(t); }
#[verifier::external_body] pub fn f129<T>(t: T) opens_invariants none no_unwind { let _p = PanickingDrop(1); inert(t); }
pub fn go4<T>(h: &Holder, d: T) { proof { use_type_invariant(h); } open_local_invariant!(h.inv.borrow() => g => {
 h.cell.write(Tracked(&mut g), 0u32);
 f0(d);
 h.cell.write(Tracked(&mut g), 1u32);
 }); }
} // verus!
fn main() {}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "which may drop a `PanickingDrop`, whose `Drop` impl is not verified")
}
test_verify_one_file! {
    // a constant that depends on a parameter and has no `dyn` or function pointer type (an
    // empty array of the parameter's type, a datatype of its associated type) is skipped
    #[test] const_depending_on_parameter_without_dyn_type_is_accepted r#"use vstd::prelude::*;
verus! {
trait Tr { type Assoc; }
enum Wrapper<A> { Empty, Full(A) }
struct MyStruct<T> { t: T }
impl<T: Tr> MyStruct<T> {
    const X: Wrapper<T::Assoc> = Wrapper::Empty;
}
fn test<T: Tr>() {
    let w = MyStruct::<T>::X;
    assert(w is Empty);
}
fn empty<T>() { let s: &mut [T] = &mut []; }
} // verus!
fn main() {}
"#.to_string() => Ok(())
}
test_verify_one_file! {
    // a `const fn` with a promoted constant (`&[]`, `&5`, `&[1, 2, 3]`), generic or not, plain or verified, called from
    // executable code, from a `const` item and from a `no_unwind` function
    #[test] const_fn_with_promoted_constant_is_accepted r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
use std::marker::PhantomData;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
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
}
} // verus!
pub struct S { pub v: &'static [u8] }
impl S { pub const fn new() -> S { S { v: &[] } } }
pub const fn five() -> &'static u32 { &5 }
pub const fn pick3(_i: usize) -> &'static [u8] { &[1, 2, 3] }
pub const fn empty<T: 'static>() -> &'static [T] { &[] }
pub const K: &[u8] = pick3(0);
pub const N: &u32 = five();
pub const E: S = S::new();
verus! {
pub const fn vfive() -> (r: &'static u32) opens_invariants none no_unwind { &5 }
pub const fn vpair() -> (r: &'static (u8, u8)) opens_invariants none no_unwind { &(1, 2) }
pub const fn vnone<T: 'static>() -> (r: &'static PhantomData<T>) opens_invariants none no_unwind { &PhantomData }
#[verifier::external_body]
pub fn from_exec() -> (r: usize) { pick3(0).len() + S::new().v.len() + *five() as usize + empty::<u8>().len() + K.len() + E.v.len() + *N as usize }
pub fn from_verified<T: 'static>() { let _a = vpair(); let _b = vfive(); let _c = vnone::<T>(); }
#[verifier::external_body]
pub fn quiet() opens_invariants none no_unwind { let _ = five(); let _ = pick3(1); let _ = S::new(); let _ = empty::<u32>(); }
pub fn go() opens_invariants none no_unwind { quiet(); let _ = vfive(); let _ = vpair(); let _ = vnone::<u8>(); }
pub fn go_generic<T: 'static>() opens_invariants none no_unwind { quiet(); let _ = vfive(); let _ = vnone::<T>(); }
} // verus!
fn main() {}
"#.to_string() => Ok(())
}
test_verify_one_file_with_options! {
    // the same program without the check of drops
    #[test] const_fn_with_promoted_constant_is_accepted_without_the_check ["--no-check-drops"] => r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
use std::marker::PhantomData;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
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
}
} // verus!
pub struct S { pub v: &'static [u8] }
impl S { pub const fn new() -> S { S { v: &[] } } }
pub const fn five() -> &'static u32 { &5 }
pub const fn pick3(_i: usize) -> &'static [u8] { &[1, 2, 3] }
pub const fn empty<T: 'static>() -> &'static [T] { &[] }
pub const K: &[u8] = pick3(0);
pub const N: &u32 = five();
pub const E: S = S::new();
verus! {
pub const fn vfive() -> (r: &'static u32) opens_invariants none no_unwind { &5 }
pub const fn vpair() -> (r: &'static (u8, u8)) opens_invariants none no_unwind { &(1, 2) }
pub const fn vnone<T: 'static>() -> (r: &'static PhantomData<T>) opens_invariants none no_unwind { &PhantomData }
#[verifier::external_body]
pub fn from_exec() -> (r: usize) { pick3(0).len() + S::new().v.len() + *five() as usize + empty::<u8>().len() + K.len() + E.v.len() + *N as usize }
pub fn from_verified<T: 'static>() { let _a = vpair(); let _b = vfive(); let _c = vnone::<T>(); }
#[verifier::external_body]
pub fn quiet() opens_invariants none no_unwind { let _ = five(); let _ = pick3(1); let _ = S::new(); let _ = empty::<u32>(); }
pub fn go() opens_invariants none no_unwind { quiet(); let _ = vfive(); let _ = vpair(); let _ = vnone::<u8>(); }
pub fn go_generic<T: 'static>() opens_invariants none no_unwind { quiet(); let _ = vfive(); let _ = vnone::<T>(); }
} // verus!
fn main() {}
"#.to_string() => Ok(())
}
test_verify_one_file! {
    // only `const fn`s that Verus does not verify (plain Rust), reached from executable code and no `const` item (an item evaluates the function first)
    #[test] const_fn_with_promoted_constant_not_verified_is_accepted r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
use std::marker::PhantomData;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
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
}
} // verus!
pub struct S { pub v: &'static [u8] }
impl S { pub const fn new() -> S { S { v: &[] } } }
pub const fn five() -> &'static u32 { &5 }
pub const fn pick3(_i: usize) -> &'static [u8] { &[1, 2, 3] }
pub const fn empty<T: 'static>() -> &'static [T] { &[] }
verus! {
#[verifier::external_body]
pub fn from_exec() -> (r: usize) { pick3(0).len() + S::new().v.len() + *five() as usize + empty::<u8>().len() }
#[verifier::external_body]
pub fn quiet() opens_invariants none no_unwind { let _ = five(); let _ = pick3(1); let _ = S::new(); let _ = empty::<u32>(); }
pub fn go() opens_invariants none no_unwind { quiet(); }
} // verus!
fn main() {}
"#.to_string() => Ok(())
}
test_verify_one_file! {
    // only `const fn`s that Verus verifies, with and without `no_unwind` callers
    #[test] const_fn_with_promoted_constant_verified_is_accepted r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
use std::marker::PhantomData;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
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
}
pub const fn vfive() -> (r: &'static u32) opens_invariants none no_unwind { &5 }
pub const fn vpair() -> (r: &'static (u8, u8)) opens_invariants none no_unwind { &(1, 2) }
pub const fn vnone<T: 'static>() -> (r: &'static PhantomData<T>) opens_invariants none no_unwind { &PhantomData }
pub fn from_verified<T: 'static>() { let _a = vpair(); let _b = vfive(); let _c = vnone::<T>(); }
pub fn go() opens_invariants none no_unwind { let _ = vfive(); let _ = vpair(); let _ = vnone::<u8>(); }
pub fn go_generic<T: 'static>() opens_invariants none no_unwind { let _ = vfive(); let _ = vnone::<T>(); }
} // verus!
fn main() {}
"#.to_string() => Ok(())
}
test_verify_one_file! {
    // a generic function with a `const fn` that has a promoted constant, instantiated by a caller
    #[test] const_fn_with_promoted_constant_in_instantiated_generic_is_accepted r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
use std::marker::PhantomData;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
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
}
} // verus!
pub struct S { pub v: &'static [u8] }
impl S { pub const fn new() -> S { S { v: &[] } } }
pub const fn five() -> &'static u32 { &5 }
pub const fn pick3(_i: usize) -> &'static [u8] { &[1, 2, 3] }
pub const fn empty<T: 'static>() -> &'static [T] { &[] }
pub const K: &[u8] = pick3(0);
pub const N: &u32 = five();
pub const E: S = S::new();
verus! {
pub const fn vfive() -> (r: &'static u32) opens_invariants none no_unwind { &5 }
pub const fn vpair() -> (r: &'static (u8, u8)) opens_invariants none no_unwind { &(1, 2) }
pub const fn vnone<T: 'static>() -> (r: &'static PhantomData<T>) opens_invariants none no_unwind { &PhantomData }
#[verifier::external_body]
pub fn from_exec() -> (r: usize) { pick3(0).len() + S::new().v.len() + *five() as usize + empty::<u8>().len() + K.len() + E.v.len() + *N as usize }
pub fn from_verified<T: 'static>() { let _a = vpair(); let _b = vfive(); let _c = vnone::<T>(); }
#[verifier::external_body]
pub fn quiet() opens_invariants none no_unwind { let _ = five(); let _ = pick3(1); let _ = S::new(); let _ = empty::<u32>(); }
pub fn go() opens_invariants none no_unwind { quiet(); let _ = vfive(); let _ = vpair(); let _ = vnone::<u8>(); }
pub fn go_generic<T: 'static>() opens_invariants none no_unwind { quiet(); let _ = vfive(); let _ = vnone::<T>(); }
pub fn caller() opens_invariants none no_unwind { go_generic::<u8>(); }
} // verus!
fn main() {}
"#.to_string() => Ok(())
}
test_verify_one_file! {
    // the check reads the body of such a `const fn`: the `dyn` value that it makes is found
    #[test] const_fn_with_promoted_constant_that_makes_a_dyn_is_rejected r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
use std::marker::PhantomData;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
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
}
pub const fn vfive() -> (r: &'static u32) opens_invariants none no_unwind { &5 }
pub const fn vpair() -> (r: &'static (u8, u8)) opens_invariants none no_unwind { &(1, 2) }
pub const fn vnone<T: 'static>() -> (r: &'static PhantomData<T>) opens_invariants none no_unwind { &PhantomData }
pub trait Dy { fn m(&self) opens_invariants none no_unwind; }
pub struct Sd<T>(pub T);
impl<T> Dy for Sd<T> { #[verifier::external_body] fn m(&self) { let _p = PanickingDrop(1); } }
#[verifier::external] pub const fn mkdy() -> &'static dyn Dy { let _t: &'static [u8] = &[1, 2]; &Sd(1u8) }
#[verifier::external_body] pub fn mk<U: 'static>(u: U) -> (r: &'static dyn Dy) opens_invariants none no_unwind { mkdy() }
pub fn go4<T: 'static>(h: &Holder, d: T) { proof { use_type_invariant(h); } open_local_invariant!(h.inv.borrow() => g => {
 h.cell.write(Tracked(&mut g), 0u32);
 let r = mk(d); r.m();
 h.cell.write(Tracked(&mut g), 1u32);
 }); }
} // verus!
fn main() {}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "which may drop a `PanickingDrop`, whose `Drop` impl is not verified")
}
test_verify_one_file! {
    // control: the same with a method that does not drop
    #[test] const_fn_with_promoted_constant_that_makes_a_quiet_dyn_is_accepted r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
use std::marker::PhantomData;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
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
}
pub const fn vfive() -> (r: &'static u32) opens_invariants none no_unwind { &5 }
pub const fn vpair() -> (r: &'static (u8, u8)) opens_invariants none no_unwind { &(1, 2) }
pub const fn vnone<T: 'static>() -> (r: &'static PhantomData<T>) opens_invariants none no_unwind { &PhantomData }
pub trait Dy { fn m(&self) opens_invariants none no_unwind; }
pub struct Sd<T>(pub T);
impl<T> Dy for Sd<T> { #[verifier::external_body] fn m(&self) { } }
#[verifier::external] pub const fn mkdy() -> &'static dyn Dy { let _t: &'static [u8] = &[1, 2]; &Sd(1u8) }
#[verifier::external_body] pub fn mk<U: 'static>(u: U) -> (r: &'static dyn Dy) opens_invariants none no_unwind { mkdy() }
pub fn go4<T: 'static>(h: &Holder, d: T) { proof { use_type_invariant(h); } open_local_invariant!(h.inv.borrow() => g => {
 h.cell.write(Tracked(&mut g), 0u32);
 let r = mk(d); r.m();
 h.cell.write(Tracked(&mut g), 1u32);
 }); }
} // verus!
fn main() {}
"#.to_string() => Ok(())
}
test_verify_one_file! {
    // a constant of type `[*const (); 2]` that depends on the parameter holds a `dyn` value: the code of the constant is read
    #[test] const_of_raw_pointer_array_depending_on_parameter_is_rejected r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
use std::marker::PhantomData;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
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
}
pub trait Dy { fn m(&self) opens_invariants none no_unwind; }
pub struct Sq;
impl Dy for Sq { #[verifier::external_body] fn m(&self) { } }
pub struct Sd<T>(pub T);
impl<T> Dy for Sd<T> { #[verifier::external_body] fn m(&self) { let _p = PanickingDrop(1); } }
pub struct Sdq<T>(pub T);
impl<T> Dy for Sdq<T> { #[verifier::external_body] fn m(&self) { } }
#[verifier::external_body] pub fn mkqd() -> (r: &'static dyn Dy) opens_invariants none no_unwind { &Sq }
#[verifier::external_body] pub fn mk<U: 'static>(u: U) -> (r: &'static dyn Dy) opens_invariants none no_unwind { unsafe { std::mem::transmute::<[*const (); 2], &'static dyn Dy>(Gd::<U>::D) } }
pub fn go4<T: 'static>(h: &Holder, d: T) { proof { use_type_invariant(h); } let q = mkqd(); open_local_invariant!(h.inv.borrow() => g => {
 h.cell.write(Tracked(&mut g), 0u32);
 let r = mk(d); r.m(); q.m();
 h.cell.write(Tracked(&mut g), 1u32);
 }); }
} // verus!
fn main() {}
pub struct Gd<U>(std::marker::PhantomData<U>);
impl<U: 'static> Gd<U> { const D: [*const (); 2] = unsafe { std::mem::transmute::<&'static dyn Dy, [*const (); 2]>(&Sd(PhantomData::<U>)) }; }
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "which may drop a `PanickingDrop`, whose `Drop` impl is not verified")
}
test_verify_one_file! {
    // control: the same with a `dyn` value whose method does not drop
    #[test] const_of_raw_pointer_array_depending_on_parameter_quiet_is_accepted r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
use std::marker::PhantomData;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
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
}
pub trait Dy { fn m(&self) opens_invariants none no_unwind; }
pub struct Sq;
impl Dy for Sq { #[verifier::external_body] fn m(&self) { } }
pub struct Sd<T>(pub T);
impl<T> Dy for Sd<T> { #[verifier::external_body] fn m(&self) { let _p = PanickingDrop(1); } }
pub struct Sdq<T>(pub T);
impl<T> Dy for Sdq<T> { #[verifier::external_body] fn m(&self) { } }
#[verifier::external_body] pub fn mkqd() -> (r: &'static dyn Dy) opens_invariants none no_unwind { &Sq }
#[verifier::external_body] pub fn mk<U: 'static>(u: U) -> (r: &'static dyn Dy) opens_invariants none no_unwind { unsafe { std::mem::transmute::<[*const (); 2], &'static dyn Dy>(Gd::<U>::D) } }
pub fn go4<T: 'static>(h: &Holder, d: T) { proof { use_type_invariant(h); } let q = mkqd(); open_local_invariant!(h.inv.borrow() => g => {
 h.cell.write(Tracked(&mut g), 0u32);
 let r = mk(d); r.m(); q.m();
 h.cell.write(Tracked(&mut g), 1u32);
 }); }
} // verus!
fn main() {}
pub struct Gd<U>(std::marker::PhantomData<U>);
impl<U: 'static> Gd<U> { const D: [*const (); 2] = unsafe { std::mem::transmute::<&'static dyn Dy, [*const (); 2]>(&Sdq(PhantomData::<U>)) }; }
"#.to_string() => Ok(())
}
test_verify_one_file! {
    // a constant of type `(*const (), *const ())` that depends on the parameter holds a `dyn` value: the code of the constant is read
    #[test] const_of_raw_pointer_tuple_depending_on_parameter_is_rejected r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
use std::marker::PhantomData;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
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
}
pub trait Dy { fn m(&self) opens_invariants none no_unwind; }
pub struct Sq;
impl Dy for Sq { #[verifier::external_body] fn m(&self) { } }
pub struct Sd<T>(pub T);
impl<T> Dy for Sd<T> { #[verifier::external_body] fn m(&self) { let _p = PanickingDrop(1); } }
pub struct Sdq<T>(pub T);
impl<T> Dy for Sdq<T> { #[verifier::external_body] fn m(&self) { } }
#[verifier::external_body] pub fn mkqd() -> (r: &'static dyn Dy) opens_invariants none no_unwind { &Sq }
#[verifier::external_body] pub fn mk<U: 'static>(u: U) -> (r: &'static dyn Dy) opens_invariants none no_unwind { unsafe { std::mem::transmute::<(*const (), *const ()), &'static dyn Dy>(Gd::<U>::D) } }
pub fn go4<T: 'static>(h: &Holder, d: T) { proof { use_type_invariant(h); } let q = mkqd(); open_local_invariant!(h.inv.borrow() => g => {
 h.cell.write(Tracked(&mut g), 0u32);
 let r = mk(d); r.m(); q.m();
 h.cell.write(Tracked(&mut g), 1u32);
 }); }
} // verus!
fn main() {}
pub struct Gd<U>(std::marker::PhantomData<U>);
impl<U: 'static> Gd<U> { const D: (*const (), *const ()) = unsafe { std::mem::transmute::<&'static dyn Dy, (*const (), *const ())>(&Sd(PhantomData::<U>)) }; }
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "which may drop a `PanickingDrop`, whose `Drop` impl is not verified")
}
test_verify_one_file! {
    // control: the same with a `dyn` value whose method does not drop
    #[test] const_of_raw_pointer_tuple_depending_on_parameter_quiet_is_accepted r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
use std::marker::PhantomData;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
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
}
pub trait Dy { fn m(&self) opens_invariants none no_unwind; }
pub struct Sq;
impl Dy for Sq { #[verifier::external_body] fn m(&self) { } }
pub struct Sd<T>(pub T);
impl<T> Dy for Sd<T> { #[verifier::external_body] fn m(&self) { let _p = PanickingDrop(1); } }
pub struct Sdq<T>(pub T);
impl<T> Dy for Sdq<T> { #[verifier::external_body] fn m(&self) { } }
#[verifier::external_body] pub fn mkqd() -> (r: &'static dyn Dy) opens_invariants none no_unwind { &Sq }
#[verifier::external_body] pub fn mk<U: 'static>(u: U) -> (r: &'static dyn Dy) opens_invariants none no_unwind { unsafe { std::mem::transmute::<(*const (), *const ()), &'static dyn Dy>(Gd::<U>::D) } }
pub fn go4<T: 'static>(h: &Holder, d: T) { proof { use_type_invariant(h); } let q = mkqd(); open_local_invariant!(h.inv.borrow() => g => {
 h.cell.write(Tracked(&mut g), 0u32);
 let r = mk(d); r.m(); q.m();
 h.cell.write(Tracked(&mut g), 1u32);
 }); }
} // verus!
fn main() {}
pub struct Gd<U>(std::marker::PhantomData<U>);
impl<U: 'static> Gd<U> { const D: (*const (), *const ()) = unsafe { std::mem::transmute::<&'static dyn Dy, (*const (), *const ())>(&Sdq(PhantomData::<U>)) }; }
"#.to_string() => Ok(())
}
test_verify_one_file! {
    // a constant of type `std::mem::MaybeUninit<[u8; 16]>` that depends on the parameter holds a `dyn` value: the code of the constant is read
    #[test] const_of_maybe_uninit_bytes_depending_on_parameter_is_rejected r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
use std::marker::PhantomData;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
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
}
pub trait Dy { fn m(&self) opens_invariants none no_unwind; }
pub struct Sq;
impl Dy for Sq { #[verifier::external_body] fn m(&self) { } }
pub struct Sd<T>(pub T);
impl<T> Dy for Sd<T> { #[verifier::external_body] fn m(&self) { let _p = PanickingDrop(1); } }
pub struct Sdq<T>(pub T);
impl<T> Dy for Sdq<T> { #[verifier::external_body] fn m(&self) { } }
#[verifier::external_body] pub fn mkqd() -> (r: &'static dyn Dy) opens_invariants none no_unwind { &Sq }
#[verifier::external_body] pub fn mk<U: 'static>(u: U) -> (r: &'static dyn Dy) opens_invariants none no_unwind { unsafe { std::mem::transmute::<std::mem::MaybeUninit<[u8; 16]>, &'static dyn Dy>(Gd::<U>::D) } }
pub fn go4<T: 'static>(h: &Holder, d: T) { proof { use_type_invariant(h); } let q = mkqd(); open_local_invariant!(h.inv.borrow() => g => {
 h.cell.write(Tracked(&mut g), 0u32);
 let r = mk(d); r.m(); q.m();
 h.cell.write(Tracked(&mut g), 1u32);
 }); }
} // verus!
fn main() {}
pub struct Gd<U>(std::marker::PhantomData<U>);
impl<U: 'static> Gd<U> { const D: std::mem::MaybeUninit<[u8; 16]> = unsafe { std::mem::transmute::<&'static dyn Dy, std::mem::MaybeUninit<[u8; 16]>>(&Sd(PhantomData::<U>)) }; }
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "which may drop a `PanickingDrop`, whose `Drop` impl is not verified")
}
test_verify_one_file! {
    // control: the same with a `dyn` value whose method does not drop
    #[test] const_of_maybe_uninit_bytes_depending_on_parameter_quiet_is_accepted r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
use std::marker::PhantomData;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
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
}
pub trait Dy { fn m(&self) opens_invariants none no_unwind; }
pub struct Sq;
impl Dy for Sq { #[verifier::external_body] fn m(&self) { } }
pub struct Sd<T>(pub T);
impl<T> Dy for Sd<T> { #[verifier::external_body] fn m(&self) { let _p = PanickingDrop(1); } }
pub struct Sdq<T>(pub T);
impl<T> Dy for Sdq<T> { #[verifier::external_body] fn m(&self) { } }
#[verifier::external_body] pub fn mkqd() -> (r: &'static dyn Dy) opens_invariants none no_unwind { &Sq }
#[verifier::external_body] pub fn mk<U: 'static>(u: U) -> (r: &'static dyn Dy) opens_invariants none no_unwind { unsafe { std::mem::transmute::<std::mem::MaybeUninit<[u8; 16]>, &'static dyn Dy>(Gd::<U>::D) } }
pub fn go4<T: 'static>(h: &Holder, d: T) { proof { use_type_invariant(h); } let q = mkqd(); open_local_invariant!(h.inv.borrow() => g => {
 h.cell.write(Tracked(&mut g), 0u32);
 let r = mk(d); r.m(); q.m();
 h.cell.write(Tracked(&mut g), 1u32);
 }); }
} // verus!
fn main() {}
pub struct Gd<U>(std::marker::PhantomData<U>);
impl<U: 'static> Gd<U> { const D: std::mem::MaybeUninit<[u8; 16]> = unsafe { std::mem::transmute::<&'static dyn Dy, std::mem::MaybeUninit<[u8; 16]>>(&Sdq(PhantomData::<U>)) }; }
"#.to_string() => Ok(())
}
test_verify_one_file! {
    // a constant of type `[usize; 2]` that depends on the parameter holds a `dyn` value: the code of the constant is read
    #[test] const_of_integer_pair_depending_on_parameter_is_rejected r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
use std::marker::PhantomData;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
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
}
pub trait Dy { fn m(&self) opens_invariants none no_unwind; }
pub struct Sq;
impl Dy for Sq { #[verifier::external_body] fn m(&self) { } }
pub struct Sd<T>(pub T);
impl<T> Dy for Sd<T> { #[verifier::external_body] fn m(&self) { let _p = PanickingDrop(1); } }
pub struct Sdq<T>(pub T);
impl<T> Dy for Sdq<T> { #[verifier::external_body] fn m(&self) { } }
#[verifier::external_body] pub fn mkqd() -> (r: &'static dyn Dy) opens_invariants none no_unwind { &Sq }
#[verifier::external_body] pub fn mk<U: 'static>(u: U) -> (r: &'static dyn Dy) opens_invariants none no_unwind { unsafe { std::mem::transmute::<[usize; 2], &'static dyn Dy>(Gd::<U>::D) } }
pub fn go4<T: 'static>(h: &Holder, d: T) { proof { use_type_invariant(h); } let q = mkqd(); open_local_invariant!(h.inv.borrow() => g => {
 h.cell.write(Tracked(&mut g), 0u32);
 let r = mk(d); r.m(); q.m();
 h.cell.write(Tracked(&mut g), 1u32);
 }); }
} // verus!
fn main() {}
pub struct Gd<U>(std::marker::PhantomData<U>);
impl<U: 'static> Gd<U> { const D: [usize; 2] = unsafe { std::mem::transmute::<&'static dyn Dy, [usize; 2]>(&Sd(PhantomData::<U>)) }; }
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "which may drop a `PanickingDrop`, whose `Drop` impl is not verified")
}
test_verify_one_file! {
    // control: the same with a `dyn` value whose method does not drop
    #[test] const_of_integer_pair_depending_on_parameter_quiet_is_accepted r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
use std::marker::PhantomData;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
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
}
pub trait Dy { fn m(&self) opens_invariants none no_unwind; }
pub struct Sq;
impl Dy for Sq { #[verifier::external_body] fn m(&self) { } }
pub struct Sd<T>(pub T);
impl<T> Dy for Sd<T> { #[verifier::external_body] fn m(&self) { let _p = PanickingDrop(1); } }
pub struct Sdq<T>(pub T);
impl<T> Dy for Sdq<T> { #[verifier::external_body] fn m(&self) { } }
#[verifier::external_body] pub fn mkqd() -> (r: &'static dyn Dy) opens_invariants none no_unwind { &Sq }
#[verifier::external_body] pub fn mk<U: 'static>(u: U) -> (r: &'static dyn Dy) opens_invariants none no_unwind { unsafe { std::mem::transmute::<[usize; 2], &'static dyn Dy>(Gd::<U>::D) } }
pub fn go4<T: 'static>(h: &Holder, d: T) { proof { use_type_invariant(h); } let q = mkqd(); open_local_invariant!(h.inv.borrow() => g => {
 h.cell.write(Tracked(&mut g), 0u32);
 let r = mk(d); r.m(); q.m();
 h.cell.write(Tracked(&mut g), 1u32);
 }); }
} // verus!
fn main() {}
pub struct Gd<U>(std::marker::PhantomData<U>);
impl<U: 'static> Gd<U> { const D: [usize; 2] = unsafe { std::mem::transmute::<&'static dyn Dy, [usize; 2]>(&Sdq(PhantomData::<U>)) }; }
"#.to_string() => Ok(())
}
test_verify_one_file! {
    // a constant of a union type that depends on the parameter holds a `dyn` value
    #[test] const_of_union_depending_on_parameter_is_rejected r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
use std::marker::PhantomData;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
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
}
pub trait Dy { fn m(&self) opens_invariants none no_unwind; }
pub struct Sq;
impl Dy for Sq { #[verifier::external_body] fn m(&self) { } }
pub struct Sd<T>(pub T);
impl<T> Dy for Sd<T> { #[verifier::external_body] fn m(&self) { let _p = PanickingDrop(1); } }
pub struct Sdq<T>(pub T);
impl<T> Dy for Sdq<T> { #[verifier::external_body] fn m(&self) { } }
#[verifier::external_body] pub fn mkqd() -> (r: &'static dyn Dy) opens_invariants none no_unwind { &Sq }
#[verifier::external_body] pub fn mk<U: 'static>(u: U) -> (r: &'static dyn Dy) opens_invariants none no_unwind { unsafe { Gd::<U>::D.d } }
pub fn go4<T: 'static>(h: &Holder, d: T) { proof { use_type_invariant(h); } let q = mkqd(); open_local_invariant!(h.inv.borrow() => g => {
 h.cell.write(Tracked(&mut g), 0u32);
 let r = mk(d); r.m(); q.m();
 h.cell.write(Tracked(&mut g), 1u32);
 }); }
} // verus!
fn main() {}
pub union Un { pub d: &'static dyn Dy, pub b: [usize; 2] }
pub struct Gd<U>(std::marker::PhantomData<U>);
impl<U: 'static> Gd<U> { const D: Un = Un { d: &Sd(PhantomData::<U>) }; }
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "which may drop a `PanickingDrop`, whose `Drop` impl is not verified")
}
test_verify_one_file! {
    // control: the same with a `dyn` value whose method does not drop
    #[test] const_of_union_depending_on_parameter_quiet_is_accepted r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
use std::marker::PhantomData;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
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
}
pub trait Dy { fn m(&self) opens_invariants none no_unwind; }
pub struct Sq;
impl Dy for Sq { #[verifier::external_body] fn m(&self) { } }
pub struct Sd<T>(pub T);
impl<T> Dy for Sd<T> { #[verifier::external_body] fn m(&self) { let _p = PanickingDrop(1); } }
pub struct Sdq<T>(pub T);
impl<T> Dy for Sdq<T> { #[verifier::external_body] fn m(&self) { } }
#[verifier::external_body] pub fn mkqd() -> (r: &'static dyn Dy) opens_invariants none no_unwind { &Sq }
#[verifier::external_body] pub fn mk<U: 'static>(u: U) -> (r: &'static dyn Dy) opens_invariants none no_unwind { unsafe { Gd::<U>::D.d } }
pub fn go4<T: 'static>(h: &Holder, d: T) { proof { use_type_invariant(h); } let q = mkqd(); open_local_invariant!(h.inv.borrow() => g => {
 h.cell.write(Tracked(&mut g), 0u32);
 let r = mk(d); r.m(); q.m();
 h.cell.write(Tracked(&mut g), 1u32);
 }); }
} // verus!
fn main() {}
pub union Un { pub d: &'static dyn Dy, pub b: [usize; 2] }
pub struct Gd<U>(std::marker::PhantomData<U>);
impl<U: 'static> Gd<U> { const D: Un = Un { d: &Sdq(PhantomData::<U>) }; }
"#.to_string() => Ok(())
}
test_verify_one_file! {
    // a constant that depends on the parameter reads another one that holds a `dyn` value
    #[test] const_reading_const_depending_on_parameter_is_rejected r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
use std::marker::PhantomData;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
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
}
pub trait Dy { fn m(&self) opens_invariants none no_unwind; }
pub struct Sq;
impl Dy for Sq { #[verifier::external_body] fn m(&self) { } }
pub struct Sd<T>(pub T);
impl<T> Dy for Sd<T> { #[verifier::external_body] fn m(&self) { let _p = PanickingDrop(1); } }
pub struct Sdq<T>(pub T);
impl<T> Dy for Sdq<T> { #[verifier::external_body] fn m(&self) { } }
#[verifier::external_body] pub fn mkqd() -> (r: &'static dyn Dy) opens_invariants none no_unwind { &Sq }
#[verifier::external_body] pub fn mk<U: 'static>(u: U) -> (r: &'static dyn Dy) opens_invariants none no_unwind { unsafe { std::mem::transmute::<[*const (); 2], &'static dyn Dy>(Gd::<U>::E) } }
pub fn go4<T: 'static>(h: &Holder, d: T) { proof { use_type_invariant(h); } let q = mkqd(); open_local_invariant!(h.inv.borrow() => g => {
 h.cell.write(Tracked(&mut g), 0u32);
 let r = mk(d); r.m(); q.m();
 h.cell.write(Tracked(&mut g), 1u32);
 }); }
} // verus!
fn main() {}
pub struct Gd<U>(std::marker::PhantomData<U>);
impl<U: 'static> Gd<U> { const D: &'static dyn Dy = &Sd(PhantomData::<U>); const E: [*const (); 2] = unsafe { std::mem::transmute::<&'static dyn Dy, [*const (); 2]>(Self::D) }; }
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "which may drop a `PanickingDrop`, whose `Drop` impl is not verified")
}
test_verify_one_file! {
    // control: the same with a `dyn` value whose method does not drop
    #[test] const_reading_const_depending_on_parameter_quiet_is_accepted r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
use std::marker::PhantomData;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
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
}
pub trait Dy { fn m(&self) opens_invariants none no_unwind; }
pub struct Sq;
impl Dy for Sq { #[verifier::external_body] fn m(&self) { } }
pub struct Sd<T>(pub T);
impl<T> Dy for Sd<T> { #[verifier::external_body] fn m(&self) { let _p = PanickingDrop(1); } }
pub struct Sdq<T>(pub T);
impl<T> Dy for Sdq<T> { #[verifier::external_body] fn m(&self) { } }
#[verifier::external_body] pub fn mkqd() -> (r: &'static dyn Dy) opens_invariants none no_unwind { &Sq }
#[verifier::external_body] pub fn mk<U: 'static>(u: U) -> (r: &'static dyn Dy) opens_invariants none no_unwind { unsafe { std::mem::transmute::<[*const (); 2], &'static dyn Dy>(Gd::<U>::E) } }
pub fn go4<T: 'static>(h: &Holder, d: T) { proof { use_type_invariant(h); } let q = mkqd(); open_local_invariant!(h.inv.borrow() => g => {
 h.cell.write(Tracked(&mut g), 0u32);
 let r = mk(d); r.m(); q.m();
 h.cell.write(Tracked(&mut g), 1u32);
 }); }
} // verus!
fn main() {}
pub struct Gd<U>(std::marker::PhantomData<U>);
impl<U: 'static> Gd<U> { const D: &'static dyn Dy = &Sdq(PhantomData::<U>); const E: [*const (); 2] = unsafe { std::mem::transmute::<&'static dyn Dy, [*const (); 2]>(Self::D) }; }
"#.to_string() => Ok(())
}
test_verify_one_file! {
    // a promoted table of function pointers that depends on the parameter, in a function that relies on nothing
    #[test] const_of_function_pointers_depending_on_parameter_is_accepted r#"use vstd::prelude::*;
verus! {
#[verifier::external_body]
pub fn ext<T: 'static>(t: &T) -> bool {
    fn a<T>(_t: &T) -> bool { true }
    fn b<T>(_t: &T) -> bool { false }
    let fs: &[fn(&T) -> bool] = &[a::<T>, b::<T>];
    fs[0](t)
}
pub fn go<T: 'static>(t: &T) -> bool { ext(t) }
} // verus!
fn main() {}
"#.to_string() => Ok(())
}
test_verify_one_file! {
    // `Waker::from(Arc<W>)` (a constant of std that depends on the parameter and holds function pointers)
    #[test] waker_from_arc_in_generic_function_is_accepted r#"use vstd::prelude::*;
verus! {
#[verifier::external_body]
fn ext<T: 'static + Send + Sync>(t: T) {
    struct Ww<T>(T);
    impl<T: Send + Sync + 'static> std::task::Wake for Ww<T> { fn wake(self: std::sync::Arc<Self>) {} }
    let w = std::task::Waker::from(std::sync::Arc::new(Ww(t)));
    w.wake_by_ref();
}
pub fn go<T: 'static + Send + Sync>(t: T) { ext(t) }
} // verus!
fn main() {}
"#.to_string() => Ok(())
}
test_verify_one_file! {
    // a function that a constant points to, called through the pointer where Verus relies on no unwinding
    #[test] const_of_function_pointers_called_where_relied_on_is_rejected r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
use std::marker::PhantomData;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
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
}
pub trait Dy { fn m(&self) opens_invariants none no_unwind; }
pub struct Sq;
impl Dy for Sq { #[verifier::external_body] fn m(&self) { } }
pub struct Sd<T>(pub T);
impl<T> Dy for Sd<T> { #[verifier::external_body] fn m(&self) { let _p = PanickingDrop(1); } }
pub struct Sdq<T>(pub T);
impl<T> Dy for Sdq<T> { #[verifier::external_body] fn m(&self) { } }
#[verifier::external_body] pub fn mkqd() -> (r: &'static dyn Dy) opens_invariants none no_unwind { &Sq }
#[verifier::external_body] pub fn mk<U: 'static>(u: U) -> (r: &'static dyn Dy) opens_invariants none no_unwind { (Gd::<U>::F[0])() }
pub fn go4<T: 'static>(h: &Holder, d: T) { proof { use_type_invariant(h); } let q = mkqd(); open_local_invariant!(h.inv.borrow() => g => {
 h.cell.write(Tracked(&mut g), 0u32);
 let r = mk(d); r.m(); q.m();
 h.cell.write(Tracked(&mut g), 1u32);
 }); }
} // verus!
fn main() {}
pub struct Gd<U>(std::marker::PhantomData<U>);
fn mkd<U: 'static>() -> &'static dyn Dy { &Sdq(PhantomData::<U>) }
impl<U: 'static> Gd<U> { const F: [fn() -> &'static dyn Dy; 1] = [mkd::<U>]; }
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "a call through a function pointer")
}
test_verify_one_file! {
    // a chain of constants that depend on the parameter, deeper than the check reads: the vtables of `Dy` are not known, and a call through a `dyn Dy` where Verus relies on no unwinding fails
    #[test] const_chain_too_deep_makes_dyn_facts_incomplete r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
use std::marker::PhantomData;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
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
}
pub trait Dy { fn m(&self) opens_invariants none no_unwind; }
pub struct Sq;
impl Dy for Sq { #[verifier::external_body] fn m(&self) { } }
pub struct Sd<T>(pub T);
impl<T> Dy for Sd<T> { #[verifier::external_body] fn m(&self) { let _p = PanickingDrop(1); } }
pub struct Sdq<T>(pub T);
impl<T> Dy for Sdq<T> { #[verifier::external_body] fn m(&self) { } }
#[verifier::external_body] pub fn mkqd() -> (r: &'static dyn Dy) opens_invariants none no_unwind { &Sq }
#[verifier::external_body] pub fn mk<U: 'static>(u: U) -> (r: &'static dyn Dy) opens_invariants none no_unwind { Gd::<U>::C0 }
pub fn go4<T: 'static>(h: &Holder, d: T) { proof { use_type_invariant(h); } let q = mkqd(); open_local_invariant!(h.inv.borrow() => g => {
 h.cell.write(Tracked(&mut g), 0u32);
 let r = mk(d); r.m(); q.m();
 h.cell.write(Tracked(&mut g), 1u32);
 }); }
} // verus!
fn main() {}
pub struct Gd<U>(std::marker::PhantomData<U>);
impl<U: 'static> Gd<U> {
    const C0: &'static dyn Dy = Self::C1;
    const C1: &'static dyn Dy = Self::C2;
    const C2: &'static dyn Dy = Self::C3;
    const C3: &'static dyn Dy = Self::C4;
    const C4: &'static dyn Dy = Self::C5;
    const C5: &'static dyn Dy = Self::C6;
    const C6: &'static dyn Dy = Self::C7;
    const C7: &'static dyn Dy = Self::C8;
    const C8: &'static dyn Dy = Self::C9;
    const C9: &'static dyn Dy = Self::C10;
    const C10: &'static dyn Dy = Self::C11;
    const C11: &'static dyn Dy = Self::C12;
    const C12: &'static dyn Dy = Self::C13;
    const C13: &'static dyn Dy = Self::C14;
    const C14: &'static dyn Dy = Self::C15;
    const C15: &'static dyn Dy = Self::C16;
    const C16: &'static dyn Dy = Self::C17;
    const C17: &'static dyn Dy = Self::C18;
    const C18: &'static dyn Dy = Self::C19;
    const C19: &'static dyn Dy = Self::C20;
    const C20: &'static dyn Dy = &Sdq(PhantomData::<U>);
}
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "the drop check could not read it, so its vtables are not known")
}
test_verify_one_file! {
    // control: the same without a call through `dyn` where Verus relies on no unwinding
    #[test] const_chain_too_deep_without_dyn_call_is_accepted r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
use std::marker::PhantomData;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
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
}
pub trait Dy { fn m(&self) opens_invariants none no_unwind; }
pub struct Sq;
impl Dy for Sq { #[verifier::external_body] fn m(&self) { } }
pub struct Sd<T>(pub T);
impl<T> Dy for Sd<T> { #[verifier::external_body] fn m(&self) { let _p = PanickingDrop(1); } }
pub struct Sdq<T>(pub T);
impl<T> Dy for Sdq<T> { #[verifier::external_body] fn m(&self) { } }
#[verifier::external_body] pub fn mkqd() -> (r: &'static dyn Dy) opens_invariants none no_unwind { &Sq }
#[verifier::external_body] pub fn mk<U: 'static>(u: U) -> (r: &'static dyn Dy) opens_invariants none no_unwind { Gd::<U>::C0 }
pub fn go4<T: 'static>(h: &Holder, d: T) { proof { use_type_invariant(h); } let q = mkqd(); open_local_invariant!(h.inv.borrow() => g => {
 h.cell.write(Tracked(&mut g), 0u32);
 let _r = mk(d);
 h.cell.write(Tracked(&mut g), 1u32);
 }); }
} // verus!
fn main() {}
pub struct Gd<U>(std::marker::PhantomData<U>);
impl<U: 'static> Gd<U> {
    const C0: &'static dyn Dy = Self::C1;
    const C1: &'static dyn Dy = Self::C2;
    const C2: &'static dyn Dy = Self::C3;
    const C3: &'static dyn Dy = Self::C4;
    const C4: &'static dyn Dy = Self::C5;
    const C5: &'static dyn Dy = Self::C6;
    const C6: &'static dyn Dy = Self::C7;
    const C7: &'static dyn Dy = Self::C8;
    const C8: &'static dyn Dy = Self::C9;
    const C9: &'static dyn Dy = Self::C10;
    const C10: &'static dyn Dy = Self::C11;
    const C11: &'static dyn Dy = Self::C12;
    const C12: &'static dyn Dy = Self::C13;
    const C13: &'static dyn Dy = Self::C14;
    const C14: &'static dyn Dy = Self::C15;
    const C15: &'static dyn Dy = Self::C16;
    const C16: &'static dyn Dy = Self::C17;
    const C17: &'static dyn Dy = Self::C18;
    const C18: &'static dyn Dy = Self::C19;
    const C19: &'static dyn Dy = Self::C20;
    const C20: &'static dyn Dy = &Sdq(PhantomData::<U>);
}
"#.to_string() => Ok(())
}
test_verify_one_file! {
    // `Clone` of a tuple (a shim of the compiler) calls a `Clone` impl that makes the `dyn` value
    #[test] clone_shim_of_tuple_is_rejected r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
use std::marker::PhantomData;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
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
}
pub trait Dy { fn m(&self) opens_invariants none no_unwind; }
pub struct Sq;
impl Dy for Sq { #[verifier::external_body] fn m(&self) { } }
pub struct Sd<T>(pub T);
impl<T> Dy for Sd<T> { #[verifier::external_body] fn m(&self) { let _p = PanickingDrop(1); } }
pub struct Sdq<T>(pub T);
impl<T> Dy for Sdq<T> { #[verifier::external_body] fn m(&self) { } }
#[verifier::external_body] pub fn mkqd() -> (r: &'static dyn Dy) opens_invariants none no_unwind { &Sq }
#[verifier::external_body] pub fn mk<U: 'static>(u: U) -> (r: &'static dyn Dy) opens_invariants none no_unwind { let t = (A::<U>(PhantomData), 1u8); let _c = t.clone(); unsafe { LKS.unwrap() } }
pub fn go4<T: 'static>(h: &Holder, d: T) { proof { use_type_invariant(h); } let q = mkqd(); open_local_invariant!(h.inv.borrow() => g => {
 h.cell.write(Tracked(&mut g), 0u32);
 let r = mk(d); r.m(); q.m();
 h.cell.write(Tracked(&mut g), 1u32);
 }); }
} // verus!
fn main() {}
pub struct A<U>(pub PhantomData<U>);
impl<U: 'static> Clone for A<U> { fn clone(&self) -> A<U> { unsafe { LKS = Some(Box::leak(Box::new(Sd(PhantomData::<U>)))); } A(PhantomData) } }
static mut LKS: Option<&'static dyn Dy> = None;
fn leak<U: 'static>() { unsafe { LKS = Some(Box::leak(Box::new(Sd(PhantomData::<U>)))); } }
fn call_once<F: FnOnce()>(f: F) { f() }
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "which may drop a `PanickingDrop`, whose `Drop` impl is not verified")
}
test_verify_one_file! {
    // control: the same with a `dyn` value whose method does not drop
    #[test] clone_shim_of_tuple_quiet_is_accepted r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
use std::marker::PhantomData;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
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
}
pub trait Dy { fn m(&self) opens_invariants none no_unwind; }
pub struct Sq;
impl Dy for Sq { #[verifier::external_body] fn m(&self) { } }
pub struct Sd<T>(pub T);
impl<T> Dy for Sd<T> { #[verifier::external_body] fn m(&self) { let _p = PanickingDrop(1); } }
pub struct Sdq<T>(pub T);
impl<T> Dy for Sdq<T> { #[verifier::external_body] fn m(&self) { } }
#[verifier::external_body] pub fn mkqd() -> (r: &'static dyn Dy) opens_invariants none no_unwind { &Sq }
#[verifier::external_body] pub fn mk<U: 'static>(u: U) -> (r: &'static dyn Dy) opens_invariants none no_unwind { let t = (A::<U>(PhantomData), 1u8); let _c = t.clone(); unsafe { LKS.unwrap() } }
pub fn go4<T: 'static>(h: &Holder, d: T) { proof { use_type_invariant(h); } let q = mkqd(); open_local_invariant!(h.inv.borrow() => g => {
 h.cell.write(Tracked(&mut g), 0u32);
 let r = mk(d); r.m(); q.m();
 h.cell.write(Tracked(&mut g), 1u32);
 }); }
} // verus!
fn main() {}
pub struct A<U>(pub PhantomData<U>);
impl<U: 'static> Clone for A<U> { fn clone(&self) -> A<U> { unsafe { LKS = Some(Box::leak(Box::new(Sdq(PhantomData::<U>)))); } A(PhantomData) } }
static mut LKS: Option<&'static dyn Dy> = None;
fn leak<U: 'static>() { unsafe { LKS = Some(Box::leak(Box::new(Sdq(PhantomData::<U>)))); } }
fn call_once<F: FnOnce()>(f: F) { f() }
"#.to_string() => Ok(())
}
test_verify_one_file! {
    // `Clone` of a closure that captures a value whose `Clone` impl makes the `dyn` value
    #[test] clone_shim_of_closure_is_rejected r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
use std::marker::PhantomData;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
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
}
pub trait Dy { fn m(&self) opens_invariants none no_unwind; }
pub struct Sq;
impl Dy for Sq { #[verifier::external_body] fn m(&self) { } }
pub struct Sd<T>(pub T);
impl<T> Dy for Sd<T> { #[verifier::external_body] fn m(&self) { let _p = PanickingDrop(1); } }
pub struct Sdq<T>(pub T);
impl<T> Dy for Sdq<T> { #[verifier::external_body] fn m(&self) { } }
#[verifier::external_body] pub fn mkqd() -> (r: &'static dyn Dy) opens_invariants none no_unwind { &Sq }
#[verifier::external_body] pub fn mk<U: 'static>(u: U) -> (r: &'static dyn Dy) opens_invariants none no_unwind { let a = A::<U>(PhantomData); let f = move || { let _x = &a; }; let _g = f.clone(); unsafe { LKS.unwrap() } }
pub fn go4<T: 'static>(h: &Holder, d: T) { proof { use_type_invariant(h); } let q = mkqd(); open_local_invariant!(h.inv.borrow() => g => {
 h.cell.write(Tracked(&mut g), 0u32);
 let r = mk(d); r.m(); q.m();
 h.cell.write(Tracked(&mut g), 1u32);
 }); }
} // verus!
fn main() {}
pub struct A<U>(pub PhantomData<U>);
impl<U: 'static> Clone for A<U> { fn clone(&self) -> A<U> { unsafe { LKS = Some(Box::leak(Box::new(Sd(PhantomData::<U>)))); } A(PhantomData) } }
static mut LKS: Option<&'static dyn Dy> = None;
fn leak<U: 'static>() { unsafe { LKS = Some(Box::leak(Box::new(Sd(PhantomData::<U>)))); } }
fn call_once<F: FnOnce()>(f: F) { f() }
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "which may drop a `PanickingDrop`, whose `Drop` impl is not verified")
}
test_verify_one_file! {
    // control: the same with a `dyn` value whose method does not drop
    #[test] clone_shim_of_closure_quiet_is_accepted r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
use std::marker::PhantomData;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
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
}
pub trait Dy { fn m(&self) opens_invariants none no_unwind; }
pub struct Sq;
impl Dy for Sq { #[verifier::external_body] fn m(&self) { } }
pub struct Sd<T>(pub T);
impl<T> Dy for Sd<T> { #[verifier::external_body] fn m(&self) { let _p = PanickingDrop(1); } }
pub struct Sdq<T>(pub T);
impl<T> Dy for Sdq<T> { #[verifier::external_body] fn m(&self) { } }
#[verifier::external_body] pub fn mkqd() -> (r: &'static dyn Dy) opens_invariants none no_unwind { &Sq }
#[verifier::external_body] pub fn mk<U: 'static>(u: U) -> (r: &'static dyn Dy) opens_invariants none no_unwind { let a = A::<U>(PhantomData); let f = move || { let _x = &a; }; let _g = f.clone(); unsafe { LKS.unwrap() } }
pub fn go4<T: 'static>(h: &Holder, d: T) { proof { use_type_invariant(h); } let q = mkqd(); open_local_invariant!(h.inv.borrow() => g => {
 h.cell.write(Tracked(&mut g), 0u32);
 let r = mk(d); r.m(); q.m();
 h.cell.write(Tracked(&mut g), 1u32);
 }); }
} // verus!
fn main() {}
pub struct A<U>(pub PhantomData<U>);
impl<U: 'static> Clone for A<U> { fn clone(&self) -> A<U> { unsafe { LKS = Some(Box::leak(Box::new(Sdq(PhantomData::<U>)))); } A(PhantomData) } }
static mut LKS: Option<&'static dyn Dy> = None;
fn leak<U: 'static>() { unsafe { LKS = Some(Box::leak(Box::new(Sdq(PhantomData::<U>)))); } }
fn call_once<F: FnOnce()>(f: F) { f() }
"#.to_string() => Ok(())
}
test_verify_one_file! {
    // a closure that is `Fn`, called through `FnOnce::call_once` (a shim of the compiler)
    #[test] closure_once_shim_is_rejected r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
use std::marker::PhantomData;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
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
}
pub trait Dy { fn m(&self) opens_invariants none no_unwind; }
pub struct Sq;
impl Dy for Sq { #[verifier::external_body] fn m(&self) { } }
pub struct Sd<T>(pub T);
impl<T> Dy for Sd<T> { #[verifier::external_body] fn m(&self) { let _p = PanickingDrop(1); } }
pub struct Sdq<T>(pub T);
impl<T> Dy for Sdq<T> { #[verifier::external_body] fn m(&self) { } }
#[verifier::external_body] pub fn mkqd() -> (r: &'static dyn Dy) opens_invariants none no_unwind { &Sq }
#[verifier::external_body] pub fn mk<U: 'static>(u: U) -> (r: &'static dyn Dy) opens_invariants none no_unwind { let f = || leak::<U>(); call_once(f); unsafe { LKS.unwrap() } }
pub fn go4<T: 'static>(h: &Holder, d: T) { proof { use_type_invariant(h); } let q = mkqd(); open_local_invariant!(h.inv.borrow() => g => {
 h.cell.write(Tracked(&mut g), 0u32);
 let r = mk(d); r.m(); q.m();
 h.cell.write(Tracked(&mut g), 1u32);
 }); }
} // verus!
fn main() {}
pub struct A<U>(pub PhantomData<U>);
impl<U: 'static> Clone for A<U> { fn clone(&self) -> A<U> { unsafe { LKS = Some(Box::leak(Box::new(Sd(PhantomData::<U>)))); } A(PhantomData) } }
static mut LKS: Option<&'static dyn Dy> = None;
fn leak<U: 'static>() { unsafe { LKS = Some(Box::leak(Box::new(Sd(PhantomData::<U>)))); } }
fn call_once<F: FnOnce()>(f: F) { f() }
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "which may drop a `PanickingDrop`, whose `Drop` impl is not verified")
}
test_verify_one_file! {
    // control: the same with a `dyn` value whose method does not drop
    #[test] closure_once_shim_quiet_is_accepted r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
use std::marker::PhantomData;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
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
}
pub trait Dy { fn m(&self) opens_invariants none no_unwind; }
pub struct Sq;
impl Dy for Sq { #[verifier::external_body] fn m(&self) { } }
pub struct Sd<T>(pub T);
impl<T> Dy for Sd<T> { #[verifier::external_body] fn m(&self) { let _p = PanickingDrop(1); } }
pub struct Sdq<T>(pub T);
impl<T> Dy for Sdq<T> { #[verifier::external_body] fn m(&self) { } }
#[verifier::external_body] pub fn mkqd() -> (r: &'static dyn Dy) opens_invariants none no_unwind { &Sq }
#[verifier::external_body] pub fn mk<U: 'static>(u: U) -> (r: &'static dyn Dy) opens_invariants none no_unwind { let f = || leak::<U>(); call_once(f); unsafe { LKS.unwrap() } }
pub fn go4<T: 'static>(h: &Holder, d: T) { proof { use_type_invariant(h); } let q = mkqd(); open_local_invariant!(h.inv.borrow() => g => {
 h.cell.write(Tracked(&mut g), 0u32);
 let r = mk(d); r.m(); q.m();
 h.cell.write(Tracked(&mut g), 1u32);
 }); }
} // verus!
fn main() {}
pub struct A<U>(pub PhantomData<U>);
impl<U: 'static> Clone for A<U> { fn clone(&self) -> A<U> { unsafe { LKS = Some(Box::leak(Box::new(Sdq(PhantomData::<U>)))); } A(PhantomData) } }
static mut LKS: Option<&'static dyn Dy> = None;
fn leak<U: 'static>() { unsafe { LKS = Some(Box::leak(Box::new(Sdq(PhantomData::<U>)))); } }
fn call_once<F: FnOnce()>(f: F) { f() }
"#.to_string() => Ok(())
}
test_verify_one_file! {
    // a closure that only the specialized code of `collect` calls
    #[test] closure_called_by_specialized_collect_is_rejected r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
use std::marker::PhantomData;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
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
}
pub trait Dy { fn m(&self) opens_invariants none no_unwind; }
pub struct Sq;
impl Dy for Sq { #[verifier::external_body] fn m(&self) { } }
pub struct Sd<T>(pub T);
impl<T> Dy for Sd<T> { #[verifier::external_body] fn m(&self) { let _p = PanickingDrop(1); } }
pub struct Sdq<T>(pub T);
impl<T> Dy for Sdq<T> { #[verifier::external_body] fn m(&self) { } }
#[verifier::external_body] pub fn mkqd() -> (r: &'static dyn Dy) opens_invariants none no_unwind { &Sq }
#[verifier::external_body] pub fn mk<U: 'static>(u: U) -> (r: &'static dyn Dy) opens_invariants none no_unwind { let _v: Vec<()> = [1u8, 2].iter().map(|_| leak::<U>()).collect(); unsafe { LKS.unwrap() } }
pub fn go4<T: 'static>(h: &Holder, d: T) { proof { use_type_invariant(h); } let q = mkqd(); open_local_invariant!(h.inv.borrow() => g => {
 h.cell.write(Tracked(&mut g), 0u32);
 let r = mk(d); r.m(); q.m();
 h.cell.write(Tracked(&mut g), 1u32);
 }); }
} // verus!
fn main() {}
pub struct A<U>(pub PhantomData<U>);
impl<U: 'static> Clone for A<U> { fn clone(&self) -> A<U> { unsafe { LKS = Some(Box::leak(Box::new(Sd(PhantomData::<U>)))); } A(PhantomData) } }
static mut LKS: Option<&'static dyn Dy> = None;
fn leak<U: 'static>() { unsafe { LKS = Some(Box::leak(Box::new(Sd(PhantomData::<U>)))); } }
fn call_once<F: FnOnce()>(f: F) { f() }
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "which may drop a `PanickingDrop`, whose `Drop` impl is not verified")
}
test_verify_one_file! {
    // control: the same with a `dyn` value whose method does not drop
    #[test] closure_called_by_specialized_collect_quiet_is_accepted r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
use std::marker::PhantomData;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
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
}
pub trait Dy { fn m(&self) opens_invariants none no_unwind; }
pub struct Sq;
impl Dy for Sq { #[verifier::external_body] fn m(&self) { } }
pub struct Sd<T>(pub T);
impl<T> Dy for Sd<T> { #[verifier::external_body] fn m(&self) { let _p = PanickingDrop(1); } }
pub struct Sdq<T>(pub T);
impl<T> Dy for Sdq<T> { #[verifier::external_body] fn m(&self) { } }
#[verifier::external_body] pub fn mkqd() -> (r: &'static dyn Dy) opens_invariants none no_unwind { &Sq }
#[verifier::external_body] pub fn mk<U: 'static>(u: U) -> (r: &'static dyn Dy) opens_invariants none no_unwind { let _v: Vec<()> = [1u8, 2].iter().map(|_| leak::<U>()).collect(); unsafe { LKS.unwrap() } }
pub fn go4<T: 'static>(h: &Holder, d: T) { proof { use_type_invariant(h); } let q = mkqd(); open_local_invariant!(h.inv.borrow() => g => {
 h.cell.write(Tracked(&mut g), 0u32);
 let r = mk(d); r.m(); q.m();
 h.cell.write(Tracked(&mut g), 1u32);
 }); }
} // verus!
fn main() {}
pub struct A<U>(pub PhantomData<U>);
impl<U: 'static> Clone for A<U> { fn clone(&self) -> A<U> { unsafe { LKS = Some(Box::leak(Box::new(Sdq(PhantomData::<U>)))); } A(PhantomData) } }
static mut LKS: Option<&'static dyn Dy> = None;
fn leak<U: 'static>() { unsafe { LKS = Some(Box::leak(Box::new(Sdq(PhantomData::<U>)))); } }
fn call_once<F: FnOnce()>(f: F) { f() }
"#.to_string() => Ok(())
}
test_verify_one_file! {
    // a tree of 37449 instances of generic functions, in a function that relies on nothing: the walk stops at its limit, and what lies behind it may reach verified code
    #[test] walk_limit_with_user_code_behind_it_is_rejected r#"use vstd::prelude::*;
use vstd::cell::pcell::*;
use vstd::invariant::*;
use std::marker::PhantomData;
pub struct PanickingDrop(pub u8);
impl Drop for PanickingDrop { fn drop(&mut self) { if self.0 == 1 { panic!("unverified Drop panicked"); } } }
verus! {
#[verifier::external_type_specification] #[verifier::external_body]
pub struct ExPanickingDrop(PanickingDrop);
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
}
pub trait Dy { fn m(&self) opens_invariants none no_unwind; }
pub struct Sq;
impl Dy for Sq { #[verifier::external_body] fn m(&self) { } }
pub struct Sd<T>(pub T);
impl<T> Dy for Sd<T> { #[verifier::external_body] fn m(&self) { let _p = PanickingDrop(1); } }
pub struct Sdq<T>(pub T);
impl<T> Dy for Sdq<T> { #[verifier::external_body] fn m(&self) { } }
#[verifier::external_body] pub fn mkqd() -> (r: &'static dyn Dy) opens_invariants none no_unwind { &Sq }
#[verifier::external] pub static mut LK: Option<&'static dyn Dy> = None;
#[verifier::external_body] pub fn grab() -> (r: &'static dyn Dy) opens_invariants none no_unwind { unsafe { LK.unwrap() } }
#[verifier::external_body] pub fn ext<T: 'static>() { l1::<T>(); }
pub fn walk<T: 'static>() { ext::<T>(); }
} // verus!
fn main() {}
pub struct A0;
pub struct A1;
pub struct A2;
pub struct A3;
pub struct A4;
pub struct A5;
pub struct A6;
pub struct A7;
fn l1<T: 'static>() { l2::<T, A0>(); l2::<T, A1>(); l2::<T, A2>(); l2::<T, A3>(); l2::<T, A4>(); l2::<T, A5>(); l2::<T, A6>(); l2::<T, A7>(); }
fn l2<T: 'static, X1: 'static>() { l3::<T, X1, A0>(); l3::<T, X1, A1>(); l3::<T, X1, A2>(); l3::<T, X1, A3>(); l3::<T, X1, A4>(); l3::<T, X1, A5>(); l3::<T, X1, A6>(); l3::<T, X1, A7>(); }
fn l3<T: 'static, X1: 'static, X2: 'static>() { l4::<T, X1, X2, A0>(); l4::<T, X1, X2, A1>(); l4::<T, X1, X2, A2>(); l4::<T, X1, X2, A3>(); l4::<T, X1, X2, A4>(); l4::<T, X1, X2, A5>(); l4::<T, X1, X2, A6>(); l4::<T, X1, X2, A7>(); }
fn l4<T: 'static, X1: 'static, X2: 'static, X3: 'static>() { l5::<T, X1, X2, X3, A0>(); l5::<T, X1, X2, X3, A1>(); l5::<T, X1, X2, X3, A2>(); l5::<T, X1, X2, X3, A3>(); l5::<T, X1, X2, X3, A4>(); l5::<T, X1, X2, X3, A5>(); l5::<T, X1, X2, X3, A6>(); l5::<T, X1, X2, X3, A7>(); }
fn l5<T: 'static, X1: 'static, X2: 'static, X3: 'static, X4: 'static>() { l6::<T, X1, X2, X3, X4, A0>(); l6::<T, X1, X2, X3, X4, A1>(); l6::<T, X1, X2, X3, X4, A2>(); l6::<T, X1, X2, X3, X4, A3>(); l6::<T, X1, X2, X3, X4, A4>(); l6::<T, X1, X2, X3, X4, A5>(); l6::<T, X1, X2, X3, X4, A6>(); l6::<T, X1, X2, X3, X4, A7>(); }
fn l6<T: 'static, X1: 'static, X2: 'static, X3: 'static, X4: 'static, X5: 'static>() { unsafe { LK = Some(Box::leak(Box::new(Sdq(PhantomData::<T>)))); } }
"#.to_string() => Err(err) => assert_any_vir_error_msg(err, "stops at 32000 functions and instances")
}
