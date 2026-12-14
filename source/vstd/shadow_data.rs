//! Shadow data of compound values: currently relates the shadow data of `x` and `Tracked(x)`, 
//! as well as the shadow data of tuples and their projections.

use super::prelude::*;

verus! {

/// The shadow data of `Tracked(x)`, given the shadow data of `x`.
pub uninterp spec fn tracked_shadow<T>(s: ShadowData<T>) -> ShadowData<Tracked<T>>;

/// The shadow data of `t@`, given the shadow data of `t`.
pub uninterp spec fn untracked_shadow<T>(s: ShadowData<Tracked<T>>) -> ShadowData<T>;

/// The shadow data of `(a, b)`, given the shadow data of `a` and of `b`.
pub uninterp spec fn pair_shadow<A, B>(a: ShadowData<A>, b: ShadowData<B>) -> ShadowData<(A, B)>;

/// The shadow data of `p.0`, given the shadow data of `p`.
pub uninterp spec fn pair_shadow_0<A, B>(s: ShadowData<(A, B)>) -> ShadowData<A>;

/// The shadow data of `p.1`, given the shadow data of `p`.
pub uninterp spec fn pair_shadow_1<A, B>(s: ShadowData<(A, B)>) -> ShadowData<B>;

/// Unwrapping `Tracked(x)` gives back `x`'s shadow data.
pub broadcast axiom fn axiom_untracked_shadow<T>(s: ShadowData<T>)
    ensures
        #[trigger] untracked_shadow(tracked_shadow(s)) == s,
;

/// The first component of `(a, b)` has `a`'s shadow data.
pub broadcast axiom fn axiom_pair_shadow_0<A, B>(a: ShadowData<A>, b: ShadowData<B>)
    ensures
        #[trigger] pair_shadow_0(pair_shadow(a, b)) == a,
;

/// The second component of `(a, b)` has `b`'s shadow data.
pub broadcast axiom fn axiom_pair_shadow_1<A, B>(a: ShadowData<A>, b: ShadowData<B>)
    ensures
        #[trigger] pair_shadow_1(pair_shadow(a, b)) == b,
;

pub broadcast group group_shadow_data_axioms {
    axiom_untracked_shadow,
    axiom_pair_shadow_0,
    axiom_pair_shadow_1,
}

/// Wraps `x` in `Tracked`, keeping its shadow data.
#[verifier::shadow_data]
#[verifier::external_body]
pub const fn tracked_with_shadow<T>(x: T) -> (t: Tracked<T>)
    ensures
        t@ == x,
        shadow_data(t) == tracked_shadow(shadow_data(x)),
{
    core::mem::forget(x);
    Tracked::assume_new()
}

/// Unwraps `t`, keeping its shadow data.
#[verifier::shadow_data]
#[verifier::external_body]
pub proof fn untracked_with_shadow<T>(tracked t: Tracked<T>) -> (tracked x: T)
    ensures
        x == t@,
        shadow_data(x) == untracked_shadow(shadow_data(t)),
{
    t.get()
}

/// Builds the pair `(a, b)`, keeping the shadow data of `a` and `b`.
#[verifier::shadow_data]
#[verifier::external_body]
pub const fn pair_with_shadow<A, B>(a: A, b: B) -> (p: (A, B))
    ensures
        p == (a, b),
        shadow_data(p) == pair_shadow(shadow_data(a), shadow_data(b)),
{
    (a, b)
}

/// Gets `p.0`, keeping its shadow data.
#[verifier::shadow_data]
#[verifier::external_body]
pub fn pair_0_with_shadow<A, B: Copy>(p: (A, B)) -> (a: A)
    ensures
        a == p.0,
        shadow_data(a) == pair_shadow_0(shadow_data(p)),
{
    p.0
}

/// Gets `p.1`, keeping its shadow data.
#[verifier::shadow_data]
#[verifier::external_body]
pub fn pair_1_with_shadow<A: Copy, B>(p: (A, B)) -> (b: B)
    ensures
        b == p.1,
        shadow_data(b) == pair_shadow_1(shadow_data(p)),
{
    p.1
}

} // verus!
