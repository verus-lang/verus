use vstd::prelude::*;

verus! {

fn closure_contract(k: u64) -> u64
    requires
        k < 100,
{
    let f = move |x: u64, t: Tracked<int>| -> (out: u64)
        requires
            x < 100,
        ensures
            out == x + k,
    {
        let y = x + k;
        proof {
            assert(y == x + k);
        }
        y
    };
    f(1, Tracked(0))
}

fn call_with_atomic_update(v: u64) -> u64
    atomically (au) {
        (old: u64) -> (new: u64),
        requires
            old == v,
        ensures
            new == old,
    },
{
    v
}

fn atomically_loop(v: u64) -> u64 {
    let r = call_with_atomic_update(v)
        atomically loop |update|
        invariant
            v == v,
    {
        assert(v == v);
        break;
    };
    r
}

} // verus!
