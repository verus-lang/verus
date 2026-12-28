use vstd::prelude::*;
use vstd::invariant::*;

verus! {

fn ghost_in_return_type(x: u64) -> (out: (u64, Tracked<int>))
    recommends
        x > 0,
    ensures
        out.0 == x,
{
    (x, Tracked(0))
}

fn ghost_in_pattern() {
    let (v, Tracked(t)) = ghost_in_return_type(1);
    let Tracked(u) = Tracked(t);
}

fn opens_invariant(Tracked(inv): Tracked<&AtomicInvariant<(), u64, ()>>) {
    open_atomic_invariant!(inv => x => {
        proof {
            assert(x == x);
        }
    });
}

fn opens_invariant_one_line(Tracked(inv): Tracked<&LocalInvariant<(), u64, ()>>) -> u64 {
    let r = open_local_invariant!(inv => x => { x });
    r
}

fn other_clauses(x: u64) -> (y: u64)
    returns
        x,
    opens_invariants
        none
    no_unwind
{
    x
}

spec fn tracked_pattern_in_spec(t: Tracked<int>) -> int {
    let Tracked(x) = t;
    x
}

fn atomic_spec(x: u64) -> (y: u64)
    atomically (au) {
        (old: u64) -> (new: u64),
        requires
            old == x,
        ensures
            new == old,
        outer_mask any,
        inner_mask none,
    },
{
    x
}

} // verus!
