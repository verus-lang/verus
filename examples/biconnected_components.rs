//! Verified computation of the 2-edge-connected ("bridge-connected") components of an
//! undirected multigraph.
//!
//! The implementation is Tarjan's lowpoint DFS (the bridge-finding variant of the
//! Hopcroft–Tarjan algorithm described at
//! https://en.wikipedia.org/wiki/Biconnected_component): a DFS computes, for every vertex
//! `v`, its discovery index `disc[v]` and its lowpoint `low[v]`, the smallest discovery
//! index reachable from the DFS subtree of `v` through a single edge other than the tree
//! edge into `v`. The tree edge into `v` is a bridge exactly when `low[v] == disc[v]`, in
//! which case `v` is the topmost vertex ("head") of its component. Every other vertex
//! belongs to the same component as its DFS parent.
//!
//! Here "biconnected" means 2-edge-connected: the subgraph induced by the vertex set stays
//! connected after deleting any single edge. Unlike vertex-biconnected components, these
//! components partition the vertices, so every vertex appears in exactly one of them.
//! Parallel edges are distinct edges (two parallel edges make their endpoints
//! 2-edge-connected), and self-loops are allowed.
use vstd::prelude::*;
use vstd::set_lib::*;

verus! {

global size_of usize == 8;

// =====================================================================================
// Specification
// =====================================================================================

/// Edge number `k` of `edges` joins `a` and `b` (in either orientation).
pub open spec fn edge_joins(edges: Seq<(u64, u64)>, k: int, a: u64, b: u64) -> bool {
    &&& 0 <= k < edges.len()
    &&& ((edges[k].0 == a && edges[k].1 == b) || (edges[k].0 == b && edges[k].1 == a))
}

/// `a` and `b` are joined by some edge whose index is not `skip`.
pub open spec fn step(edges: Seq<(u64, u64)>, skip: int, a: u64, b: u64) -> bool {
    exists|k: int| k != skip && #[trigger] edge_joins(edges, k, a, b)
}

/// `p` is a walk in the subgraph induced by `s`, after deleting edge number `skip`.
pub open spec fn is_walk(edges: Seq<(u64, u64)>, s: Set<u64>, skip: int, p: Seq<u64>) -> bool {
    &&& p.len() > 0
    &&& forall|i: int| 0 <= i < p.len() ==> s.contains(#[trigger] p[i])
    &&& forall|i: int| 0 <= i < p.len() - 1 ==> step(edges, skip, #[trigger] p[i], p[i + 1])
}

/// `u` and `v` are connected in the subgraph induced by `s`, after deleting edge `skip`.
pub open spec fn connected_avoiding(
    edges: Seq<(u64, u64)>,
    s: Set<u64>,
    skip: int,
    u: u64,
    v: u64,
) -> bool {
    exists|p: Seq<u64>| #[trigger] is_walk(edges, s, skip, p) && p[0] == u && p.last() == v
}

/// `v` occurs somewhere in `out`.
pub open spec fn occurs(out: Seq<Vec<u64>>, v: u64) -> bool {
    exists|i: int, j: int| 0 <= i < out.len() && 0 <= j < out[i].len() && #[trigger] out[i][j] == v
}

/// The subgraph induced by `s` is connected, and stays connected after deleting any single
/// edge (any `skip` that is not a valid edge index deletes nothing).
pub open spec fn biconnected(edges: Seq<(u64, u64)>, s: Set<u64>) -> bool {
    forall|skip: int, u: u64, v: u64|
        s.contains(u) && s.contains(v) ==> #[trigger] connected_avoiding(edges, s, skip, u, v)
}

// =====================================================================================
// Basic facts about walks
// =====================================================================================

proof fn lemma_step_sym(e: Seq<(u64, u64)>, skip: int, a: u64, b: u64)
    requires
        step(e, skip, a, b),
    ensures
        step(e, skip, b, a),
{
    let k = choose|k: int| k != skip && #[trigger] edge_joins(e, k, a, b);
    assert(edge_joins(e, k, b, a));
}

proof fn lemma_ca_refl(e: Seq<(u64, u64)>, s: Set<u64>, skip: int, u: u64)
    requires
        s.contains(u),
    ensures
        connected_avoiding(e, s, skip, u, u),
{
    let p = seq![u];
    assert(p[0] == u);
    assert(is_walk(e, s, skip, p));
    assert(p.last() == u);
}

proof fn lemma_ca_prepend(e: Seq<(u64, u64)>, s: Set<u64>, skip: int, u: u64, v: u64, w: u64)
    requires
        s.contains(u),
        step(e, skip, u, v),
        connected_avoiding(e, s, skip, v, w),
    ensures
        connected_avoiding(e, s, skip, u, w),
{
    let p = choose|p: Seq<u64>| #[trigger] is_walk(e, s, skip, p) && p[0] == v && p.last() == w;
    let q = seq![u] + p;
    assert forall|i: int| 0 <= i < q.len() implies s.contains(#[trigger] q[i]) by {
        if i > 0 {
            assert(q[i] == p[i - 1]);
        }
    }
    assert forall|i: int| 0 <= i < q.len() - 1 implies step(e, skip, #[trigger] q[i], q[i + 1]) by {
        if i > 0 {
            assert(q[i] == p[i - 1]);
            assert(q[i + 1] == p[i]);
        }
    }
    assert(is_walk(e, s, skip, q));
    assert(q.last() == w);
}

proof fn lemma_ca_sym(e: Seq<(u64, u64)>, s: Set<u64>, skip: int, u: u64, v: u64)
    requires
        connected_avoiding(e, s, skip, u, v),
    ensures
        connected_avoiding(e, s, skip, v, u),
{
    let p = choose|p: Seq<u64>| #[trigger] is_walk(e, s, skip, p) && p[0] == u && p.last() == v;
    let q = Seq::new(p.len(), |i: int| p[p.len() - 1 - i]);
    assert forall|i: int| 0 <= i < q.len() implies s.contains(#[trigger] q[i]) by {
        assert(q[i] == p[p.len() - 1 - i]);
    }
    assert forall|i: int| 0 <= i < q.len() - 1 implies step(e, skip, #[trigger] q[i], q[i + 1]) by {
        let j = p.len() - 2 - i;
        assert(q[i] == p[j + 1]);
        assert(q[i + 1] == p[j]);
        assert(step(e, skip, p[j], p[j + 1]));
        lemma_step_sym(e, skip, p[j], p[j + 1]);
    }
    assert(is_walk(e, s, skip, q));
    assert(q[0] == v);
    assert(q.last() == u);
}

proof fn lemma_ca_trans(e: Seq<(u64, u64)>, s: Set<u64>, skip: int, u: u64, v: u64, w: u64)
    requires
        connected_avoiding(e, s, skip, u, v),
        connected_avoiding(e, s, skip, v, w),
    ensures
        connected_avoiding(e, s, skip, u, w),
{
    let p = choose|p: Seq<u64>| #[trigger] is_walk(e, s, skip, p) && p[0] == u && p.last() == v;
    let q = choose|q: Seq<u64>| #[trigger] is_walk(e, s, skip, q) && q[0] == v && q.last() == w;
    let r = p + q.drop_first();
    assert forall|i: int| 0 <= i < r.len() implies s.contains(#[trigger] r[i]) by {
        if i >= p.len() {
            assert(r[i] == q[i - p.len() + 1]);
        } else {
            assert(r[i] == p[i]);
        }
    }
    assert forall|i: int| 0 <= i < r.len() - 1 implies step(e, skip, #[trigger] r[i], r[i + 1]) by {
        if i >= p.len() {
            assert(r[i] == q[i - p.len() + 1]);
            assert(r[i + 1] == q[i - p.len() + 2]);
        } else if i == p.len() - 1 {
            assert(r[i] == q[0]);
            assert(r[i + 1] == q[1]);
        } else {
            assert(r[i] == p[i]);
            assert(r[i + 1] == p[i + 1]);
        }
    }
    assert(is_walk(e, s, skip, r));
    if q.len() == 1 {
        assert(r =~= p);
    } else {
        assert(r.last() == q.last());
    }
}

// =====================================================================================
// DFS state and its invariants
// =====================================================================================

/// Edge `k` joins vertices `a` and `b` (vertices as `int`s).
pub open spec fn ej(e: Seq<(u64, u64)>, k: int, a: int, b: int) -> bool {
    &&& 0 <= k < e.len()
    &&& ((e[k].0 as int == a && e[k].1 as int == b) || (e[k].0 as int == b && e[k].1 as int
        == a))
}

pub open spec fn edges_ok(e: Seq<(u64, u64)>, n: int) -> bool {
    &&& e.len() <= usize::MAX
    &&& forall|k: int| 0 <= k < e.len() ==> (#[trigger] e[k].0 as int) < n && (e[k].1 as int) < n
}

/// `adj[u]` lists `(neighbor, edge index)` for every edge at `u`.
#[verifier::opaque]
pub open spec fn adj_ok(adj: Seq<Vec<(usize, usize)>>, e: Seq<(u64, u64)>, n: int) -> bool {
    &&& adj.len() == n
    &&& forall|u: int, j: int|
        0 <= u < n && 0 <= j < adj[u].len() ==> (#[trigger] adj[u][j]).0 < n && ej(
            e,
            adj[u][j].1 as int,
            u,
            adj[u][j].0 as int,
        )
    &&& forall|k: int, a: int, b: int|
        #[trigger] ej(e, k, a, b) ==> exists|j: int|
            0 <= j < adj[a].len() && adj[a][j] == (b as usize, k as usize)
}

pub struct St {
    pub visited: Vec<bool>,
    pub finished: Vec<bool>,
    pub disc: Vec<usize>,
    pub fin: Vec<usize>,
    pub low: Vec<usize>,
    /// Index of the tree edge into the vertex (`usize::MAX` for DFS roots).
    pub pe: Vec<usize>,
    pub par: Vec<usize>,
    /// Vertices in discovery order.
    pub order: Vec<usize>,
    pub counter: usize,
    pub vis: Ghost<Set<int>>,
}

impl St {
    pub open spec fn vd(&self, x: int) -> bool {
        self.visited@[x]
    }

    pub open spec fn fd(&self, x: int) -> bool {
        self.finished@[x]
    }

    pub open spec fn d(&self, x: int) -> int {
        self.disc@[x] as int
    }

    pub open spec fn f(&self, x: int) -> int {
        self.fin@[x] as int
    }

    pub open spec fn lo(&self, x: int) -> int {
        self.low@[x] as int
    }

    pub open spec fn pe(&self, x: int) -> int {
        self.pe@[x] as int
    }

    pub open spec fn par(&self, x: int) -> int {
        self.par@[x] as int
    }

    /// `a` is in the DFS subtree of `x` (discovered while `x` was active).
    pub open spec fn sub(&self, x: int, a: int) -> bool {
        0 <= a < self.disc@.len() && self.vd(a) && self.d(x) <= self.d(a) < self.f(x)
    }
}

#[verifier::opaque]
pub open spec fn inv_basic(st: St, n: int) -> bool {
    &&& st.visited@.len() == n
    &&& st.finished@.len() == n
    &&& st.disc@.len() == n
    &&& st.fin@.len() == n
    &&& st.low@.len() == n
    &&& st.pe@.len() == n
    &&& st.par@.len() == n
    &&& st.counter <= n
    &&& st.vis@.len() == st.counter
    &&& forall|x: int| #[trigger] st.vis@.contains(x) <==> (0 <= x < n && st.vd(x))
    &&& st.order@.len() == st.counter
    &&& forall|t: int|
        0 <= t < st.counter ==> (#[trigger] st.order@[t] as int) < n && st.vd(
            st.order@[t] as int,
        ) && st.d(st.order@[t] as int) == t
    &&& forall|x: int|
        0 <= x < n && #[trigger] st.vd(x) ==> st.d(x) < st.counter && st.order@[st.d(x)] as int
            == x
    &&& forall|x: int|
        0 <= x < n && #[trigger] st.fd(x) ==> st.vd(x) && st.d(x) < st.f(x) <= st.counter
}

/// `stk` is the DFS stack: exactly the active (visited, unfinished) vertices.
#[verifier::opaque]
pub open spec fn inv_stack(st: St, n: int, stk: Seq<usize>) -> bool {
    &&& forall|i: int|
        0 <= i < stk.len() ==> (#[trigger] stk[i] as int) < n && st.vd(stk[i] as int) && !st.fd(
            stk[i] as int,
        )
    &&& forall|i: int, j: int|
        0 <= i < j < stk.len() ==> st.d(#[trigger] stk[i] as int) < st.d(#[trigger] stk[j] as int)
    &&& forall|x: int|
        0 <= x < n && #[trigger] st.vd(x) && !st.fd(x) ==> exists|i: int|
            0 <= i < stk.len() && stk[i] as int == x
}

/// Finished intervals never contain an active vertex.
#[verifier::opaque]
pub open spec fn inv_fa(st: St, n: int) -> bool {
    forall|w: int, a: int|
        #![trigger st.fd(w), st.vd(a)]
        0 <= w < n && 0 <= a < n && st.fd(w) && st.vd(a) && !st.fd(a) ==> st.f(w) <= st.d(a)
            || st.d(a) < st.d(w)
}

/// Finished intervals are laminar.
#[verifier::opaque]
pub open spec fn inv_lam(st: St, n: int) -> bool {
    forall|x: int, y: int|
        #![trigger st.fd(x), st.fd(y)]
        0 <= x < n && 0 <= y < n && st.fd(x) && st.fd(y) && st.d(x) < st.d(y) < st.f(x) ==> st.f(
            y,
        ) <= st.f(x)
}

/// All neighbors of a finished vertex were discovered before it finished.
#[verifier::opaque]
pub open spec fn inv_edges(st: St, e: Seq<(u64, u64)>, n: int) -> bool {
    forall|a: int, k: int, b: int|
        0 <= a < n && st.fd(a) && #[trigger] ej(e, k, a, b) ==> 0 <= b < n && st.vd(b) && st.d(b)
            < st.f(a)
}

/// Every vertex discovered in the discovery-index range `(lo, d(x))` finished before `x` was
/// discovered.
#[verifier::opaque]
pub open spec fn before_done(st: St, n: int, lo: int, x: int) -> bool {
    forall|y: int|
        0 <= y < n && st.vd(y) && lo < #[trigger] st.d(y) < st.d(x) ==> st.fd(y) && st.f(y)
            <= st.d(x)
}

pub open spec fn par_ok(st: St, e: Seq<(u64, u64)>, n: int, x: int) -> bool {
    if st.pe(x) < e.len() {
        &&& 0 <= st.par(x) < n
        &&& st.vd(st.par(x))
        &&& ej(e, st.pe(x), st.par(x), x)
        &&& st.d(st.par(x)) < st.d(x)
        &&& before_done(st, n, st.d(st.par(x)), x)
    } else {
        before_done(st, n, -1, x)
    }
}

#[verifier::opaque]
pub open spec fn inv_par(st: St, e: Seq<(u64, u64)>, n: int) -> bool {
    forall|x: int| 0 <= x < n && #[trigger] st.vd(x) ==> par_ok(st, e, n, x)
}

pub open spec fn low_lb(st: St, e: Seq<(u64, u64)>, n: int, x: int) -> bool {
    forall|k: int, a: int, b: int|
        k != st.pe(x) && #[trigger] ej(e, k, a, b) && st.sub(x, a) ==> 0 <= b < n && st.vd(b)
            && st.lo(x) <= st.d(b)
}

pub open spec fn low_wit(st: St, e: Seq<(u64, u64)>, n: int, x: int) -> bool {
    st.lo(x) == st.d(x) || exists|k: int, a: int, b: int|
        k != st.pe(x) && #[trigger] ej(e, k, a, b) && st.sub(x, a) && 0 <= b < n && st.vd(b)
            && st.d(b) == st.lo(x)
}

pub open spec fn low_ok(st: St, e: Seq<(u64, u64)>, n: int, x: int) -> bool {
    &&& st.lo(x) <= st.d(x)
    &&& low_lb(st, e, n, x)
    &&& low_wit(st, e, n, x)
}

#[verifier::opaque]
pub open spec fn inv_low(st: St, e: Seq<(u64, u64)>, n: int) -> bool {
    forall|x: int| 0 <= x < n && #[trigger] st.fd(x) ==> low_ok(st, e, n, x)
}

pub open spec fn st_lens(st: St, n: int) -> bool {
    &&& n <= usize::MAX
    &&& st.visited@.len() == n
    &&& st.finished@.len() == n
    &&& st.disc@.len() == n
    &&& st.fin@.len() == n
    &&& st.low@.len() == n
    &&& st.pe@.len() == n
    &&& st.par@.len() == n
    &&& st.counter <= n
    &&& st.order@.len() == st.counter
}

pub open spec fn inv(st: St, e: Seq<(u64, u64)>, n: int, stk: Seq<usize>) -> bool {
    &&& st_lens(st, n)
    &&& inv_basic(st, n)
    &&& inv_stack(st, n, stk)
    &&& inv_fa(st, n)
    &&& inv_lam(st, n)
    &&& inv_edges(st, e, n)
    &&& inv_par(st, e, n)
    &&& inv_low(st, e, n)
}

/// `s` extends `o`: discovered/finished vertices keep their data.
#[verifier::opaque]
pub open spec fn frame(o: St, s: St, n: int) -> bool {
    &&& o.counter <= s.counter
    &&& forall|x: int|
        0 <= x < n && #[trigger] o.vd(x) ==> s.vd(x) && s.d(x) == o.d(x) && s.pe(x) == o.pe(x)
            && s.par(x) == o.par(x)
    &&& forall|x: int|
        0 <= x < n && #[trigger] o.fd(x) ==> s.fd(x) && s.f(x) == o.f(x) && s.lo(x) == o.lo(x)
    &&& forall|x: int| 0 <= x < n && #[trigger] s.vd(x) && !o.vd(x) ==> s.d(x) >= o.counter
}

/// Facts about `lowv` while scanning `adj[v][..j]`.
#[verifier::opaque]
pub open spec fn lp(
    st: St,
    e: Seq<(u64, u64)>,
    n: int,
    adj: Seq<Vec<(usize, usize)>>,
    v: int,
    j: int,
    lowv: int,
) -> bool {
    &&& lowv <= st.d(v)
    &&& forall|jj: int|
        0 <= jj < j ==> (#[trigger] adj[v][jj]).0 < n && st.vd(adj[v][jj].0 as int)
    &&& forall|jj: int|
        0 <= jj < j && (#[trigger] adj[v][jj]).1 as int != st.pe(v) ==> lowv <= st.d(
            adj[v][jj].0 as int,
        )
    &&& forall|k: int, a: int, b: int|
        k != st.pe(v) && #[trigger] ej(e, k, a, b) && 0 <= a < n && st.vd(a) && st.d(v) < st.d(a)
            ==> 0 <= b < n && st.vd(b) && lowv <= st.d(b)
    &&& lowv == st.d(v) || exists|k: int, a: int, b: int|
        k != st.pe(v) && #[trigger] ej(e, k, a, b) && 0 <= a < n && st.vd(a) && st.d(v) <= st.d(
            a,
        ) && 0 <= b < n && st.vd(b) && st.d(b) == lowv
}

proof fn lemma_ej_unique(e: Seq<(u64, u64)>, k: int, a: int, b: int, c: int, d: int)
    requires
        ej(e, k, a, b),
        ej(e, k, c, d),
    ensures
        (a == c && b == d) || (a == d && b == c),
{
}

proof fn lemma_disc_inj(st: St, n: int, x: int, y: int)
    requires
        inv_basic(st, n),
        0 <= x < n,
        0 <= y < n,
        st.vd(x),
        st.vd(y),
        st.d(x) == st.d(y),
    ensures
        x == y,
{
    reveal(inv_basic);
}

proof fn lemma_frame_trans(a: St, b: St, c: St, n: int)
    requires
        frame(a, b, n),
        frame(b, c, n),
    ensures
        frame(a, c, n),
{
    reveal(frame);
    assert forall|x: int| 0 <= x < n && #[trigger] c.vd(x) && !a.vd(x) implies c.d(x)
        >= a.counter by {
        if b.vd(x) {
        } else {
        }
    }
}

proof fn lemma_adj(adj: Seq<Vec<(usize, usize)>>, e: Seq<(u64, u64)>, n: int, u: int, j: int)
    requires
        adj_ok(adj, e, n),
        0 <= u < n,
        0 <= j < adj[u].len(),
    ensures
        adj.len() == n,
        adj[u][j].0 < n,
        ej(e, adj[u][j].1 as int, u, adj[u][j].0 as int),
{
    reveal(adj_ok);
    assert(adj[u][j].0 < n);
}

proof fn lemma_adj_complete(adj: Seq<Vec<(usize, usize)>>, e: Seq<(u64, u64)>, n: int, k: int, a: int, b: int) -> (j: int)
    requires
        adj_ok(adj, e, n),
        ej(e, k, a, b),
    ensures
        0 <= j < adj[a].len(),
        adj[a][j] == (b as usize, k as usize),
{
    reveal(adj_ok);
    choose|j: int| 0 <= j < adj[a].len() && adj[a][j] == (b as usize, k as usize)
}

/// The vertex on top of the stack is active.
proof fn lemma_top(st: St, n: int, stk: Seq<usize>, v: int)
    requires
        inv_stack(st, n, stk.push(v as usize)),
        0 <= v <= usize::MAX,
    ensures
        0 <= v < n,
        st.vd(v),
        !st.fd(v),
{
    reveal(inv_stack);
    let stk2 = stk.push(v as usize);
    assert(stk2[stk.len() as int] as int == v);
}

// =====================================================================================
// DFS step lemmas: discovering a vertex
// =====================================================================================

pub open spec fn disc_step(st0: St, st1: St, n: int, v: int, pv: int, pedge: int) -> bool {
    &&& st_lens(st0, n)
    &&& 0 <= v < n
    &&& !st0.vd(v)
    &&& st0.counter < n
    &&& 0 <= pedge <= usize::MAX
    &&& 0 <= pv < n
    &&& st1.visited@ == st0.visited@.update(v, true)
    &&& st1.finished@ == st0.finished@
    &&& st1.disc@ == st0.disc@.update(v, st0.counter)
    &&& st1.fin@ == st0.fin@
    &&& st1.low@ == st0.low@
    &&& st1.pe@ == st0.pe@.update(v, pedge as usize)
    &&& st1.par@ == st0.par@.update(v, pv as usize)
    &&& st1.order@ == st0.order@.push(v as usize)
    &&& st1.counter == st0.counter + 1
    &&& st1.vis@ == st0.vis@.insert(v)
}

proof fn lemma_disc_basic(st0: St, st1: St, n: int, v: int, pv: int, pedge: int)
    requires
        inv_basic(st0, n),
        disc_step(st0, st1, n, v, pv, pedge),
    ensures
        inv_basic(st1, n),
{
    reveal(inv_basic);
    let c0 = st0.counter as int;
    assert(!st0.vis@.contains(v));
    assert forall|t: int| 0 <= t < st1.counter implies (#[trigger] st1.order@[t] as int) < n
        && st1.vd(st1.order@[t] as int) && st1.d(st1.order@[t] as int) == t by {
        if t < c0 {
            assert(st1.order@[t] == st0.order@[t]);
            assert(st0.order@[t] as int != v);
        }
    }
    assert forall|x: int| 0 <= x < n && #[trigger] st1.vd(x) implies st1.d(x) < st1.counter
        && st1.order@[st1.d(x)] as int == x by {
        if x != v {
            assert(st0.vd(x));
        }
    }
    assert forall|x: int| 0 <= x < n && #[trigger] st1.fd(x) implies st1.vd(x) && st1.d(x)
        < st1.f(x) <= st1.counter by {
        assert(st0.fd(x));
    }
    assert forall|x: int| #[trigger] st1.vis@.contains(x) <==> (0 <= x < n && st1.vd(x)) by {
        assert(st0.vis@.contains(x) <==> (0 <= x < n && st0.vd(x)));
    }
}

proof fn lemma_disc_stack(st0: St, st1: St, n: int, v: int, pv: int, pedge: int, stk: Seq<usize>)
    requires
        inv_basic(st0, n),
        inv_stack(st0, n, stk),
        disc_step(st0, st1, n, v, pv, pedge),
    ensures
        inv_stack(st1, n, stk.push(v as usize)),
{
    reveal(inv_basic);
    reveal(inv_stack);
    let stk2 = stk.push(v as usize);
    assert forall|i: int| 0 <= i < stk2.len() implies (#[trigger] stk2[i] as int) < n && st1.vd(
        stk2[i] as int,
    ) && !st1.fd(stk2[i] as int) by {
        if i < stk.len() {
            assert(stk2[i] == stk[i]);
        } else {
            assert(stk2[i] as int == v);
            assert(!st0.fd(v));
        }
    }
    assert forall|i: int, j: int| 0 <= i < j < stk2.len() implies st1.d(
        #[trigger] stk2[i] as int,
    ) < st1.d(#[trigger] stk2[j] as int) by {
        assert(stk2[i] == stk[i]);
        assert(st0.vd(stk[i] as int));
        assert(stk[i] as int != v);
        if j < stk.len() {
            assert(stk2[j] == stk[j]);
            assert(st0.vd(stk[j] as int));
            assert(stk[j] as int != v);
        }
    }
    assert forall|x: int| 0 <= x < n && #[trigger] st1.vd(x) && !st1.fd(x) implies exists|i: int|
        0 <= i < stk2.len() && stk2[i] as int == x by {
        if x == v {
            assert(stk2[stk.len() as int] as int == x);
        } else {
            assert(st0.vd(x) && !st0.fd(x));
            let i = choose|i: int| 0 <= i < stk.len() && stk[i] as int == x;
            assert(stk2[i] == stk[i]);
        }
    }
}

proof fn lemma_disc_fa_lam(st0: St, st1: St, n: int, v: int, pv: int, pedge: int)
    requires
        inv_basic(st0, n),
        inv_fa(st0, n),
        inv_lam(st0, n),
        disc_step(st0, st1, n, v, pv, pedge),
    ensures
        inv_fa(st1, n),
        inv_lam(st1, n),
{
    reveal(inv_basic);
    reveal(inv_fa);
    reveal(inv_lam);
    assert forall|w: int, a: int|
        #![trigger st1.fd(w), st1.vd(a)]
        0 <= w < n && 0 <= a < n && st1.fd(w) && st1.vd(a) && !st1.fd(a) implies st1.f(w)
        <= st1.d(a) || st1.d(a) < st1.d(w) by {
        assert(st0.fd(w));
        if a != v {
            assert(st0.vd(a));
        }
    }
    assert forall|x: int, y: int|
        #![trigger st1.fd(x), st1.fd(y)]
        0 <= x < n && 0 <= y < n && st1.fd(x) && st1.fd(y) && st1.d(x) < st1.d(y) < st1.f(
            x,
        ) implies st1.f(y) <= st1.f(x) by {
        assert(st0.fd(x) && st0.fd(y));
        assert(st0.vd(x) && st0.vd(y));
    }
}

proof fn lemma_disc_edges(
    st0: St,
    st1: St,
    e: Seq<(u64, u64)>,
    n: int,
    v: int,
    pv: int,
    pedge: int,
)
    requires
        inv_basic(st0, n),
        inv_edges(st0, e, n),
        disc_step(st0, st1, n, v, pv, pedge),
    ensures
        inv_edges(st1, e, n),
{
    reveal(inv_basic);
    reveal(inv_edges);
    assert forall|a: int, k: int, b: int|
        0 <= a < n && st1.fd(a) && #[trigger] ej(e, k, a, b) implies 0 <= b < n && st1.vd(b)
        && st1.d(b) < st1.f(a) by {
        assert(st0.fd(a));
        assert(ej(e, k, a, b));
        assert(st0.vd(b));
        assert(b != v);
    }
}

proof fn lemma_disc_par(
    st0: St,
    st1: St,
    e: Seq<(u64, u64)>,
    n: int,
    v: int,
    pv: int,
    pedge: int,
    stk: Seq<usize>,
)
    requires
        inv_basic(st0, n),
        inv_stack(st0, n, stk),
        inv_par(st0, e, n),
        disc_step(st0, st1, n, v, pv, pedge),
        pedge < e.len() ==> stk.len() > 0 && pv == stk.last() as int && ej(e, pedge, pv, v),
        pedge >= e.len() ==> stk.len() == 0,
    ensures
        inv_par(st1, e, n),
{
    reveal(inv_basic);
    reveal(inv_stack);
    reveal(inv_par);
    reveal(before_done);
    let c0 = st0.counter as int;
    assert forall|x: int| 0 <= x < n && #[trigger] st1.vd(x) implies par_ok(st1, e, n, x) by {
        if x == v {
            if pedge < e.len() {
                let p = pv;
                assert(stk[stk.len() - 1] as int == p);
                assert(st0.vd(p));
                assert(p != v);
                assert forall|y: int|
                    0 <= y < n && st1.vd(y) && st1.d(p) < #[trigger] st1.d(y) < st1.d(
                        x,
                    ) implies st1.fd(y) && st1.f(y) <= st1.d(x) by {
                    assert(y != v);
                    assert(st0.vd(y));
                    if !st0.fd(y) {
                        let i = choose|i: int| 0 <= i < stk.len() && stk[i] as int == y;
                        if i < stk.len() - 1 {
                            assert(st0.d(stk[i] as int) < st0.d(stk[stk.len() - 1] as int));
                        }
                    }
                }
            } else {
                assert forall|y: int|
                    0 <= y < n && st1.vd(y) && -1 < #[trigger] st1.d(y) < st1.d(x) implies st1.fd(
                    y,
                ) && st1.f(y) <= st1.d(x) by {
                    assert(y != v);
                    assert(st0.vd(y));
                    if !st0.fd(y) {
                        let i = choose|i: int| 0 <= i < stk.len() && stk[i] as int == y;
                    }
                }
            }
        } else {
            assert(st0.vd(x));
            assert(par_ok(st0, e, n, x));
            if st0.pe(x) < e.len() {
                assert(st0.par(x) != v);
                assert forall|y: int|
                    0 <= y < n && st1.vd(y) && st1.d(st1.par(x)) < #[trigger] st1.d(y) < st1.d(
                        x,
                    ) implies st1.fd(y) && st1.f(y) <= st1.d(x) by {
                    if y == v {
                        assert(st0.d(x) < c0);
                    } else {
                        assert(st0.vd(y));
                        assert(st0.d(y) == st1.d(y));
                    }
                }
            } else {
                assert forall|y: int|
                    0 <= y < n && st1.vd(y) && -1 < #[trigger] st1.d(y) < st1.d(x) implies st1.fd(
                    y,
                ) && st1.f(y) <= st1.d(x) by {
                    if y == v {
                        assert(st0.d(x) < c0);
                    } else {
                        assert(st0.vd(y));
                        assert(st0.d(y) == st1.d(y));
                    }
                }
            }
        }
    }
}

proof fn lemma_disc_low(
    st0: St,
    st1: St,
    e: Seq<(u64, u64)>,
    n: int,
    v: int,
    pv: int,
    pedge: int,
)
    requires
        inv_basic(st0, n),
        inv_low(st0, e, n),
        disc_step(st0, st1, n, v, pv, pedge),
    ensures
        inv_low(st1, e, n),
{
    reveal(inv_basic);
    reveal(inv_low);
    let c0 = st0.counter as int;
    assert forall|x: int| 0 <= x < n && #[trigger] st1.fd(x) implies low_ok(st1, e, n, x) by {
        assert(st0.fd(x));
        assert(low_ok(st0, e, n, x));
        assert(st0.vd(x));
        assert(x != v);
        assert forall|k: int, a: int, b: int|
            k != st1.pe(x) && #[trigger] ej(e, k, a, b) && st1.sub(x, a) implies 0 <= b < n
            && st1.vd(b) && st1.lo(x) <= st1.d(b) by {
            if a == v {
                assert(st1.d(a) == c0);
                assert(st0.f(x) <= c0);
            } else {
                assert(st0.sub(x, a));
                assert(st0.vd(b));
                assert(b != v);
            }
        }
        if st1.lo(x) != st1.d(x) {
            let (k, a, b) = choose|k: int, a: int, b: int|
                k != st0.pe(x) && #[trigger] ej(e, k, a, b) && st0.sub(x, a) && 0 <= b < n
                    && st0.vd(b) && st0.d(b) == st0.lo(x);
            assert(a != v && b != v);
            assert(st1.sub(x, a));
        }
    }
}

proof fn lemma_discover(
    st0: St,
    st1: St,
    e: Seq<(u64, u64)>,
    n: int,
    stk: Seq<usize>,
    v: int,
    pv: int,
    pedge: int,
)
    requires
        inv(st0, e, n, stk),
        disc_step(st0, st1, n, v, pv, pedge),
        pedge < e.len() ==> stk.len() > 0 && pv == stk.last() as int && ej(e, pedge, pv, v),
        pedge >= e.len() ==> stk.len() == 0,
    ensures
        inv(st1, e, n, stk.push(v as usize)),
        frame(st0, st1, n),
{
    lemma_disc_basic(st0, st1, n, v, pv, pedge);
    lemma_disc_stack(st0, st1, n, v, pv, pedge, stk);
    lemma_disc_fa_lam(st0, st1, n, v, pv, pedge);
    lemma_disc_edges(st0, st1, e, n, v, pv, pedge);
    lemma_disc_par(st0, st1, e, n, v, pv, pedge, stk);
    lemma_disc_low(st0, st1, e, n, v, pv, pedge);
    reveal(frame);
    reveal(inv_basic);
    assert forall|x: int| 0 <= x < n && #[trigger] st0.vd(x) implies st1.vd(x) && st1.d(x)
        == st0.d(x) && st1.pe(x) == st0.pe(x) && st1.par(x) == st0.par(x) by {
        assert(x != v);
    }
}

// =====================================================================================
// DFS step lemmas: scanning the neighbors of `v`
// =====================================================================================

proof fn lemma_lp_init(st1: St, e: Seq<(u64, u64)>, n: int, adj: Seq<Vec<(usize, usize)>>, v: int)
    requires
        inv_basic(st1, n),
        0 <= v < n,
        st1.vd(v),
        st1.d(v) == st1.counter - 1,
    ensures
        lp(st1, e, n, adj, v, 0, st1.d(v)),
{
    reveal(lp);
    reveal(inv_basic);
}

proof fn lemma_lp_skip(
    st: St,
    e: Seq<(u64, u64)>,
    n: int,
    adj: Seq<Vec<(usize, usize)>>,
    v: int,
    j: int,
    lowv: int,
    stk2: Seq<usize>,
)
    requires
        inv(st, e, n, stk2),
        adj_ok(adj, e, n),
        0 <= v < n,
        st.vd(v),
        0 <= j < adj[v].len(),
        lp(st, e, n, adj, v, j, lowv),
        adj[v][j].1 as int == st.pe(v),
    ensures
        lp(st, e, n, adj, v, j + 1, lowv),
{
    lemma_adj(adj, e, n, v, j);
    let w = adj[v][j].0 as int;
    let k = adj[v][j].1 as int;
    assert(par_ok(st, e, n, v)) by {
        reveal(inv_par);
    }
    assert(st.vd(st.par(v)));
    lemma_ej_unique(e, k, v, w, st.par(v), v);
    assert(st.vd(w));
    reveal(lp);
    assert forall|jj: int| 0 <= jj < j + 1 implies (#[trigger] adj[v][jj]).0 < n && st.vd(
        adj[v][jj].0 as int,
    ) by {}
}

proof fn lemma_lp_back(
    st: St,
    e: Seq<(u64, u64)>,
    n: int,
    adj: Seq<Vec<(usize, usize)>>,
    v: int,
    j: int,
    lowv: int,
    lowv2: int,
)
    requires
        adj_ok(adj, e, n),
        0 <= v < n,
        st.vd(v),
        0 <= j < adj[v].len(),
        lp(st, e, n, adj, v, j, lowv),
        adj[v][j].1 as int != st.pe(v),
        st.vd(adj[v][j].0 as int),
        lowv2 == if st.d(adj[v][j].0 as int) < lowv {
            st.d(adj[v][j].0 as int)
        } else {
            lowv
        },
    ensures
        lp(st, e, n, adj, v, j + 1, lowv2),
{
    reveal(lp);
    lemma_adj(adj, e, n, v, j);
    let w = adj[v][j].0 as int;
    let k = adj[v][j].1 as int;
    assert forall|jj: int| 0 <= jj < j + 1 implies (#[trigger] adj[v][jj]).0 < n && st.vd(
        adj[v][jj].0 as int,
    ) by {}
    assert forall|jj: int|
        0 <= jj < j + 1 && (#[trigger] adj[v][jj]).1 as int != st.pe(v) implies lowv2 <= st.d(
        adj[v][jj].0 as int,
    ) by {}
    if lowv2 != st.d(v) && lowv2 != lowv {
        assert(ej(e, k, v, w) && st.d(w) == lowv2);
    }
}

proof fn lemma_lp_child(
    stb: St,
    sa: St,
    e: Seq<(u64, u64)>,
    n: int,
    adj: Seq<Vec<(usize, usize)>>,
    v: int,
    j: int,
    lowv: int,
    lowv2: int,
    stk2: Seq<usize>,
)
    requires
        inv(stb, e, n, stk2),
        inv(sa, e, n, stk2),
        frame(stb, sa, n),
        adj_ok(adj, e, n),
        0 <= v < n,
        stb.vd(v),
        0 <= j < adj[v].len(),
        lp(stb, e, n, adj, v, j, lowv),
        adj[v][j].1 as int != stb.pe(v),
        !stb.vd(adj[v][j].0 as int),
        sa.fd(adj[v][j].0 as int),
        sa.d(adj[v][j].0 as int) == stb.counter,
        sa.f(adj[v][j].0 as int) == sa.counter,
        sa.pe(adj[v][j].0 as int) == adj[v][j].1 as int,
        lowv2 == if sa.lo(adj[v][j].0 as int) < lowv {
            sa.lo(adj[v][j].0 as int)
        } else {
            lowv
        },
    ensures
        lp(sa, e, n, adj, v, j + 1, lowv2),
{
    reveal(lp);
    reveal(frame);
    lemma_adj(adj, e, n, v, j);
    let w = adj[v][j].0 as int;
    let k = adj[v][j].1 as int;
    assert(low_ok(sa, e, n, w)) by {
        reveal(inv_low);
    }
    assert(sa.vd(w)) by {
        reveal(inv_basic);
    }
    assert(stb.counter <= n && stb.d(v) < stb.counter) by {
        reveal(inv_basic);
    }
    assert forall|jj: int| 0 <= jj < j + 1 implies (#[trigger] adj[v][jj]).0 < n && sa.vd(
        adj[v][jj].0 as int,
    ) by {
        if jj < j {
            assert(stb.vd(adj[v][jj].0 as int));
        }
    }
    assert forall|jj: int|
        0 <= jj < j + 1 && (#[trigger] adj[v][jj]).1 as int != sa.pe(v) implies lowv2 <= sa.d(
        adj[v][jj].0 as int,
    ) by {
        if jj < j {
            assert(stb.vd(adj[v][jj].0 as int));
        }
    }
    assert forall|kk: int, a: int, b: int|
        kk != sa.pe(v) && #[trigger] ej(e, kk, a, b) && 0 <= a < n && sa.vd(a) && sa.d(v) < sa.d(
            a,
        ) implies 0 <= b < n && sa.vd(b) && lowv2 <= sa.d(b) by {
        if stb.vd(a) {
            assert(stb.vd(b));
        } else {
            assert(sa.d(a) >= stb.counter);
            assert(sa.d(a) < sa.counter) by {
                reveal(inv_basic);
            }
            assert(sa.sub(w, a));
            if kk == k {
                lemma_ej_unique(e, k, v, w, a, b);
            }
        }
    }
    if lowv2 != sa.d(v) {
        if lowv2 == lowv {
            let (kk, a, b) = choose|kk: int, a: int, b: int|
                kk != stb.pe(v) && #[trigger] ej(e, kk, a, b) && 0 <= a < n && stb.vd(a) && stb.d(
                    v,
                ) <= stb.d(a) && 0 <= b < n && stb.vd(b) && stb.d(b) == lowv;
            assert(ej(e, kk, a, b) && sa.vd(a) && sa.vd(b));
        } else {
            assert(sa.lo(w) < lowv);
            assert(sa.lo(w) != sa.d(w));
            let (kk, a, b) = choose|kk: int, a: int, b: int|
                kk != sa.pe(w) && #[trigger] ej(e, kk, a, b) && sa.sub(w, a) && 0 <= b < n && sa.vd(
                    b,
                ) && sa.d(b) == sa.lo(w);
            if kk == sa.pe(v) {
                assert(par_ok(sa, e, n, v)) by {
                    reveal(inv_par);
                }
                lemma_ej_unique(e, kk, a, b, sa.par(v), v);
            }
            assert(ej(e, kk, a, b));
        }
    }
}

// =====================================================================================
// DFS step lemmas: finishing `v`
// =====================================================================================

pub open spec fn fin_step(sa: St, sf: St, n: int, v: int, lowv: int) -> bool {
    &&& st_lens(sa, n)
    &&& 0 <= v < n
    &&& 0 <= lowv <= usize::MAX
    &&& sf.visited@ == sa.visited@
    &&& sf.finished@ == sa.finished@.update(v, true)
    &&& sf.disc@ == sa.disc@
    &&& sf.fin@ == sa.fin@.update(v, sa.counter)
    &&& sf.low@ == sa.low@.update(v, lowv as usize)
    &&& sf.pe@ == sa.pe@
    &&& sf.par@ == sa.par@
    &&& sf.order@ == sa.order@
    &&& sf.counter == sa.counter
    &&& sf.vis@ == sa.vis@
}

proof fn lemma_fin_basic(sa: St, sf: St, n: int, v: int, lowv: int)
    requires
        inv_basic(sa, n),
        fin_step(sa, sf, n, v, lowv),
        sa.vd(v),
    ensures
        inv_basic(sf, n),
{
    reveal(inv_basic);
    assert forall|x: int| 0 <= x < n && #[trigger] sf.fd(x) implies sf.vd(x) && sf.d(x) < sf.f(x)
        <= sf.counter by {
        if x != v {
            assert(sa.fd(x));
        }
    }
    assert forall|x: int| #[trigger] sf.vis@.contains(x) <==> (0 <= x < n && sf.vd(x)) by {
        assert(sa.vis@.contains(x) <==> (0 <= x < n && sa.vd(x)));
    }
    assert forall|t: int| 0 <= t < sf.counter implies (#[trigger] sf.order@[t] as int) < n
        && sf.vd(sf.order@[t] as int) && sf.d(sf.order@[t] as int) == t by {
        assert(sa.order@[t] == sf.order@[t]);
    }
    assert forall|x: int| 0 <= x < n && #[trigger] sf.vd(x) implies sf.d(x) < sf.counter
        && sf.order@[sf.d(x)] as int == x by {
        assert(sa.vd(x));
    }
}

proof fn lemma_fin_stack(sa: St, sf: St, n: int, v: int, lowv: int, stk: Seq<usize>)
    requires
        inv_stack(sa, n, stk.push(v as usize)),
        fin_step(sa, sf, n, v, lowv),
    ensures
        inv_stack(sf, n, stk),
{
    reveal(inv_stack);
    let stk2 = stk.push(v as usize);
    assert(stk2[stk.len() as int] as int == v);
    assert forall|i: int| 0 <= i < stk.len() implies (#[trigger] stk[i] as int) < n && sf.vd(
        stk[i] as int,
    ) && !sf.fd(stk[i] as int) by {
        assert(stk2[i] == stk[i]);
        assert(sa.d(stk2[i] as int) < sa.d(stk2[stk.len() as int] as int));
    }
    assert forall|i: int, j: int| 0 <= i < j < stk.len() implies sf.d(#[trigger] stk[i] as int)
        < sf.d(#[trigger] stk[j] as int) by {
        assert(stk2[i] == stk[i]);
        assert(stk2[j] == stk[j]);
    }
    assert forall|x: int| 0 <= x < n && #[trigger] sf.vd(x) && !sf.fd(x) implies exists|i: int|
        0 <= i < stk.len() && stk[i] as int == x by {
        assert(sa.vd(x) && !sa.fd(x));
        let i = choose|i: int| 0 <= i < stk2.len() && stk2[i] as int == x;
        assert(i != stk.len());
        assert(stk2[i] == stk[i]);
    }
}

proof fn lemma_fin_fa_lam(sa: St, sf: St, n: int, v: int, lowv: int, stk: Seq<usize>)
    requires
        inv_basic(sa, n),
        inv_stack(sa, n, stk.push(v as usize)),
        inv_fa(sa, n),
        inv_lam(sa, n),
        fin_step(sa, sf, n, v, lowv),
    ensures
        inv_fa(sf, n),
        inv_lam(sf, n),
{
    reveal(inv_basic);
    reveal(inv_stack);
    reveal(inv_fa);
    reveal(inv_lam);
    let stk2 = stk.push(v as usize);
    assert(stk2[stk.len() as int] as int == v);
    assert(sa.vd(v) && !sa.fd(v));
    assert forall|w: int, a: int|
        #![trigger sf.fd(w), sf.vd(a)]
        0 <= w < n && 0 <= a < n && sf.fd(w) && sf.vd(a) && !sf.fd(a) implies sf.f(w) <= sf.d(a)
        || sf.d(a) < sf.d(w) by {
        assert(sa.vd(a) && !sa.fd(a));
        if w == v {
            let i = choose|i: int| 0 <= i < stk2.len() && stk2[i] as int == a;
            assert(i != stk.len());
            assert(sa.d(stk2[i] as int) < sa.d(stk2[stk.len() as int] as int));
        } else {
            assert(sa.fd(w));
        }
    }
    assert forall|x: int, y: int|
        #![trigger sf.fd(x), sf.fd(y)]
        0 <= x < n && 0 <= y < n && sf.fd(x) && sf.fd(y) && sf.d(x) < sf.d(y) < sf.f(x) implies sf.f(
        y,
    ) <= sf.f(x) by {
        if x == v {
            if y != v {
                assert(sa.fd(y));
            }
        } else if y == v {
            assert(sa.fd(x));
            assert(sa.vd(v));
        } else {
            assert(sa.fd(x) && sa.fd(y));
        }
    }
}

proof fn lemma_fin_edges(
    sa: St,
    sf: St,
    e: Seq<(u64, u64)>,
    n: int,
    adj: Seq<Vec<(usize, usize)>>,
    v: int,
    lowv: int,
)
    requires
        inv_basic(sa, n),
        inv_edges(sa, e, n),
        adj_ok(adj, e, n),
        lp(sa, e, n, adj, v, adj[v].len() as int, lowv),
        fin_step(sa, sf, n, v, lowv),
    ensures
        inv_edges(sf, e, n),
{
    reveal(inv_edges);
    reveal(inv_basic);
    reveal(lp);
    assert forall|a: int, k: int, b: int|
        0 <= a < n && sf.fd(a) && #[trigger] ej(e, k, a, b) implies 0 <= b < n && sf.vd(b) && sf.d(
        b,
    ) < sf.f(a) by {
        if a == v {
            let jj = lemma_adj_complete(adj, e, n, k, a, b);
            lemma_adj(adj, e, n, v, jj);
            assert(adj[v][jj].0 < n && sa.vd(adj[v][jj].0 as int));
        } else {
            assert(sa.fd(a));
            assert(ej(e, k, a, b));
        }
    }
}

proof fn lemma_fin_par(sa: St, sf: St, e: Seq<(u64, u64)>, n: int, v: int, lowv: int)
    requires
        inv_par(sa, e, n),
        fin_step(sa, sf, n, v, lowv),
        !sa.fd(v),
    ensures
        inv_par(sf, e, n),
{
    reveal(inv_par);
    reveal(before_done);
    assert forall|x: int| 0 <= x < n && #[trigger] sf.vd(x) implies par_ok(sf, e, n, x) by {
        assert(sa.vd(x));
        assert(par_ok(sa, e, n, x));
        let lo = if sa.pe(x) < e.len() {
            sa.d(sa.par(x))
        } else {
            -1
        };
        assert forall|y: int|
            0 <= y < n && sf.vd(y) && lo < #[trigger] sf.d(y) < sf.d(x) implies sf.fd(y) && sf.f(y)
            <= sf.d(x) by {
            assert(sa.vd(y));
            assert(sa.d(y) == sf.d(y));
        }
    }
}

proof fn lemma_fin_low(
    sa: St,
    sf: St,
    e: Seq<(u64, u64)>,
    n: int,
    adj: Seq<Vec<(usize, usize)>>,
    v: int,
    lowv: int,
)
    requires
        edges_ok(e, n),
        inv_basic(sa, n),
        inv_low(sa, e, n),
        adj_ok(adj, e, n),
        lp(sa, e, n, adj, v, adj[v].len() as int, lowv),
        fin_step(sa, sf, n, v, lowv),
        sa.vd(v),
        !sa.fd(v),
    ensures
        inv_low(sf, e, n),
{
    reveal(inv_basic);
    reveal(inv_low);
    reveal(lp);
    assert forall|x: int| 0 <= x < n && #[trigger] sf.fd(x) implies low_ok(sf, e, n, x) by {
        if x == v {
            assert forall|k: int, a: int, b: int|
                k != sf.pe(x) && #[trigger] ej(e, k, a, b) && sf.sub(x, a) implies 0 <= b < n
                && sf.vd(b) && sf.lo(x) <= sf.d(b) by {
                if a == v {
                    let jj = lemma_adj_complete(adj, e, n, k, a, b);
                    lemma_adj(adj, e, n, v, jj);
                    assert(adj[v][jj].0 < n && sa.vd(adj[v][jj].0 as int));
                    assert(adj[v][jj].1 as int != sa.pe(v));
                    assert(adj[v][jj].0 as int == b);
                } else {
                    assert(sa.vd(a));
                    assert(sa.d(a) != sa.d(v));
                    assert(ej(e, k, a, b));
                }
            }
            if sf.lo(x) != sf.d(x) {
                let (k, a, b) = choose|k: int, a: int, b: int|
                    k != sa.pe(v) && #[trigger] ej(e, k, a, b) && 0 <= a < n && sa.vd(a) && sa.d(
                        v,
                    ) <= sa.d(a) && 0 <= b < n && sa.vd(b) && sa.d(b) == lowv;
                assert(sf.sub(x, a));
                assert(ej(e, k, a, b));
            }
        } else {
            assert(sa.fd(x));
            assert(low_ok(sa, e, n, x));
            assert forall|k: int, a: int, b: int|
                k != sf.pe(x) && #[trigger] ej(e, k, a, b) && sf.sub(x, a) implies 0 <= b < n
                && sf.vd(b) && sf.lo(x) <= sf.d(b) by {
                assert(sa.sub(x, a));
                assert(ej(e, k, a, b));
            }
            if sf.lo(x) != sf.d(x) {
                let (k, a, b) = choose|k: int, a: int, b: int|
                    k != sa.pe(x) && #[trigger] ej(e, k, a, b) && sa.sub(x, a) && 0 <= b < n
                        && sa.vd(b) && sa.d(b) == sa.lo(x);
                assert(sf.sub(x, a));
                assert(ej(e, k, a, b));
            }
        }
    }
}

proof fn lemma_finish(
    st0: St,
    st1: St,
    sa: St,
    sf: St,
    e: Seq<(u64, u64)>,
    n: int,
    adj: Seq<Vec<(usize, usize)>>,
    stk: Seq<usize>,
    v: int,
    lowv: int,
)
    requires
        edges_ok(e, n),
        adj_ok(adj, e, n),
        inv(sa, e, n, stk.push(v as usize)),
        frame(st0, st1, n),
        frame(st1, sa, n),
        !st0.vd(v),
        st1.vd(v),
        st1.d(v) == st0.counter,
        st1.counter == st0.counter + 1,
        lp(sa, e, n, adj, v, adj[v].len() as int, lowv),
        fin_step(sa, sf, n, v, lowv),
    ensures
        inv(sf, e, n, stk),
        frame(st0, sf, n),
        sf.fd(v),
{
    lemma_top(sa, n, stk, v);
    lemma_fin_basic(sa, sf, n, v, lowv);
    lemma_fin_stack(sa, sf, n, v, lowv, stk);
    lemma_fin_fa_lam(sa, sf, n, v, lowv, stk);
    lemma_fin_edges(sa, sf, e, n, adj, v, lowv);
    lemma_fin_par(sa, sf, e, n, v, lowv);
    assert(sa.vd(v) && !sa.fd(v));
    lemma_fin_low(sa, sf, e, n, adj, v, lowv);
    lemma_frame_trans(st0, st1, sa, n);
    assert(frame(sa, sf, n)) by {
        reveal(frame);
    }
    lemma_frame_trans(st0, sa, sf, n);
}

// =====================================================================================
// DFS
// =====================================================================================

fn dfs(
    v: usize,
    pv: usize,
    pedge: usize,
    adj: &Vec<Vec<(usize, usize)>>,
    st: &mut St,
    Ghost(e): Ghost<Seq<(u64, u64)>>,
    Ghost(stk): Ghost<Seq<usize>>,
)
    requires
        edges_ok(e, adj.len() as int),
        adj_ok(adj@, e, adj.len() as int),
        inv(*st, e, adj.len() as int, stk),
        v < adj.len(),
        pv < adj.len(),
        !st.vd(v as int),
        pedge < e.len() ==> stk.len() > 0 && pv == stk.last() && ej(
            e,
            pedge as int,
            pv as int,
            v as int,
        ),
        pedge >= e.len() ==> stk.len() == 0,
    ensures
        inv(*final(st), e, adj.len() as int, stk),
        frame(*old(st), *final(st), adj.len() as int),
        final(st).counter > old(st).counter,
        final(st).vd(v as int),
        final(st).fd(v as int),
        final(st).d(v as int) == old(st).counter,
        final(st).f(v as int) == final(st).counter,
        final(st).pe(v as int) == pedge as int,
    decreases adj.len() - st.counter,
{
    let ghost n = adj.len() as int;
    let ghost st0 = *st;
    let c0 = st.counter;
    proof {
        reveal(inv_basic);
        assert(!st.vis@.contains(v as int));
        lemma_int_range(0, n);
        assert(st.vis@.insert(v as int).subset_of(set_int_range(0, n)));
        lemma_len_subset(st.vis@.insert(v as int), set_int_range(0, n));
    }
    st.visited.set(v, true);
    st.disc.set(v, c0);
    st.pe.set(v, pedge);
    st.par.set(v, pv);
    st.order.push(v);
    st.counter = c0 + 1;
    st.vis = Ghost(st.vis@.insert(v as int));
    let ghost stk2 = stk.push(v);
    let ghost st1 = *st;
    proof {
        lemma_discover(st0, st1, e, n, stk, v as int, pv as int, pedge as int);
        reveal(inv_basic);
        reveal(frame);
        lemma_lp_init(st1, e, n, adj@, v as int);
    }
    let mut lowv: usize = c0;
    let mut j: usize = 0;
    while j < adj[v].len()
        invariant
            n == adj.len(),
            st0 == *old(st),
            c0 == st0.counter,
            edges_ok(e, n),
            adj_ok(adj@, e, n),
            v < n,
            inv(*st, e, n, stk2),
            frame(st1, *st, n),
            st.counter >= st1.counter,
            st1.counter == c0 + 1,
            st1.vd(v as int),
            st1.d(v as int) == c0,
            st1.pe(v as int) == pedge as int,
            st.vd(v as int),
            st.pe(v as int) == pedge as int,
            j <= adj[v as int].len(),
            lp(*st, e, n, adj@, v as int, j as int, lowv as int),
            stk2 == stk.push(v),
        decreases adj[v as int].len() - j,
    {
        let (w, k) = adj[v][j];
        proof {
            lemma_adj(adj@, e, n, v as int, j as int);
        }
        if k == pedge {
            proof {
                lemma_lp_skip(*st, e, n, adj@, v as int, j as int, lowv as int, stk2);
            }
        } else if !st.visited[w] {
            let ghost stb = *st;
            proof {
                lemma_top(stb, n, stk, v as int);
                assert(stk2.last() == v);
            }
            dfs(w, v, k, adj, st, Ghost(e), Ghost(stk2));
            let lw = st.low[w];
            let ghost lowv_old = lowv as int;
            if lw < lowv {
                lowv = lw;
            }
            proof {
                lemma_lp_child(
                    stb,
                    *st,
                    e,
                    n,
                    adj@,
                    v as int,
                    j as int,
                    lowv_old,
                    lowv as int,
                    stk2,
                );
                lemma_frame_trans(st1, stb, *st, n);
                reveal(frame);
            }
        } else {
            let dw = st.disc[w];
            let ghost lowv_old = lowv as int;
            if dw < lowv {
                lowv = dw;
            }
            proof {
                lemma_lp_back(*st, e, n, adj@, v as int, j as int, lowv_old, lowv as int);
            }
        }
        j += 1;
    }
    let ghost sa = *st;
    let cnt = st.counter;
    st.low.set(v, lowv);
    st.finished.set(v, true);
    st.fin.set(v, cnt);
    proof {
        lemma_finish(st0, st1, sa, *st, e, n, adj@, stk, v as int, lowv as int);
        reveal(frame);
    }
}

// =====================================================================================
// Facts about the finished DFS
// =====================================================================================

pub open spec fn done(st: St, e: Seq<(u64, u64)>, n: int) -> bool {
    &&& edges_ok(e, n)
    &&& inv(st, e, n, Seq::empty())
    &&& st.disc@.len() == n
    &&& n <= u64::MAX
    &&& forall|x: int| 0 <= x < n ==> #[trigger] st.fd(x)
}

pub open spec fn is_head(st: St, x: int) -> bool {
    st.lo(x) == st.d(x)
}

/// `hd[x]` is the head of the component of `x`; `cid[x]` numbers the components.
#[verifier::opaque]
pub open spec fn hd_ok(
    st: St,
    e: Seq<(u64, u64)>,
    n: int,
    hd: Seq<usize>,
    cid: Seq<usize>,
    ncomp: int,
    t: int,
) -> bool {
    &&& hd.len() == n
    &&& cid.len() == n
    &&& forall|x: int|
        0 <= x < n && st.d(x) < t ==> #[trigger] hd_at(st, e, n, hd, cid, ncomp, x)
    &&& forall|h1: int, h2: int|
        0 <= h1 < n && 0 <= h2 < n && st.d(h1) < t && st.d(h2) < t && is_head(st, h1) && is_head(
            st,
            h2,
        ) && #[trigger] cid[h1] == #[trigger] cid[h2] ==> h1 == h2
    &&& forall|c: int| 0 <= c < ncomp ==> #[trigger] has_head(st, n, cid, t, c)
}

pub open spec fn hd_at(
    st: St,
    e: Seq<(u64, u64)>,
    n: int,
    hd: Seq<usize>,
    cid: Seq<usize>,
    ncomp: int,
    x: int,
) -> bool {
    &&& (hd[x] as int) < n
    &&& st.d(hd[x] as int) <= st.d(x)
    &&& (cid[x] as int) < ncomp
    &&& cid[x] == cid[hd[x] as int]
    &&& head_at(st, e, hd, x)
}

pub open spec fn head_at(st: St, e: Seq<(u64, u64)>, hd: Seq<usize>, x: int) -> bool {
    &&& hd[x] < hd.len()
    &&& is_head(st, x) ==> hd[x] as int == x
    &&& !is_head(st, x) ==> st.pe(x) < e.len() && hd[x] == hd[st.par(x)]
}

pub open spec fn has_head(st: St, n: int, cid: Seq<usize>, t: int, c: int) -> bool {
    exists|h: int| 0 <= h < n && st.d(h) < t && is_head(st, h) && #[trigger] cid[h] as int == c
}

pub open spec fn heads(st: St, e: Seq<(u64, u64)>, n: int, hd: Seq<usize>) -> bool {
    &&& done(st, e, n)
    &&& hd.len() == n
    &&& forall|x: int| 0 <= x < n ==> #[trigger] head_at(st, e, hd, x)
}

/// `s` is the vertex set of the component headed by `h`.
pub open spec fn in_bucket(out: Seq<Vec<u64>>, cid: Seq<usize>, y: int) -> bool {
    exists|j: int|
        0 <= j < out[cid[y] as int]@.len() && #[trigger] out[cid[y] as int]@[j] as int == y
}

pub open spec fn class_of(n: int, hd: Seq<usize>, h: int, s: Set<u64>) -> bool {
    forall|y: u64| #[trigger] s.contains(y) <==> (y as int) < n && hd[y as int] as int == h
}

proof fn lemma_hd(st: St, e: Seq<(u64, u64)>, n: int, hd: Seq<usize>, x: int)
    requires
        heads(st, e, n, hd),
        0 <= x < n,
    ensures
        hd[x] < n,
        is_head(st, x) ==> hd[x] as int == x,
        !is_head(st, x) ==> st.pe(x) < e.len() && hd[x] == hd[st.par(x)],
{
    assert(head_at(st, e, hd, x));
}

proof fn lemma_v(st: St, e: Seq<(u64, u64)>, n: int, x: int)
    requires
        done(st, e, n),
        0 <= x < n,
    ensures
        st.vd(x),
        st.fd(x),
        0 <= st.d(x) < st.f(x) <= n,
        st.d(x) < st.counter <= n,
        st.disc@.len() == n,
        low_ok(st, e, n, x),
        par_ok(st, e, n, x),
{
    reveal(inv_basic);
    reveal(inv_low);
    reveal(inv_par);
    assert(st.fd(x));
}

proof fn lemma_lam(st: St, e: Seq<(u64, u64)>, n: int, x: int, y: int)
    requires
        done(st, e, n),
        0 <= x < n,
        0 <= y < n,
        st.d(x) < st.d(y) < st.f(x),
    ensures
        st.f(y) <= st.f(x),
{
    reveal(inv_lam);
    assert(st.fd(x) && st.fd(y));
}

proof fn lemma_edge(st: St, e: Seq<(u64, u64)>, n: int, k: int, a: int, b: int)
    requires
        done(st, e, n),
        ej(e, k, a, b),
    ensures
        0 <= a < n,
        0 <= b < n,
        st.d(b) < st.f(a),
        st.d(a) < st.f(b),
{
    reveal(inv_edges);
    assert(0 <= a < n && 0 <= b < n);
    assert(st.fd(a) && st.fd(b));
    assert(ej(e, k, a, b));
    assert(ej(e, k, b, a));
}

proof fn lemma_before(st: St, e: Seq<(u64, u64)>, n: int, lo: int, x: int, y: int)
    requires
        done(st, e, n),
        0 <= x < n,
        before_done(st, n, lo, x),
        0 <= y < n,
        lo < st.d(y) < st.d(x),
    ensures
        st.f(y) <= st.d(x),
{
    reveal(before_done);
    lemma_v(st, e, n, y);
}

proof fn lemma_inj(st: St, e: Seq<(u64, u64)>, n: int, x: int, y: int)
    requires
        done(st, e, n),
        0 <= x < n,
        0 <= y < n,
        st.d(x) == st.d(y),
    ensures
        x == y,
{
    lemma_v(st, e, n, x);
    lemma_v(st, e, n, y);
    lemma_disc_inj(st, n, x, y);
}

proof fn lemma_root_head(st: St, e: Seq<(u64, u64)>, n: int, x: int)
    requires
        done(st, e, n),
        0 <= x < n,
        st.pe(x) >= e.len(),
    ensures
        is_head(st, x),
{
    lemma_v(st, e, n, x);
    if !is_head(st, x) {
        let (k, a, b) = choose|k: int, a: int, b: int|
            k != st.pe(x) && #[trigger] ej(e, k, a, b) && st.sub(x, a) && 0 <= b < n && st.vd(b)
                && st.d(b) == st.lo(x);
        lemma_edge(st, e, n, k, a, b);
        lemma_before(st, e, n, -1, x, b);
    }
}

proof fn lemma_sub_refl(st: St, e: Seq<(u64, u64)>, n: int, x: int)
    requires
        done(st, e, n),
        0 <= x < n,
    ensures
        st.sub(x, x),
{
    lemma_v(st, e, n, x);
}

proof fn lemma_sub_trans(st: St, e: Seq<(u64, u64)>, n: int, x: int, y: int, z: int)
    requires
        done(st, e, n),
        0 <= x < n,
        st.sub(x, y),
        st.sub(y, z),
    ensures
        st.sub(x, z),
{
    lemma_v(st, e, n, x);
    if st.d(x) == st.d(y) {
        lemma_inj(st, e, n, x, y);
    } else {
        lemma_lam(st, e, n, x, y);
    }
}

/// The tree parent of `y` is an ancestor of `y`.
proof fn lemma_par(st: St, e: Seq<(u64, u64)>, n: int, y: int)
    requires
        done(st, e, n),
        0 <= y < n,
        st.pe(y) < e.len(),
    ensures
        0 <= st.par(y) < n,
        ej(e, st.pe(y), st.par(y), y),
        st.d(st.par(y)) < st.d(y),
        st.sub(st.par(y), y),
        before_done(st, n, st.d(st.par(y)), y),
{
    lemma_v(st, e, n, y);
    let p = st.par(y);
    lemma_v(st, e, n, p);
    lemma_edge(st, e, n, st.pe(y), p, y);
}

proof fn lemma_parent_in_sub(st: St, e: Seq<(u64, u64)>, n: int, x: int, y: int)
    requires
        done(st, e, n),
        0 <= x < n,
        st.sub(x, y),
        y != x,
        st.pe(y) < e.len(),
    ensures
        st.sub(x, st.par(y)),
{
    lemma_par(st, e, n, y);
    let p = st.par(y);
    lemma_v(st, e, n, x);
    lemma_v(st, e, n, p);
    if st.d(x) == st.d(y) {
        lemma_inj(st, e, n, x, y);
    }
    if st.d(p) < st.d(x) {
        lemma_before(st, e, n, st.d(p), y, x);
    }
}

/// Walking up the tree from `y` to its ancestor `x`, either we stay in the component of `x`,
/// or we pass a head strictly below `x`.
proof fn lemma_uphead(st: St, e: Seq<(u64, u64)>, n: int, hd: Seq<usize>, x: int, y: int)
    requires
        heads(st, e, n, hd),
        0 <= x < n,
        st.sub(x, y),
    ensures
        hd[y] == hd[x] || exists|h: int|
            0 <= h < n && is_head(st, h) && h != x && st.sub(x, h) && #[trigger] st.sub(h, y),
    decreases st.d(y),
{
    if y == x {
    } else if is_head(st, y) {
        lemma_sub_refl(st, e, n, y);
        assert(st.sub(y, y));
    } else {
        lemma_hd(st, e, n, hd, y);
        let p = st.par(y);
        lemma_par(st, e, n, y);
        lemma_parent_in_sub(st, e, n, x, y);
        lemma_uphead(st, e, n, hd, x, p);
        if hd[p] != hd[x] {
            let h = choose|h: int|
                0 <= h < n && is_head(st, h) && h != x && st.sub(x, h) && #[trigger] st.sub(h, p);
            lemma_sub_trans(st, e, n, h, p, y);
        }
    }
}

proof fn lemma_hd_props(st: St, e: Seq<(u64, u64)>, n: int, hd: Seq<usize>, x: int)
    requires
        heads(st, e, n, hd),
        0 <= x < n,
    ensures
        0 <= hd[x] < n,
        is_head(st, hd[x] as int),
        st.sub(hd[x] as int, x),
    decreases st.d(x),
{
    lemma_hd(st, e, n, hd, x);
    if is_head(st, x) {
        lemma_sub_refl(st, e, n, x);
    } else {
        let p = st.par(x);
        lemma_par(st, e, n, x);
        lemma_hd_props(st, e, n, hd, p);
        lemma_sub_trans(st, e, n, hd[p] as int, p, x);
    }
}

/// From `y` up the tree to its ancestor `x` in the same component, avoiding the tree edge
/// into `x`.
proof fn lemma_upreach(
    st: St,
    e: Seq<(u64, u64)>,
    n: int,
    hd: Seq<usize>,
    s: Set<u64>,
    x: int,
    y: int,
)
    requires
        heads(st, e, n, hd),
        class_of(n, hd, hd[x] as int, s),
        0 <= x < n,
        st.sub(x, y),
        hd[y] == hd[x],
    ensures
        connected_avoiding(e, s, st.pe(x), y as u64, x as u64),
    decreases st.d(y),
{
    let skip = st.pe(x);
    assert(s.contains(y as u64));
    if y == x {
        lemma_ca_refl(e, s, skip, y as u64);
    } else {
        if is_head(st, y) {
            lemma_hd(st, e, n, hd, y);
            lemma_hd_props(st, e, n, hd, x);
            lemma_inj(st, e, n, x, y);
        }
        lemma_hd(st, e, n, hd, y);
        let p = st.par(y);
        lemma_par(st, e, n, y);
        lemma_parent_in_sub(st, e, n, x, y);
        lemma_upreach(st, e, n, hd, s, x, p);
        if st.pe(y) == skip {
            lemma_par(st, e, n, x);
            lemma_ej_unique(e, skip, st.par(y), y, st.par(x), x);
            if y == st.par(x) {
                lemma_v(st, e, n, x);
            }
        }
        assert(edge_joins(e, st.pe(y), y as u64, p as u64));
        assert(step(e, skip, y as u64, p as u64));
        lemma_ca_prepend(e, s, skip, y as u64, p as u64, x as u64);
    }
}

/// The lowpoint witness edge of a non-head `x` leaves the subtree of `x` but stays inside the
/// component of `x`.
proof fn lemma_witness(
    st: St,
    e: Seq<(u64, u64)>,
    n: int,
    hd: Seq<usize>,
    x: int,
    k: int,
    a: int,
    b: int,
)
    requires
        heads(st, e, n, hd),
        0 <= x < n,
        !is_head(st, x),
        k != st.pe(x),
        ej(e, k, a, b),
        st.sub(x, a),
        0 <= b < n,
        st.d(b) < st.d(x),
    ensures
        hd[a] == hd[x],
        hd[b] == hd[x],
        st.sub(b, x),
{
    lemma_v(st, e, n, x);
    lemma_v(st, e, n, b);
    lemma_edge(st, e, n, k, a, b);
    // `a` is in the component of `x`.
    lemma_uphead(st, e, n, hd, x, a);
    if hd[a] != hd[x] {
        let h1 = choose|h1: int|
            0 <= h1 < n && is_head(st, h1) && h1 != x && st.sub(x, h1) && #[trigger] st.sub(h1, a);
        lemma_v(st, e, n, h1);
        if k == st.pe(h1) {
            lemma_par(st, e, n, h1);
            lemma_ej_unique(e, k, a, b, st.par(h1), h1);
            lemma_parent_in_sub(st, e, n, x, h1);
        }
        assert(ej(e, k, a, b));
        assert(false);
    }
    // `b` is a proper ancestor of `x` in the component of `x`.
    assert(st.sub(b, x));
    lemma_uphead(st, e, n, hd, b, x);
    if hd[x] != hd[b] {
        let h2 = choose|h2: int|
            0 <= h2 < n && is_head(st, h2) && h2 != b && st.sub(b, h2) && #[trigger] st.sub(h2, x);
        lemma_v(st, e, n, h2);
        if k == st.pe(h2) {
            lemma_par(st, e, n, h2);
            lemma_ej_unique(e, k, a, b, st.par(h2), h2);
            if a == h2 {
                lemma_inj(st, e, n, x, h2);
            }
        }
        lemma_sub_trans(st, e, n, h2, x, a);
        assert(ej(e, k, a, b));
        if st.d(b) == st.d(h2) {
            lemma_inj(st, e, n, b, h2);
        }
        assert(false);
    }
}

/// Every vertex of a component reaches its head, after deleting any edge.
proof fn lemma_tohead(
    st: St,
    e: Seq<(u64, u64)>,
    n: int,
    hd: Seq<usize>,
    s: Set<u64>,
    h: int,
    x: int,
    skip: int,
)
    requires
        heads(st, e, n, hd),
        class_of(n, hd, h, s),
        0 <= h < n,
        is_head(st, h),
        0 <= x < n,
        hd[x] as int == h,
    ensures
        connected_avoiding(e, s, skip, x as u64, h as u64),
    decreases st.d(x),
{
    assert(s.contains(x as u64));
    if x == h {
        lemma_ca_refl(e, s, skip, x as u64);
        return ;
    }
    lemma_hd(st, e, n, hd, x);
    assert(!is_head(st, x));
    let p = st.par(x);
    lemma_par(st, e, n, x);
    if st.pe(x) != skip {
        lemma_tohead(st, e, n, hd, s, h, p, skip);
        assert(edge_joins(e, st.pe(x), x as u64, p as u64));
        assert(step(e, skip, x as u64, p as u64));
        lemma_ca_prepend(e, s, skip, x as u64, p as u64, h as u64);
        return ;
    }
    // The tree edge into `x` is deleted: use the lowpoint witness of `x` instead.

    lemma_v(st, e, n, x);
    let (k, a, b) = choose|k: int, a: int, b: int|
        k != st.pe(x) && #[trigger] ej(e, k, a, b) && st.sub(x, a) && 0 <= b < n && st.vd(b)
            && st.d(b) == st.lo(x);
    lemma_witness(st, e, n, hd, x, k, a, b);
    lemma_upreach(st, e, n, hd, s, x, a);
    lemma_ca_sym(e, s, skip, a as u64, x as u64);
    lemma_tohead(st, e, n, hd, s, h, b, skip);
    assert(edge_joins(e, k, a as u64, b as u64));
    assert(step(e, skip, a as u64, b as u64));
    assert(s.contains(a as u64));
    lemma_ca_prepend(e, s, skip, a as u64, b as u64, h as u64);
    lemma_ca_trans(e, s, skip, x as u64, a as u64, h as u64);
}

proof fn lemma_class_biconnected(
    st: St,
    e: Seq<(u64, u64)>,
    n: int,
    hd: Seq<usize>,
    s: Set<u64>,
    h: int,
)
    requires
        heads(st, e, n, hd),
        class_of(n, hd, h, s),
        0 <= h < n,
        is_head(st, h),
    ensures
        biconnected(e, s),
{
    assert forall|skip: int, u: u64, v: u64| s.contains(u) && s.contains(v) implies #[trigger] connected_avoiding(e, s, skip, u, v) by {
        lemma_tohead(st, e, n, hd, s, h, u as int, skip);
        lemma_tohead(st, e, n, hd, s, h, v as int, skip);
        lemma_ca_sym(e, s, skip, v, h as u64);
        lemma_ca_trans(e, s, skip, u, h as u64, v);
    }
}

/// An edge between two components is the tree edge into a head.
proof fn lemma_cross(st: St, e: Seq<(u64, u64)>, n: int, hd: Seq<usize>, k: int, a: int, b: int)
    requires
        heads(st, e, n, hd),
        ej(e, k, a, b),
        hd[a] != hd[b],
        st.d(a) < st.d(b),
    ensures
        is_head(st, b),
        st.pe(b) == k,
        st.par(b) == a,
{
    lemma_edge(st, e, n, k, a, b);
    lemma_v(st, e, n, a);
    lemma_v(st, e, n, b);
    assert(st.sub(a, b));
    lemma_uphead(st, e, n, hd, a, b);
    let h = choose|h: int|
        0 <= h < n && is_head(st, h) && h != a && st.sub(a, h) && #[trigger] st.sub(h, b);
    lemma_v(st, e, n, h);
    if st.d(a) == st.d(h) {
        lemma_inj(st, e, n, a, h);
    }
    if k != st.pe(h) {
        assert(ej(e, k, b, a));
        assert(false);
    }
    lemma_par(st, e, n, h);
    lemma_ej_unique(e, k, a, b, st.par(h), h);
}

/// The subtree of a head is closed under all edges except the tree edge into the head.
proof fn lemma_walk_stays(
    st: St,
    e: Seq<(u64, u64)>,
    n: int,
    h: int,
    t: Set<u64>,
    p: Seq<u64>,
    i: int,
)
    requires
        done(st, e, n),
        0 <= h < n,
        is_head(st, h),
        is_walk(e, t, st.pe(h), p),
        st.sub(h, p[0] as int),
        0 <= i < p.len(),
    ensures
        st.sub(h, p[i] as int),
    decreases i,
{
    if i > 0 {
        lemma_walk_stays(st, e, n, h, t, p, i - 1);
        let a = p[i - 1] as int;
        let b = p[i] as int;
        assert(step(e, st.pe(h), p[i - 1], p[i]));
        let k = choose|k: int| k != st.pe(h) && #[trigger] edge_joins(e, k, p[i - 1], p[i]);
        assert(ej(e, k, a, b));
        lemma_v(st, e, n, h);
        lemma_edge(st, e, n, k, a, b);
        lemma_v(st, e, n, b);
        if st.d(h) == st.d(a) {
            lemma_inj(st, e, n, h, a);
        } else {
            lemma_lam(st, e, n, h, a);
        }
    }
}

proof fn lemma_walk_in_class(
    st: St,
    e: Seq<(u64, u64)>,
    n: int,
    hd: Seq<usize>,
    h: int,
    t: Set<u64>,
    p: Seq<u64>,
    i: int,
)
    requires
        heads(st, e, n, hd),
        biconnected(e, t),
        is_walk(e, t, -1, p),
        (p[0] as int) < n,
        hd[p[0] as int] as int == h,
        0 <= i < p.len(),
    ensures
        (p[i] as int) < n,
        hd[p[i] as int] as int == h,
    decreases i,
{
    if i > 0 {
        lemma_walk_in_class(st, e, n, hd, h, t, p, i - 1);
        let a = p[i - 1] as int;
        let b = p[i] as int;
        assert(step(e, -1, p[i - 1], p[i]));
        let k = choose|k: int| k != -1 && #[trigger] edge_joins(e, k, p[i - 1], p[i]);
        assert(ej(e, k, a, b));
        lemma_edge(st, e, n, k, a, b);
        if hd[a] != hd[b] {
            if st.d(a) == st.d(b) {
                lemma_inj(st, e, n, a, b);
            }
            let (lo, hi) = if st.d(a) < st.d(b) {
                (a, b)
            } else {
                (b, a)
            };
            assert(ej(e, k, lo, hi));
            lemma_cross(st, e, n, hd, k, lo, hi);
            // `hi` is a head whose tree edge `k` joins it to `lo`. Both lie in `t`, so `t`
            // must connect them without `k`, but the subtree of `hi` is closed under the other
            // edges.
            assert(t.contains(p[i - 1]) && t.contains(p[i]));
            assert(t.contains(hi as u64) && t.contains(lo as u64));
            assert(connected_avoiding(e, t, k, hi as u64, lo as u64));
            let q = choose|q: Seq<u64>|
                #[trigger] is_walk(e, t, k, q) && q[0] == hi as u64 && q.last() == lo as u64;
            lemma_sub_refl(st, e, n, hi);
            lemma_walk_stays(st, e, n, hi, t, q, q.len() - 1);
            lemma_par(st, e, n, hi);
            assert(false);
        }
    }
}

proof fn lemma_class_maximal(
    st: St,
    e: Seq<(u64, u64)>,
    n: int,
    hd: Seq<usize>,
    s: Set<u64>,
    h: int,
    t: Set<u64>,
)
    requires
        heads(st, e, n, hd),
        class_of(n, hd, h, s),
        0 <= h < n,
        is_head(st, h),
        s.subset_of(t),
        s != t,
    ensures
        !biconnected(e, t),
{
    if biconnected(e, t) {
        if forall|w: u64| t.contains(w) ==> s.contains(w) {
            assert(s =~= t);
        }
        let w = choose|w: u64| t.contains(w) && !s.contains(w);
        let u = h as u64;
        lemma_hd(st, e, n, hd, h);
        assert(s.contains(u));
        assert(connected_avoiding(e, t, -1, u, w));
        let p = choose|p: Seq<u64>| #[trigger] is_walk(e, t, -1, p) && p[0] == u && p.last() == w;
        lemma_walk_in_class(st, e, n, hd, h, t, p, p.len() - 1);
        assert(s.contains(w));
    }
}

proof fn lemma_order(st: St, e: Seq<(u64, u64)>, n: int, t: int)
    requires
        done(st, e, n),
        0 <= t < st.counter,
    ensures
        0 <= st.order@[t] < n,
        st.d(st.order@[t] as int) == t,
{
    reveal(inv_basic);
}

proof fn lemma_hd_step1(
    st: St,
    e: Seq<(u64, u64)>,
    n: int,
    hd0: Seq<usize>,
    cid0: Seq<usize>,
    nc0: int,
    hd1: Seq<usize>,
    cid1: Seq<usize>,
    nc1: int,
    t: int,
    x: int,
)
    requires
        done(st, e, n),
        hd_ok(st, e, n, hd0, cid0, nc0, t),
        0 <= x < n,
        st.d(x) == t,
        0 <= nc0 <= t,
        is_head(st, x) ==> hd1 == hd0.update(x, x as usize) && cid1 == cid0.update(x, nc0 as usize)
            && nc1 == nc0 + 1,
        !is_head(st, x) ==> st.pe(x) < e.len() && hd1 == hd0.update(x, hd0[st.par(x)])
            && cid1 == cid0.update(x, cid0[st.par(x)]) && nc1 == nc0,
    ensures
        forall|y: int|
            0 <= y < n && st.d(y) < t + 1 ==> #[trigger] hd_at(st, e, n, hd1, cid1, nc1, y),
{
    reveal(hd_ok);
    lemma_v(st, e, n, x);
    if !is_head(st, x) {
        lemma_par(st, e, n, x);
    }
    assert forall|y: int| 0 <= y < n && st.d(y) < t + 1 implies #[trigger] hd_at(
        st,
        e,
        n,
        hd1,
        cid1,
        nc1,
        y,
    ) by {
        lemma_v(st, e, n, y);
        if y == x {
            if !is_head(st, y) {
                let p = st.par(y);
                assert(st.d(p) < t);
                assert(hd_at(st, e, n, hd0, cid0, nc0, p));
                assert(hd0[p] as int != x);
            }
        } else {
            if st.d(y) == t {
                lemma_inj(st, e, n, y, x);
            }
            assert(hd_at(st, e, n, hd0, cid0, nc0, y));
            assert(hd0[y] as int != x);
            if !is_head(st, y) {
                lemma_par(st, e, n, y);
                assert(st.par(y) != x);
            }
        }
    }
}

proof fn lemma_hd_step2(
    st: St,
    e: Seq<(u64, u64)>,
    n: int,
    hd0: Seq<usize>,
    cid0: Seq<usize>,
    nc0: int,
    hd1: Seq<usize>,
    cid1: Seq<usize>,
    nc1: int,
    t: int,
    x: int,
)
    requires
        done(st, e, n),
        hd_ok(st, e, n, hd0, cid0, nc0, t),
        0 <= x < n,
        st.d(x) == t,
        0 <= nc0 <= t,
        is_head(st, x) ==> hd1 == hd0.update(x, x as usize) && cid1 == cid0.update(x, nc0 as usize)
            && nc1 == nc0 + 1,
        !is_head(st, x) ==> st.pe(x) < e.len() && hd1 == hd0.update(x, hd0[st.par(x)])
            && cid1 == cid0.update(x, cid0[st.par(x)]) && nc1 == nc0,
    ensures
        forall|h1: int, h2: int|
            0 <= h1 < n && 0 <= h2 < n && st.d(h1) < t + 1 && st.d(h2) < t + 1 && is_head(st, h1)
                && is_head(st, h2) && #[trigger] cid1[h1] == #[trigger] cid1[h2] ==> h1 == h2,
{
    reveal(hd_ok);
    lemma_v(st, e, n, x);
    if !is_head(st, x) {
        lemma_par(st, e, n, x);
    }
    assert forall|h1: int, h2: int|
        0 <= h1 < n && 0 <= h2 < n && st.d(h1) < t + 1 && st.d(h2) < t + 1 && is_head(st, h1)
            && is_head(st, h2) && #[trigger] cid1[h1] == #[trigger] cid1[h2] implies h1 == h2 by {
        if st.d(h1) == t {
            lemma_inj(st, e, n, h1, x);
        }
        if st.d(h2) == t {
            lemma_inj(st, e, n, h2, x);
        }
        if h1 != x && h2 != x {
            assert(cid0[h1] == cid0[h2]);
        } else if h1 == x && h2 != x {
            assert(hd_at(st, e, n, hd0, cid0, nc0, h2));
        } else if h2 == x && h1 != x {
            assert(hd_at(st, e, n, hd0, cid0, nc0, h1));
        }
    }
}

proof fn lemma_hd_step3(
    st: St,
    e: Seq<(u64, u64)>,
    n: int,
    hd0: Seq<usize>,
    cid0: Seq<usize>,
    nc0: int,
    hd1: Seq<usize>,
    cid1: Seq<usize>,
    nc1: int,
    t: int,
    x: int,
)
    requires
        done(st, e, n),
        hd_ok(st, e, n, hd0, cid0, nc0, t),
        0 <= x < n,
        st.d(x) == t,
        0 <= nc0 <= t,
        is_head(st, x) ==> hd1 == hd0.update(x, x as usize) && cid1 == cid0.update(x, nc0 as usize)
            && nc1 == nc0 + 1,
        !is_head(st, x) ==> st.pe(x) < e.len() && hd1 == hd0.update(x, hd0[st.par(x)])
            && cid1 == cid0.update(x, cid0[st.par(x)]) && nc1 == nc0,
    ensures
        forall|c: int| 0 <= c < nc1 ==> #[trigger] has_head(st, n, cid1, t + 1, c),
{
    reveal(hd_ok);
    lemma_v(st, e, n, x);
    if !is_head(st, x) {
        lemma_par(st, e, n, x);
    }
    assert forall|c: int| 0 <= c < nc1 implies #[trigger] has_head(st, n, cid1, t + 1, c) by {
        if c < nc0 {
            assert(has_head(st, n, cid0, t, c));
            let h = choose|h: int|
                0 <= h < n && st.d(h) < t && is_head(st, h) && #[trigger] cid0[h] as int == c;
            assert(h != x);
            assert(cid1[h] == cid0[h]);
        } else {
            assert(cid1[x] as int == c);
        }
    }
}

proof fn lemma_hd_step(
    st: St,
    e: Seq<(u64, u64)>,
    n: int,
    hd0: Seq<usize>,
    cid0: Seq<usize>,
    nc0: int,
    hd1: Seq<usize>,
    cid1: Seq<usize>,
    nc1: int,
    t: int,
    x: int,
)
    requires
        done(st, e, n),
        hd_ok(st, e, n, hd0, cid0, nc0, t),
        0 <= x < n,
        st.d(x) == t,
        0 <= nc0 <= t,
        is_head(st, x) ==> hd1 == hd0.update(x, x as usize) && cid1 == cid0.update(x, nc0 as usize)
            && nc1 == nc0 + 1,
        !is_head(st, x) ==> st.pe(x) < e.len() && hd1 == hd0.update(x, hd0[st.par(x)])
            && cid1 == cid0.update(x, cid0[st.par(x)]) && nc1 == nc0,
    ensures
        hd_ok(st, e, n, hd1, cid1, nc1, t + 1),
{
    lemma_hd_step1(st, e, n, hd0, cid0, nc0, hd1, cid1, nc1, t, x);
    lemma_hd_step2(st, e, n, hd0, cid0, nc0, hd1, cid1, nc1, t, x);
    lemma_hd_step3(st, e, n, hd0, cid0, nc0, hd1, cid1, nc1, t, x);
    reveal(hd_ok);
    lemma_hd_lens(st, e, n, hd0, cid0, nc0, t);
}

proof fn lemma_hd_lens(
    st: St,
    e: Seq<(u64, u64)>,
    n: int,
    hd: Seq<usize>,
    cid: Seq<usize>,
    ncomp: int,
    t: int,
)
    requires
        hd_ok(st, e, n, hd, cid, ncomp, t),
    ensures
        hd.len() == n,
        cid.len() == n,
{
    reveal(hd_ok);
}

proof fn lemma_hd_done(
    st: St,
    e: Seq<(u64, u64)>,
    n: int,
    hd: Seq<usize>,
    cid: Seq<usize>,
    ncomp: int,
    t: int,
)
    requires
        done(st, e, n),
        hd_ok(st, e, n, hd, cid, ncomp, t),
        t == st.counter,
    ensures
        heads(st, e, n, hd),
        cid.len() == n,
        forall|y: int| 0 <= y < n ==> (#[trigger] cid[y] as int) < ncomp,
{
    reveal(hd_ok);
    assert forall|x: int| 0 <= x < n implies #[trigger] head_at(st, e, hd, x) by {
        lemma_v(st, e, n, x);
        assert(hd_at(st, e, n, hd, cid, ncomp, x));
    }
    assert forall|y: int| 0 <= y < n implies (#[trigger] cid[y] as int) < ncomp by {
        lemma_v(st, e, n, y);
        assert(hd_at(st, e, n, hd, cid, ncomp, y));
    }
}

/// Output bucket `i` is the vertex set of the component of some head `h`.
proof fn lemma_component(
    st: St,
    e: Seq<(u64, u64)>,
    n: int,
    hd: Seq<usize>,
    cid: Seq<usize>,
    ncomp: int,
    out: Seq<Vec<u64>>,
    i: int,
) -> (h: int)
    requires
        heads(st, e, n, hd),
        hd_ok(st, e, n, hd, cid, ncomp, st.counter as int),
        out.len() == ncomp,
        0 <= i < ncomp,
        forall|i: int, j: int|
            0 <= i < ncomp && 0 <= j < out[i]@.len() ==> (#[trigger] out[i]@[j] as int) < n
                && cid[out[i]@[j] as int] as int == i,
        forall|y: int| 0 <= y < n ==> #[trigger] in_bucket(out, cid, y),
    ensures
        0 <= h < n,
        is_head(st, h),
        class_of(n, hd, h, out[i]@.to_set()),
{
    reveal(hd_ok);
    let t = st.counter as int;
    assert(has_head(st, n, cid, t, i));
    let h = choose|h: int|
        0 <= h < n && st.d(h) < t && is_head(st, h) && #[trigger] cid[h] as int == i;
    assert forall|y: u64| #[trigger] out[i]@.to_set().contains(y) <==> (y as int) < n
        && hd[y as int] as int == h by {
        if out[i]@.to_set().contains(y) {
            assert(out[i]@.contains(y));
            let j = choose|j: int| 0 <= j < out[i]@.len() && out[i]@[j] == y;
            assert(cid[out[i]@[j] as int] as int == i);
            let yi = y as int;
            lemma_v(st, e, n, yi);
            assert(hd_at(st, e, n, hd, cid, ncomp, yi));
            lemma_hd_props(st, e, n, hd, yi);
            let hy = hd[yi] as int;
            lemma_v(st, e, n, hy);
            assert(cid[yi] == cid[hy]);
            assert(cid[hy] == cid[h]);
        }
        if (y as int) < n && hd[y as int] as int == h {
            let yi = y as int;
            lemma_v(st, e, n, yi);
            assert(hd_at(st, e, n, hd, cid, ncomp, yi));
            assert(cid[yi] == cid[h]);
            assert(in_bucket(out, cid, yi));
            let j = choose|j: int|
                0 <= j < out[cid[yi] as int]@.len() && #[trigger] out[cid[yi] as int]@[j] as int
                    == yi;
            assert(out[i]@[j] == y);
            assert(out[i]@.contains(y));
        }
    }
    h
}

// =====================================================================================
// Executable code
// =====================================================================================

fn mk_vec<T: Copy>(n: usize, x: T) -> (v: Vec<T>)
    ensures
        v@.len() == n,
        forall|i: int| 0 <= i < n ==> v@[i] == x,
{
    let mut v = Vec::new();
    let mut i = 0;
    while i < n
        invariant
            i <= n,
            v@.len() == i,
            forall|j: int| 0 <= j < i ==> v@[j] == x,
        decreases n - i,
    {
        v.push(x);
        i += 1;
    }
    v
}

fn build_adj(n: usize, edges: &Vec<(u64, u64)>) -> (adj: Vec<Vec<(usize, usize)>>)
    requires
        edges_ok(edges@, n as int),
    ensures
        adj@.len() == n,
        adj_ok(adj@, edges@, n as int),
{
    let ghost e = edges@;
    let mut adj: Vec<Vec<(usize, usize)>> = Vec::new();
    let mut i = 0;
    while i < n
        invariant
            i <= n,
            adj@.len() == i,
            forall|u: int| 0 <= u < i ==> (#[trigger] adj@[u]).len() == 0,
        decreases n - i,
    {
        adj.push(Vec::new());
        i += 1;
    }
    let mut k: usize = 0;
    while k < edges.len()
        invariant
            e == edges@,
            edges_ok(e, n as int),
            adj@.len() == n,
            k <= e.len(),
            forall|u: int, j: int|
                0 <= u < n && 0 <= j < adj@[u].len() ==> (#[trigger] adj@[u][j]).0 < n && (
                adj@[u][j].1 as int) < k && ej(e, adj@[u][j].1 as int, u, adj@[u][j].0 as int),
            forall|kk: int, a: int, b: int|
                0 <= kk < k && #[trigger] ej(e, kk, a, b) ==> exists|j: int|
                    0 <= j < adj@[a].len() && adj@[a][j] == (b as usize, kk as usize),
        decreases e.len() - k,
    {
        let (a, b) = edges[k];
        let ghost adj0 = adj@;
        adj[a as usize].push((b as usize, k));
        let ghost adj1 = adj@;
        adj[b as usize].push((a as usize, k));
        proof {
            assert forall|u: int| 0 <= u < n && u != a as int implies adj1[u] == adj0[u] by {}
            assert forall|u: int, j: int|
                0 <= u < n && 0 <= j < adj@[u].len() implies (#[trigger] adj@[u][j]).0 < n && (
            adj@[u][j].1 as int) < k + 1 && ej(e, adj@[u][j].1 as int, u, adj@[u][j].0 as int) by {
                if u == b as int && j == adj@[u].len() - 1 {
                } else if u == a as int && j == adj1[u].len() - 1 {
                    assert(adj@[u][j] == adj1[u][j]);
                } else {
                    assert(adj@[u][j] == adj1[u][j]);
                    assert(adj1[u][j] == adj0[u][j]);
                }
            }
            assert forall|kk: int, x: int, y: int|
                0 <= kk < k + 1 && #[trigger] ej(e, kk, x, y) implies exists|j: int|
                0 <= j < adj@[x].len() && adj@[x][j] == (y as usize, kk as usize) by {
                if kk == k {
                    if x == a as int && y == b as int {
                        let j = adj1[x].len() - 1;
                        assert(adj@[x][j] == adj1[x][j]);
                    } else {
                        assert(x == b as int && y == a as int);
                        let j = adj@[x].len() - 1;
                        assert(adj@[x][j] == (y as usize, kk as usize));
                    }
                } else {
                    let j = choose|j: int|
                        0 <= j < adj0[x].len() && adj0[x][j] == (y as usize, kk as usize);
                    assert(adj1[x][j] == adj0[x][j]);
                    assert(adj@[x][j] == adj1[x][j]);
                }
            }
        }
        k += 1;
    }
    proof {
        reveal(adj_ok);
        assert forall|kk: int, a: int, b: int| #[trigger] ej(e, kk, a, b) implies exists|j: int|
            0 <= j < adj@[a].len() && adj@[a][j] == (b as usize, kk as usize) by {
            assert(0 <= kk < k);
        }
    }
    adj
}

/// Computes the 2-edge-connected components of the undirected multigraph with vertices
/// `0..n` and the given edges.
pub fn biconnected_components(n: usize, edges: Vec<(u64, u64)>) -> (out: Vec<Vec<u64>>)
    requires
        forall|k: int|
            0 <= k < edges.len() ==> (#[trigger] edges[k]).0 < n as u64 && edges[k].1 < n as u64,
    ensures
        // Every vertex appears exactly once.
        forall|i: int, j: int| 0 <= i < out.len() && 0 <= j < out[i].len() ==> out[i][j] < n as u64,
        forall|v: u64| v < n as u64 ==> #[trigger] occurs(out@, v),
        forall|i1: int, j1: int, i2: int, j2: int|
            0 <= i1 < out.len() && 0 <= j1 < out[i1].len() && 0 <= i2 < out.len() && 0 <= j2
                < out[i2].len() && #[trigger] out[i1][j1] == #[trigger] out[i2][j2] ==> i1 == i2
                && j1 == j2,
        // Every component is nonempty, biconnected, and maximal.
        forall|i: int| 0 <= i < out.len() ==> (#[trigger] out[i]).len() > 0,
        forall|i: int| 0 <= i < out.len() ==> biconnected(edges@, #[trigger] out[i]@.to_set()),
        forall|i: int, t: Set<u64>|
            0 <= i < out.len() && #[trigger] out[i]@.to_set().subset_of(t) && out[i]@.to_set()
                != t ==> !biconnected(edges@, t),
{
    let ghost e = edges@;
    let ghost nn = n as int;
    let m = edges.len();
    let adj = build_adj(n, &edges);
    let mut st = St {
        visited: mk_vec(n, false),
        finished: mk_vec(n, false),
        disc: mk_vec(n, 0),
        fin: mk_vec(n, 0),
        low: mk_vec(n, 0),
        pe: mk_vec(n, 0),
        par: mk_vec(n, 0),
        order: Vec::new(),
        counter: 0,
        vis: Ghost(Set::empty()),
    };
    proof {
        reveal(inv_basic);
        reveal(inv_stack);
        reveal(inv_fa);
        reveal(inv_lam);
        reveal(inv_edges);
        reveal(inv_par);
        reveal(inv_low);
        assert forall|x: int| #[trigger] st.vis@.contains(x) <==> (0 <= x < nn && st.vd(x)) by {}
        assert(inv(st, e, nn, Seq::empty()));
    }
    let mut r: usize = 0;
    while r < n
        invariant
            nn == n,
            e == edges@,
            m == e.len(),
            r <= n,
            adj@.len() == n,
            edges_ok(e, nn),
            adj_ok(adj@, e, nn),
            inv(st, e, nn, Seq::empty()),
            forall|x: int| 0 <= x < r ==> #[trigger] st.vd(x),
        decreases n - r,
    {
        if !st.visited[r] {
            let ghost st_old = st;
            dfs(r, 0, usize::MAX, &adj, &mut st, Ghost(e), Ghost(Seq::empty()));
            proof {
                reveal(frame);
                assert forall|x: int| 0 <= x < r + 1 implies #[trigger] st.vd(x) by {
                    if x < r {
                        assert(st_old.vd(x));
                    }
                }
            }
        }
        r += 1;
    }
    proof {
        reveal(inv_stack);
        reveal(inv_basic);
        assert forall|x: int| 0 <= x < nn implies #[trigger] st.fd(x) by {
            assert(st.vd(x));
            if !st.fd(x) {
                let i = choose|i: int|
                    0 <= i < Seq::<usize>::empty().len() && Seq::<usize>::empty()[i] as int == x;
            }
        }
        assert(done(st, e, nn));
    }
    // Assign each vertex the head of its component, in discovery order.

    let mut hd: Vec<usize> = mk_vec(n, 0);
    let mut cid: Vec<usize> = mk_vec(n, 0);
    let mut ncomp: usize = 0;
    let mut t: usize = 0;
    proof {
        reveal(hd_ok);
    }
    while t < st.order.len()
        invariant
            nn == n,
            e == edges@,
            done(st, e, nn),
            st.order@.len() == st.counter,
            t <= st.counter,
            ncomp <= t,
            hd_ok(st, e, nn, hd@, cid@, ncomp as int, t as int),
        decreases st.counter - t,
    {
        let x = st.order[t];
        let ghost hd0 = hd@;
        let ghost cid0 = cid@;
        let ghost nc0 = ncomp as int;
        proof {
            lemma_order(st, e, nn, t as int);
            lemma_v(st, e, nn, x as int);
            lemma_hd_lens(st, e, nn, hd@, cid@, ncomp as int, t as int);
        }
        if st.low[x] == st.disc[x] {
            hd.set(x, x);
            cid.set(x, ncomp);
            ncomp += 1;
        } else {
            proof {
                if st.pe(x as int) >= e.len() {
                    lemma_root_head(st, e, nn, x as int);
                }
                lemma_par(st, e, nn, x as int);
            }
            let p = st.par[x];
            let hp = hd[p];
            let cp = cid[p];
            hd.set(x, hp);
            cid.set(x, cp);
        }
        proof {
            lemma_hd_step(st, e, nn, hd0, cid0, nc0, hd@, cid@, ncomp as int, t as int, x as int);
        }
        t += 1;
    }
    proof {
        lemma_hd_done(st, e, nn, hd@, cid@, ncomp as int, t as int);
    }
    // Collect the components.

    let mut out: Vec<Vec<u64>> = Vec::new();
    let mut c: usize = 0;
    while c < ncomp
        invariant
            c <= ncomp,
            out@.len() == c,
            forall|i: int| 0 <= i < c ==> (#[trigger] out@[i])@.len() == 0,
        decreases ncomp - c,
    {
        out.push(Vec::new());
        c += 1;
    }
    let mut x: usize = 0;
    while x < n
        invariant
            x <= n,
            cid@.len() == n,
            forall|y: int| 0 <= y < n ==> (#[trigger] cid@[y] as int) < ncomp,
            out@.len() == ncomp,
            forall|i: int, j: int|
                0 <= i < ncomp && 0 <= j < out@[i]@.len() ==> (#[trigger] out@[i]@[j] as int) < x
                    && cid@[out@[i]@[j] as int] as int == i,
            forall|i: int, j1: int, j2: int|
                0 <= i < ncomp && 0 <= j1 < j2 < out@[i]@.len() ==> #[trigger] out@[i]@[j1]
                    < #[trigger] out@[i]@[j2],
            forall|y: int| 0 <= y < x ==> #[trigger] in_bucket(out@, cid@, y),
        decreases n - x,
    {
        let ghost out0 = out@;
        let ci = cid[x];
        out[ci].push(x as u64);
        proof {
            assert forall|i: int| 0 <= i < ncomp && i != ci as int implies #[trigger] out@[i]
                == out0[i] by {}
            assert forall|i: int, j: int|
                0 <= i < ncomp && 0 <= j < out@[i]@.len() implies (#[trigger] out@[i]@[j] as int)
                < x + 1 && cid@[out@[i]@[j] as int] as int == i by {
                if i == ci as int && j == out0[i]@.len() {
                } else {
                    assert(out@[i]@[j] == out0[i]@[j]);
                }
            }
            assert forall|i: int, j1: int, j2: int|
                0 <= i < ncomp && 0 <= j1 < j2 < out@[i]@.len() implies #[trigger] out@[i]@[j1]
                < #[trigger] out@[i]@[j2] by {
                assert(out@[i]@[j1] == out0[i]@[j1]);
                if i == ci as int && j2 == out0[i]@.len() {
                    assert((out0[i]@[j1] as int) < x);
                } else {
                    assert(out@[i]@[j2] == out0[i]@[j2]);
                }
            }
            assert forall|y: int| 0 <= y < x + 1 implies #[trigger] in_bucket(out@, cid@, y) by {
                if y == x as int {
                    let j = out0[ci as int]@.len() as int;
                    assert(out@[cid@[y] as int]@[j] as int == y);
                } else {
                    assert(in_bucket(out0, cid@, y));
                    let j = choose|j: int|
                        0 <= j < out0[cid@[y] as int]@.len() && #[trigger] out0[cid@[y] as int]@[j]
                            as int == y;
                    assert(out@[cid@[y] as int]@[j] == out0[cid@[y] as int]@[j]);
                }
            }
        }
        x += 1;
    }
    proof {
        let hds = hd@;
        let cids = cid@;
        assert forall|v: u64| v < n as u64 implies #[trigger] occurs(out@, v) by {
            let y = v as int;
            assert(in_bucket(out@, cids, y));
            let j = choose|j: int|
                0 <= j < out@[cids[y] as int]@.len() && #[trigger] out@[cids[y] as int]@[j] as int
                    == y;
            assert(out[cids[y] as int][j] == v);
        }
        assert forall|i1: int, j1: int, i2: int, j2: int|
            0 <= i1 < out.len() && 0 <= j1 < out[i1].len() && 0 <= i2 < out.len() && 0 <= j2
                < out[i2].len() && #[trigger] out[i1][j1] == #[trigger] out[i2][j2] implies i1 == i2
                && j1 == j2 by {
            assert(cids[out@[i1]@[j1] as int] as int == i1);
            assert(cids[out@[i2]@[j2] as int] as int == i2);
            if j1 < j2 {
                assert(out@[i1]@[j1] < out@[i1]@[j2]);
            } else if j2 < j1 {
                assert(out@[i1]@[j2] < out@[i1]@[j1]);
            }
        }
        assert forall|i: int| 0 <= i < out.len() implies (#[trigger] out[i]).len() > 0 by {
            let h = lemma_component(st, e, nn, hds, cids, ncomp as int, out@, i);
            lemma_hd(st, e, nn, hds, h);
            assert(out@[i]@.to_set().contains(h as u64));
        }
        assert forall|i: int| 0 <= i < out.len() implies biconnected(
            edges@,
            #[trigger] out[i]@.to_set(),
        ) by {
            let h = lemma_component(st, e, nn, hds, cids, ncomp as int, out@, i);
            lemma_class_biconnected(st, e, nn, hds, out@[i]@.to_set(), h);
        }
        assert forall|i: int, tt: Set<u64>|
            0 <= i < out.len() && #[trigger] out[i]@.to_set().subset_of(tt) && out[i]@.to_set()
                != tt implies !biconnected(edges@, tt) by {
            let h = lemma_component(st, e, nn, hds, cids, ncomp as int, out@, i);
            lemma_class_maximal(st, e, nn, hds, out@[i]@.to_set(), h, tt);
        }
    }
    out
}

} // verus!

fn main() {
    // A triangle 0-1-2 with a pendant path 2-3-4, plus an isolated vertex 5 and a pair of
    // parallel edges 4=6.
    let edges = vec![(0, 1), (1, 2), (2, 0), (2, 3), (3, 4), (4, 6), (6, 4)];
    let comps = biconnected_components(7, edges);
    for c in comps.iter() {
        println!("{:?}", c);
    }
}
