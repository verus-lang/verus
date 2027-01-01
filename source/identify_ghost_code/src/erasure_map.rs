use crate::markers::{Marker, has_marker};
use rustc_data_structures::fx::FxIndexMap;
use rustc_hir as hir;
use rustc_hir::def::DefKind;
use rustc_hir::def_id::LocalDefId;
use rustc_hir::intravisit::{self, Visitor};
use rustc_hir::{HirId, HirIdSet, QPath};
use rustc_middle::dep_graph::DepKind;
use rustc_middle::traits::cache::WithDepNodeCache;
use rustc_middle::ty::TyCtxt;
use rustc_span::Symbol;
use std::sync::{Arc, LazyLock, Mutex};

/// The erasure maps computed so far, by typeck root. A query that looks up a map depends on what
/// the map was built from, so an incremental build reruns the query when that changes.
static ERASURE_MAPS: LazyLock<Mutex<WithDepNodeCache<LocalDefId, Arc<ErasureMap>>>> =
    LazyLock::new(Default::default);

/// What the compiled program has in place of a node. The names in parentheses are the markers.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Action {
    /// `()` for a block such as `proof { .. }` (`proof_block`)
    EraseBlock,
    /// `()` for a call such as `requires(..)` (`header_call`)
    EraseCall,
    /// `Ghost::assume_new()` or `Tracked::assume_new()` for a call such as `Ghost(..)`
    /// (`ghost_wrapper`)
    ReplaceCall,
    /// The `let` without its initializer and `else` block, for a `let` such as `let ghost x = ..`
    EraseLet,
    /// `verified` for `proof_with_callee(verified, compiled)`. A plain cargo build without Verus
    /// uses `compiled`.
    ProofWithCall,
}

/// A node that erasure changes
#[derive(Clone, Copy, Debug)]
pub struct Entry {
    pub action: Action,
    /// `proof_with_callee(..)` has no marker
    pub marker: Option<Marker>,
}

/// The ghost code of a typeck root: a function or const body with the closures in it
#[derive(Debug)]
pub struct ErasureMap {
    /// The compiled program has none of the root's code, as for a `proof fn`
    erases_root: bool,
    /// Outer nodes come before the nodes inside them
    entries: FxIndexMap<HirId, Entry>,
    /// The nodes inside an entry's erased part
    erased: HirIdSet,
}

impl ErasureMap {
    pub fn entry(&self, hir_id: HirId) -> Option<&Entry> {
        self.entries.get(&hir_id)
    }

    pub fn entries(&self) -> &FxIndexMap<HirId, Entry> {
        &self.entries
    }

    /// Whether `hir_id`, a node in the root's bodies, is inside erased code
    pub fn is_erased(&self, hir_id: HirId) -> bool {
        self.erases_root || self.erased.contains(&hir_id)
    }

    pub fn erases_root(&self) -> bool {
        self.erases_root
    }
}

/// The erasure map of the typeck root of the body owner `def_id`
pub fn erasure_map<'tcx>(tcx: TyCtxt<'tcx>, def_id: LocalDefId) -> Arc<ErasureMap> {
    let root = tcx.typeck_root_def_id_local(def_id);
    if let Some(erasure_map) = ERASURE_MAPS.lock().unwrap().get(&root, tcx) {
        return erasure_map;
    }
    let (erasure_map, dep_node) =
        tcx.dep_graph.with_anon_task(tcx, DepKind::TraitSelect, || Arc::new(build(tcx, root)));
    ERASURE_MAPS.lock().unwrap().insert(root, dep_node, erasure_map.clone());
    erasure_map
}

/// Whether `def_id` is a spec or proof function. In the build session, also a function that the
/// macros generate for ghost code such as `reveal`.
fn is_ghost_function<'tcx>(tcx: TyCtxt<'tcx>, def_id: LocalDefId) -> bool {
    let attrs = tcx.hir_attrs(tcx.local_def_id_to_hir_id(def_id));
    let generated = [Marker::ExternalFnSpecification, Marker::RevealFn, Marker::TraitMethodSpec];
    matches!(tcx.def_kind(def_id), DefKind::Fn | DefKind::AssocFn)
        && (has_marker(attrs, Marker::Spec)
            || has_marker(attrs, Marker::Proof)
            || crate::is_build_session() && generated.iter().any(|m| has_marker(attrs, *m)))
}

/// Whether `def_id` is a const or static without a value in the compiled program: a spec const or
/// static, or a proof const that is not `pub`. During verification, also the const with the checks
/// of `global size_of`, since verification may assume a layout other than the host's.
pub fn has_stub_body<'tcx>(tcx: TyCtxt<'tcx>, def_id: LocalDefId) -> bool {
    let attrs = tcx.hir_attrs(tcx.local_def_id_to_hir_id(def_id));
    match tcx.def_kind(def_id) {
        DefKind::Static { .. } => has_marker(attrs, Marker::Spec),
        DefKind::Const { .. } | DefKind::AssocConst { .. } => {
            has_marker(attrs, Marker::Spec)
                || has_marker(attrs, Marker::Proof) && !tcx.visibility(def_id).is_public()
                || has_marker(attrs, Marker::SizeOf) && !crate::is_build_session()
        }
        _ => false,
    }
}

/// The typeck roots of the crate
pub fn typeck_roots<'tcx>(tcx: TyCtxt<'tcx>) -> impl Iterator<Item = LocalDefId> {
    tcx.hir_body_owners().filter(move |def_id| !tcx.is_typeck_child(def_id.to_def_id()))
}

/// The diagnostic name of the function `fun`, such as `verus::verus_builtin::requires`
fn callee_name(tcx: TyCtxt<'_>, fun: &hir::Expr<'_>) -> Option<Symbol> {
    let hir::ExprKind::Path(QPath::Resolved(_, path)) = fun.kind else { return None };
    tcx.get_diagnostic_name(path.res.opt_def_id()?)
}

/// Whether `fun` names a function of `verus_builtin` or vstd. The macros mark only calls of these,
/// so a call marker on any other call does not count.
fn is_verus_callee(tcx: TyCtxt<'_>, fun: &hir::Expr<'_>) -> bool {
    callee_name(tcx, fun).is_some_and(|name| name.as_str().starts_with("verus::"))
}

struct Builder<'tcx> {
    tcx: TyCtxt<'tcx>,
    erasure_map: ErasureMap,
    /// The number of erased nodes around the current one
    depth: u32,
}

fn build<'tcx>(tcx: TyCtxt<'tcx>, root: LocalDefId) -> ErasureMap {
    let erases_root = is_ghost_function(tcx, root) || has_stub_body(tcx, root);
    let mut builder = Builder {
        tcx,
        erasure_map: ErasureMap {
            erases_root,
            entries: FxIndexMap::default(),
            erased: HirIdSet::default(),
        },
        depth: 0,
    };
    if let Some(body) = tcx.hir_maybe_body_owned_by(root) {
        builder.visit_body(body);
    }
    builder.erasure_map
}

impl<'tcx> Builder<'tcx> {
    /// The entry of `e`, if it has one
    fn expr_entry(&self, e: &'tcx hir::Expr<'tcx>) -> Option<Entry> {
        let tcx = self.tcx;
        let attrs = tcx.hir_attrs(e.hir_id);
        let (action, marker) = match e.kind {
            hir::ExprKind::Block(..) if has_marker(attrs, Marker::ProofBlock) => {
                (Action::EraseBlock, Some(Marker::ProofBlock))
            }
            hir::ExprKind::Call(fun, [_, _])
                if callee_name(tcx, fun).is_some_and(|name| {
                    name.as_str() == "verus::verus_builtin::proof_with_callee"
                }) =>
            {
                (Action::ProofWithCall, None)
            }
            hir::ExprKind::Call(fun, _) if is_verus_callee(tcx, fun) => {
                let (marker, action) = [
                    (Marker::HeaderCall, Action::EraseCall),
                    (Marker::GhostCall, Action::EraseCall),
                    (Marker::GhostWrapper, Action::ReplaceCall),
                    (Marker::AtomicCallArgument, Action::ReplaceCall),
                ]
                .into_iter()
                .find(|(marker, _)| has_marker(attrs, *marker))?;
                (action, Some(marker))
            }
            _ => return None,
        };
        Some(Entry { action, marker })
    }

    /// Runs `walk`, which visits erased nodes if `erased`
    fn walk_node(&mut self, erased: bool, walk: impl FnOnce(&mut Self)) {
        self.depth += erased as u32;
        walk(self);
        self.depth -= erased as u32;
    }
}

impl<'tcx> Visitor<'tcx> for Builder<'tcx> {
    type NestedFilter = rustc_middle::hir::nested_filter::OnlyBodies;

    fn maybe_tcx(&mut self) -> TyCtxt<'tcx> {
        self.tcx
    }

    // An anonymous constant is a typeck root of its own
    fn visit_anon_const(&mut self, _: &'tcx hir::AnonConst) {}

    fn visit_id(&mut self, hir_id: HirId) {
        if self.depth > 0 {
            self.erasure_map.erased.insert(hir_id);
        }
    }

    fn visit_expr(&mut self, e: &'tcx hir::Expr<'tcx>) {
        let Some(entry) = self.expr_entry(e) else {
            return intravisit::walk_expr(self, e);
        };
        self.erasure_map.entries.insert(e.hir_id, entry);
        match (entry.action, e.kind) {
            (Action::EraseBlock | Action::EraseCall, _) => {
                self.walk_node(true, |this| intravisit::walk_expr(this, e))
            }
            // As `walk_expr`, with the arguments erased
            (Action::ReplaceCall, hir::ExprKind::Call(fun, args)) => {
                self.visit_id(e.hir_id);
                self.visit_expr(fun);
                self.walk_node(true, |this| args.iter().for_each(|arg| this.visit_expr(arg)));
            }
            _ => intravisit::walk_expr(self, e),
        }
    }

    fn visit_local(&mut self, local: &'tcx hir::LetStmt<'tcx>) {
        let attrs = self.tcx.hir_attrs(local.hir_id);
        // `infer_mode` counts only without an initializer, as in the mode checker
        let marker = [Marker::Spec, Marker::Proof, Marker::InferMode].into_iter().find(|marker| {
            has_marker(attrs, *marker) && (*marker != Marker::InferMode || local.init.is_none())
        });
        let erased = marker.is_some();
        if erased {
            self.erasure_map
                .entries
                .insert(local.hir_id, Entry { action: Action::EraseLet, marker });
        }
        // As `walk_local`, with the initializer and `else` block of an entry erased
        if let Some(init) = local.init {
            self.walk_node(erased, |this| this.visit_expr(init));
        }
        self.visit_id(local.hir_id);
        self.visit_pat(local.pat);
        if let Some(els) = local.els {
            self.walk_node(erased, |this| this.visit_block(els));
        }
        if let Some(ty) = local.ty {
            self.visit_ty_unambig(ty);
        }
    }
}
