//! The build session compiles the program that the verify session verified, in a process of its own
//! (`driver::run_with_erase_macro_compile`). It erases the ghost code from typed THIR.

use identify_ghost_code::{Action, Entry};
use rustc_errors::{DiagInner, ErrorGuaranteed, Level};
use rustc_hir::{Expr, ExprKind, HirId, ItemLocalId, Node, OwnerId, Stmt, StmtKind};
use rustc_middle::ty::TyCtxt;

pub(crate) fn config(config: &mut rustc_interface::interface::Config) {
    identify_ghost_code::set_verified_bodies(None);
    config.override_queries = Some(|_session, providers| provide(providers));
    // `after_expansion` sets the callback back
    config.psess_created = Some(Box::new(|_| {
        rustc_errors::TRACK_DIAGNOSTIC.swap(&(emit_except_warnings as _));
    }));
    // Another build of Verus may type-check and erase differently
    if let Some(dir) = &mut config.opts.incremental {
        let info = crate::util::verus_build_info();
        dir.push(format!("verus-{}-{}", info.version, info.sha));
    }
}

pub(crate) fn provide(providers: &mut rustc_middle::util::Providers) {
    providers.queries.lower_to_hir = crate::verifier::lower_to_hir;
    rustc_hir_typeck_verus::provide(&mut providers.queries);
    providers.queries.thir_body = crate::erase::thir_body_without_lifetime_check;
    providers.queries.shallow_lint_levels_on = shallow_lint_levels_on;
}

/// The verify session has given the warnings of expansion
fn emit_except_warnings(
    diagnostic: DiagInner,
    emit: &mut dyn FnMut(DiagInner) -> Option<ErrorGuaranteed>,
) -> Option<ErrorGuaranteed> {
    if matches!(diagnostic.level(), Level::Warning(_)) { None } else { emit(diagnostic) }
}

/// Allows every lint on ghost code
fn shallow_lint_levels_on<'tcx>(
    tcx: TyCtxt<'tcx>,
    owner: OwnerId,
) -> rustc_middle::lint::ShallowLintLevelMap {
    use rustc_lint::LintId;
    use rustc_middle::lint::{LevelSpec, LintLevelSource};
    let mut map =
        (rustc_interface::DEFAULT_QUERY_PROVIDERS.queries.shallow_lint_levels_on)(tcx, owner);
    let erasure_map = identify_ghost_code::erasure_map(tcx, owner.def_id);
    let is_ghost = |local_id| erasure_map.is_erased(HirId { owner, local_id });
    map.specs = map.specs.into_iter().filter(|(local_id, _)| !is_ghost(*local_id)).collect();
    // Erased code cannot fulfill an `#[expect]`. rustc puts the attributes of a `let` on its
    // statement too.
    map.expectations.retain(|(id, _)| {
        let node = match tcx.hir_node(id.hir_id) {
            Node::Stmt(Stmt { kind: StmtKind::Let(local), .. }) => local.hir_id,
            _ => id.hir_id,
        };
        !erasure_map.is_erased(node) && erasure_map.entry(node).is_none()
    });
    let ghost_nodes: Vec<ItemLocalId> = if erasure_map.erases_root() {
        vec![ItemLocalId::ZERO]
    } else {
        let erased_node = |(id, entry): (&HirId, &Entry)| match tcx.hir_node(*id) {
            // Only the verified call is compiled
            Node::Expr(Expr { kind: ExprKind::Call(_, [_, written]), .. })
                if entry.action == Action::ProofWithCall =>
            {
                written.hir_id.local_id
            }
            _ => id.local_id,
        };
        erasure_map.entries().iter().map(erased_node).collect()
    };
    let allow = LevelSpec::new(rustc_lint::Level::Allow, None, LintLevelSource::Default);
    let lints = rustc_lint::unerased_lint_store(tcx.sess).get_lints();
    for node in ghost_nodes {
        map.specs.insert(node, lints.iter().map(|lint| (LintId::of(lint), allow)).collect());
    }
    map
}
