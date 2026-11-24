//! Structural checks for the `--no-cheating` trust policy.
//!
//! Code is untrusted by default. `#[verus::trusted]` permits assumptions and is inherited by
//! child items. `#[verus::untrusted]` overrides inherited trust and permanently prevents child
//! items from opting back into trust. `#[verus::trusted(spec)]` trusts a function's type-level
//! signature and Verus specification for reference closure while leaving its body untrusted;
//! like `#[verus::untrusted]`, it prevents items nested in that body from opting back into trust.

use crate::attributes::{TrustAttribute, get_trust_attributes};
use crate::config::Vstd;
use crate::context::ContextX;
use crate::util::vir_err_span_str;
use crate::verus_items::{DirectiveItem, SpecItem, VerusItem};
use rustc_hir::def::{DefKind, Res};
use rustc_hir::def_id::{CRATE_DEF_ID, DefId, LocalDefId};
use rustc_hir::intravisit::{FnKind, Visitor};
use rustc_hir::{
    AmbigArg, Attribute, BodyId, Expr, ExprKind, FnDecl, ForeignItem, ForeignItemKind, HirId,
    ImplItem, ImplItemKind, Item, ItemKind, OwnerId, PatExpr, PatExprKind, QPath, TraitFn,
    TraitItem, TraitItemKind, TyKind,
};
use rustc_middle::hir::nested_filter;
use rustc_middle::traits::ImplSource;
use rustc_middle::ty::adjustment::{Adjust, DerefAdjustKind};
use rustc_middle::ty::{
    self, GenericArgsRef, TraitRef, Ty, TyCtxt, TypeVisitableExt, TypeckResults, TypingEnv,
};
use rustc_span::{FileName, Span, Symbol};
use std::collections::{HashMap, HashSet};
use std::path::{Path, PathBuf};
use verus_trust_audit::{
    MANIFEST_VERSION, Manifest, Node, NodeKind, SourceFile, SourceRange, Trust, source_hash,
};
use vir::ast::VirErr;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum EffectiveTrust {
    Untrusted,
    Trusted,
    TrustedSpec,
}

impl EffectiveTrust {
    pub(crate) fn permits_assumptions(self) -> bool {
        self == Self::Trusted
    }

    fn in_trusted_closure(self) -> bool {
        matches!(self, Self::Trusted | Self::TrustedSpec)
    }
}

#[derive(Clone, Copy)]
struct InheritedPolicy {
    trusted: bool,
    /// Set by `#[verus::untrusted]` and `#[verus::trusted(spec)]`: no descendant may be trusted.
    untrusted_locked: bool,
}

fn apply_trust_attribute(
    inherited: &mut InheritedPolicy,
    local: Option<TrustAttribute>,
    trusted_spec_allowed: bool,
) -> EffectiveTrust {
    let effective = match local {
        Some(TrustAttribute::Untrusted) => {
            inherited.untrusted_locked = true;
            EffectiveTrust::Untrusted
        }
        Some(TrustAttribute::TrustedSpec)
            if trusted_spec_allowed && !inherited.untrusted_locked =>
        {
            // The body of the function is untrusted, so items nested in it must be untrusted too
            inherited.untrusted_locked = true;
            EffectiveTrust::TrustedSpec
        }
        Some(TrustAttribute::Trusted) if !inherited.untrusted_locked => EffectiveTrust::Trusted,
        Some(TrustAttribute::Trusted | TrustAttribute::TrustedSpec) => EffectiveTrust::Untrusted,
        None if inherited.untrusted_locked => EffectiveTrust::Untrusted,
        None if inherited.trusted => EffectiveTrust::Trusted,
        None => EffectiveTrust::Untrusted,
    };
    inherited.trusted = effective.permits_assumptions();
    effective
}

fn local_trust_attribute(
    attrs: &[rustc_hir::Attribute],
) -> Result<Option<(TrustAttribute, Span)>, VirErr> {
    let trust_attrs = get_trust_attributes(attrs)?;
    if trust_attrs.len() > 1 {
        return Err(vir_err_span_str(
            trust_attrs[1].1,
            "an item may have at most one of `#[verus::trusted]`, `#[verus::trusted(spec)]`, and `#[verus::untrusted]`",
        ));
    }
    Ok(trust_attrs.into_iter().next())
}

fn attrs_for_local_def_id<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_id: LocalDefId,
) -> &'tcx [rustc_hir::Attribute] {
    if def_id == rustc_hir::CRATE_OWNER_ID.def_id {
        tcx.hir_attrs(rustc_hir::CRATE_HIR_ID)
    } else {
        tcx.hir_attrs(tcx.local_def_id_to_hir_id(def_id))
    }
}

/// The source file of the vstd or verus_builtin that this Verus was built from,
/// for a module of that name embedded with `--is-core`.
fn verus_module_source(name: &str) -> Option<PathBuf> {
    let relative = match name {
        "vstd" => "../vstd/vstd.rs",
        "verus_builtin" => "../builtin/src/lib.rs",
        _ => return None,
    };
    std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join(relative).canonicalize().ok()
}

/// The canonical path of the file a module's contents come from.
fn module_source(tcx: TyCtxt<'_>, module: LocalDefId) -> Option<PathBuf> {
    let ItemKind::Mod(_, m) = tcx.hir_expect_item(module).kind else {
        return None;
    };
    let file = tcx.sess.source_map().lookup_source_file(m.spans.inner_span.lo());
    let FileName::Real(real) = &file.name else {
        return None;
    };
    real.local_path().and_then(|path| path.canonicalize().ok())
}

/// The top-level module `vstd` or `verus_builtin` containing `local`, if any,
/// with its name.
fn embedded_verus_module(tcx: TyCtxt<'_>, mut local: LocalDefId) -> Option<(LocalDefId, Symbol)> {
    if local == CRATE_DEF_ID {
        return None;
    }
    loop {
        let parent = tcx.local_parent(local);
        if parent == CRATE_DEF_ID {
            break;
        }
        local = parent;
    }
    let name = tcx.opt_item_name(local.to_def_id())?;
    (tcx.def_kind(local) == DefKind::Mod && matches!(name.as_str(), "vstd" | "verus_builtin"))
        .then_some((local, name))
}

/// Whether the top-level module `module`, named `name`, loads the source file
/// of the vstd or verus_builtin that this Verus was built from.
fn loads_verus_source(ctxt: &ContextX<'_>, module: LocalDefId, name: Symbol) -> bool {
    *ctxt.embedded_verus_modules.borrow_mut().entry(module).or_insert_with(|| {
        let expected = verus_module_source(name.as_str());
        expected.is_some() && module_source(ctxt.tcx, module) == expected
    })
}

/// Check if we have `--is-core` and the module is either `vstd` or `verus_builtin`,
/// as a top-level module that loads Verus's own source.
fn is_vstd_in_core<'tcx>(ctxt: &ContextX<'tcx>, def_id: DefId) -> bool {
    if ctxt.cmd_line_args.vstd != Vstd::IsCore {
        return false;
    }
    let Some(local) = def_id.as_local() else {
        return false;
    };
    match embedded_verus_module(ctxt.tcx, local) {
        Some((module, name)) => loads_verus_source(ctxt, module, name),
        None => false,
    }
}

/// With `--is-core` and `--no-cheating`,
/// errors on a top-level `mod vstd` or `mod verus_builtin` that doesn't load Verus's own source.
fn check_embedded_verus_modules<'tcx>(ctxt: &ContextX<'tcx>) -> Vec<VirErr> {
    let tcx = ctxt.tcx;
    let mut errors = Vec::new();
    if ctxt.cmd_line_args.vstd != Vstd::IsCore {
        return errors;
    }
    for item_id in tcx.hir_root_module().item_ids {
        let local = item_id.owner_id.def_id;
        let Some((module, name)) = embedded_verus_module(tcx, local) else {
            continue;
        };
        if !loads_verus_source(ctxt, module, name) {
            let expected = verus_module_source(name.as_str())
                .map(|path| path.display().to_string())
                .unwrap_or_else(|| "(not found)".to_string());
            errors.push(vir_err_span_str(
                tcx.def_span(module),
                &format!(
                    "with `--is-core` and `--no-cheating`, `mod {name}` must load the source of this Verus's own `{name}` ({expected})"
                ),
            ));
        }
    }
    errors
}

/// Verus gives built-in meaning to items carrying a `verus::*` diagnostic item,
/// and treats those with a `verus::vstd::*` one as part of vstd.
/// They normally come from an imported vstd or verus_builtin.
/// With `--is-core`, a local one must be in the embedded vstd or verus_builtin;
/// otherwise, it must be marked trusted.
fn check_verus_diagnostic_items<'tcx>(ctxt: &ContextX<'tcx>) -> Vec<VirErr> {
    let tcx = ctxt.tcx;
    let is_core = ctxt.cmd_line_args.vstd == Vstd::IsCore;
    let mut items: Vec<(&str, DefId)> = tcx
        .diagnostic_items(rustc_span::def_id::LOCAL_CRATE)
        .name_to_id
        .iter()
        .map(|(name, def_id)| (name.as_str(), *def_id))
        .filter(|(name, _)| {
            name.starts_with("verus::verus_builtin") || name.starts_with("verus::vstd")
        })
        .collect();
    items.sort_by_key(|(name, _)| *name);
    let mut errors = Vec::new();
    for (name, def_id) in items {
        let (allowed, requirement) = if is_core {
            (is_vstd_in_core(ctxt, def_id), "be in the embedded `vstd` or `verus_builtin`")
        } else {
            // a malformed trust attribute is reported only by the malformed-attribute error
            (
                matches!(effective_trust(ctxt, def_id), Ok(EffectiveTrust::Trusted) | Err(_)),
                "be marked `#[verus::trusted]`",
            )
        };
        if !allowed {
            errors.push(vir_err_span_str(
                tcx.def_span(def_id),
                &format!(
                    "with `--no-cheating`, an item with the diagnostic item `{name}` must {requirement}"
                ),
            ));
        }
    }
    errors
}

/// Compute the effective trust of an item. The validation pass reports malformed combinations;
/// this helper is also used while constructing VIR functions.
pub(crate) fn effective_trust<'tcx>(
    ctxt: &ContextX<'tcx>,
    def_id: DefId,
) -> Result<EffectiveTrust, VirErr> {
    let tcx = ctxt.tcx;
    let Some(mut local_def_id) = def_id.as_local() else {
        return Ok(EffectiveTrust::Untrusted);
    };
    if is_vstd_in_core(ctxt, def_id) {
        return Ok(EffectiveTrust::Trusted);
    }
    let mut chain = Vec::new();
    loop {
        chain.push(local_def_id);
        if local_def_id == rustc_hir::CRATE_OWNER_ID.def_id {
            break;
        }
        let parent = tcx.parent(local_def_id.to_def_id());
        let Some(parent) = parent.as_local() else {
            break;
        };
        local_def_id = parent;
    }
    chain.reverse();

    let mut inherited = InheritedPolicy { trusted: false, untrusted_locked: false };
    let mut effective = EffectiveTrust::Untrusted;
    for local_def_id in chain {
        let local = local_trust_attribute(attrs_for_local_def_id(tcx, local_def_id))?;
        effective = apply_trust_attribute(&mut inherited, local.map(|(attr, _)| attr), true);
    }
    Ok(effective)
}

fn manifest_trust(trust: EffectiveTrust) -> Trust {
    match trust {
        EffectiveTrust::Untrusted => Trust::Untrusted,
        EffectiveTrust::Trusted => Trust::Trusted,
        EffectiveTrust::TrustedSpec => Trust::TrustedSpec,
    }
}

fn source_attr_span(attr: &Attribute) -> Option<Span> {
    match attr {
        Attribute::Unparsed(_) => Some(attr.span()),
        Attribute::Parsed(rustc_hir::attrs::AttributeKind::DocComment { span, .. }) => Some(*span),
        _ => None,
    }
}

fn source_range(tcx: TyCtxt<'_>, span: Span) -> Option<SourceRange> {
    if span.is_dummy() {
        return None;
    }
    let source_map = tcx.sess.source_map();
    let lo = source_map.lookup_byte_offset(span.lo());
    let hi = source_map.lookup_byte_offset(span.hi());
    if lo.sf.name != hi.sf.name {
        return None;
    }
    let FileName::Real(filename) = &lo.sf.name else {
        return None;
    };
    let path = filename.local_path()?.canonicalize().ok()?;
    Some(SourceRange {
        file: path.to_string_lossy().into_owned(),
        start: lo.pos.0 as usize,
        end: hi.pos.0 as usize,
    })
}

struct ManifestCollector<'a, 'tcx> {
    tcx: TyCtxt<'tcx>,
    policies: &'a HashMap<LocalDefId, EffectiveTrust>,
    nodes: Vec<Node>,
    /// Source range recorded for each trusted owner
    trusted_ranges: HashMap<LocalDefId, SourceRange>,
    errors: Vec<VirErr>,
    parents: Vec<u64>,
    files: HashSet<String>,
    next_id: u64,
}

impl<'a, 'tcx> ManifestCollector<'a, 'tcx> {
    fn add(
        &mut self,
        owner_id: OwnerId,
        hir_id: HirId,
        name: String,
        kind: NodeKind,
        span: Span,
        body_span: Option<Span>,
        vis_span: Option<Span>,
    ) -> Option<u64> {
        let trust = self.policies.get(&owner_id.def_id).copied()?;
        let Some(mut range) = source_range(self.tcx, span) else {
            if trust.in_trusted_closure() {
                // Fail closed: a trusted item we cannot locate would be missing from the snapshot
                self.errors.push(vir_err_span_str(
                    span,
                    "cannot determine the source text of this trusted item, so it cannot be included in the trust manifest",
                ));
            }
            return None;
        };
        for attr in self.tcx.hir_attrs(hir_id) {
            if let Some(attr_range) = source_attr_span(attr).and_then(|s| source_range(self.tcx, s))
                && attr_range.file == range.file
            {
                range.start = range.start.min(attr_range.start);
            }
        }
        if let Some(vis_range) = vis_span.and_then(|s| source_range(self.tcx, s))
            && vis_range.file == range.file
        {
            range.start = range.start.min(vis_range.start);
        }
        let body = body_span.and_then(|s| source_range(self.tcx, s));
        let call_site = span
            .from_expansion()
            .then(|| span.ctxt().outer_expn_data().call_site)
            .and_then(|s| source_range(self.tcx, s));
        self.files.insert(range.file.clone());
        if trust.in_trusted_closure() {
            self.trusted_ranges.insert(owner_id.def_id, range.clone());
        }
        if let Some(body) = &body {
            self.files.insert(body.file.clone());
        }
        let id = self.next_id;
        self.next_id += 1;
        self.nodes.push(Node {
            id,
            parent: self.parents.last().copied(),
            name,
            kind,
            trust: manifest_trust(trust),
            range,
            body,
            from_expansion: span.from_expansion(),
            call_site,
        });
        Some(id)
    }

    fn with_parent(&mut self, id: Option<u64>, f: impl FnOnce(&mut Self)) {
        if let Some(id) = id {
            self.parents.push(id);
            f(self);
            self.parents.pop();
        } else {
            f(self);
        }
    }
}

impl<'a, 'tcx> Visitor<'tcx> for ManifestCollector<'a, 'tcx> {
    type NestedFilter = nested_filter::All;

    fn maybe_tcx(&mut self) -> TyCtxt<'tcx> {
        self.tcx
    }

    fn visit_item(&mut self, item: &'tcx Item<'tcx>) {
        let (kind, body) = match item.kind {
            ItemKind::Fn { body, .. } => {
                (NodeKind::Function, Some(self.tcx.hir_body(body).value.span))
            }
            ItemKind::Mod(..) => (NodeKind::Module, None),
            ItemKind::Impl(..) => (NodeKind::Impl, None),
            ItemKind::Trait { .. } => (NodeKind::Trait, None),
            ItemKind::ForeignMod { .. } => (NodeKind::Foreign, None),
            _ => (NodeKind::Other, None),
        };
        let id = self.add(
            item.owner_id,
            item.hir_id(),
            self.tcx.def_path_str(item.owner_id.to_def_id()),
            kind,
            item.span,
            body,
            Some(item.vis_span),
        );
        self.with_parent(id, |this| rustc_hir::intravisit::walk_item(this, item));
    }

    fn visit_impl_item(&mut self, item: &'tcx ImplItem<'tcx>) {
        let body = match item.kind {
            ImplItemKind::Fn(_, body) => Some(self.tcx.hir_body(body).value.span),
            _ => None,
        };
        let kind = if body.is_some() { NodeKind::Function } else { NodeKind::Other };
        let id = self.add(
            item.owner_id,
            item.hir_id(),
            self.tcx.def_path_str(item.owner_id.to_def_id()),
            kind,
            item.span,
            body,
            item.vis_span(),
        );
        self.with_parent(id, |this| rustc_hir::intravisit::walk_impl_item(this, item));
    }

    fn visit_trait_item(&mut self, item: &'tcx TraitItem<'tcx>) {
        let body = match item.kind {
            TraitItemKind::Fn(_, TraitFn::Provided(body)) => {
                Some(self.tcx.hir_body(body).value.span)
            }
            _ => None,
        };
        let kind = if matches!(item.kind, TraitItemKind::Fn(..)) {
            NodeKind::Function
        } else {
            NodeKind::Other
        };
        let id = self.add(
            item.owner_id,
            item.hir_id(),
            self.tcx.def_path_str(item.owner_id.to_def_id()),
            kind,
            item.span,
            body,
            None,
        );
        self.with_parent(id, |this| rustc_hir::intravisit::walk_trait_item(this, item));
    }

    fn visit_foreign_item(&mut self, item: &'tcx ForeignItem<'tcx>) {
        let kind = if matches!(item.kind, ForeignItemKind::Fn(..)) {
            NodeKind::Function
        } else {
            NodeKind::Other
        };
        let id = self.add(
            item.owner_id,
            item.hir_id(),
            self.tcx.def_path_str(item.owner_id.to_def_id()),
            kind,
            item.span,
            None,
            Some(item.vis_span),
        );
        self.with_parent(id, |this| rustc_hir::intravisit::walk_foreign_item(this, item));
    }
}

/// Is `local` (or its nearest enclosing item with a policy) in the trusted closure?
fn local_in_trusted_closure<'tcx>(
    tcx: TyCtxt<'tcx>,
    policies: &HashMap<LocalDefId, EffectiveTrust>,
    mut local: LocalDefId,
) -> bool {
    loop {
        if let Some(policy) = policies.get(&local) {
            return policy.in_trusted_closure();
        }
        if local == rustc_hir::CRATE_OWNER_ID.def_id {
            return false;
        }
        let Some(parent) = tcx.parent(local.to_def_id()).as_local() else {
            return false;
        };
        local = parent;
    }
}

/// The trust snapshot renders trusted code from its source text.  That is only faithful if the
/// source text determines the code, so this checks that trusted code (for `trusted(spec)`
/// functions, just the signature and specification) contains no expansions of:
///  - untrusted macros defined in this crate, whose definitions are not in the snapshot
///    (macros from other crates are allowed, just as references to other crates are), or
///  - `include!`, `include_str!`, or `include_bytes!`, whose contents are not in the snapshot.
/// It also rejects any code whose (unexpanded) source lies outside the item's recorded source range.
struct ExpansionChecker<'a, 'tcx> {
    ctxt: &'a ContextX<'tcx>,
    policies: &'a HashMap<LocalDefId, EffectiveTrust>,
    root_owner: OwnerId,
    signature_only: bool,
    range: &'a SourceRange,
    reported: HashSet<Span>,
    errors: Vec<VirErr>,
}

impl<'a, 'tcx> ExpansionChecker<'a, 'tcx> {
    fn is_include_macro(&self, def_id: DefId) -> bool {
        let tcx = self.ctxt.tcx;
        matches!(tcx.crate_name(def_id.krate).as_str(), "core" | "std")
            && matches!(tcx.item_name(def_id).as_str(), "include" | "include_str" | "include_bytes")
    }

    fn report(&mut self, span: Span, message: String) {
        if self.reported.insert(span) {
            self.errors.push(vir_err_span_str(span, &message));
        }
    }

    fn check_span(&mut self, span: Span) {
        if span.is_dummy() {
            return;
        }
        let tcx = self.ctxt.tcx;
        if !span.from_expansion() {
            if let Some(range) = source_range(tcx, span)
                && (range.file != self.range.file
                    || range.start < self.range.start
                    || range.end > self.range.end)
            {
                self.report(
                    span,
                    "trusted code must appear within the source text of its item to be included in the trust manifest (e.g., it may not come from `include!`)".to_string(),
                );
            }
            return;
        }
        let mut current = span;
        while current.from_expansion() {
            let data = current.ctxt().outer_expn_data();
            if let rustc_span::hygiene::ExpnKind::Macro(_, name) = data.kind
                && let Some(def_id) = data.macro_def_id
            {
                if let Some(local) = def_id.as_local() {
                    if !local_in_trusted_closure(tcx, self.policies, local) {
                        self.report(
                            data.call_site,
                            format!(
                                "trusted code may not use the untrusted macro `{name}!` defined in the same crate, since its definition would not be included in the trust manifest; mark the macro definition `#[verus::trusted]`"
                            ),
                        );
                    }
                } else if self.is_include_macro(def_id) {
                    self.report(
                        data.call_site,
                        format!(
                            "trusted code may not use `{name}!`, since the included file would not be included in the trust manifest"
                        ),
                    );
                }
            }
            current = data.call_site;
        }
    }

    fn scan_signature_headers(&mut self, body_id: BodyId) {
        let body = self.ctxt.tcx.hir_body(body_id);
        let mut finder =
            HeaderFinder { ctxt: self.ctxt, root_owner: self.root_owner, header_exprs: Vec::new() };
        finder.visit_expr(body.value);
        for expr in finder.header_exprs {
            self.visit_expr(expr);
        }
    }
}

impl<'a, 'tcx> Visitor<'tcx> for ExpansionChecker<'a, 'tcx> {
    type NestedFilter = nested_filter::All;

    fn maybe_tcx(&mut self) -> TyCtxt<'tcx> {
        self.ctxt.tcx
    }

    // Nested items are checked as their own owners.
    fn visit_item(&mut self, item: &'tcx Item<'tcx>) {
        if item.owner_id == self.root_owner {
            rustc_hir::intravisit::walk_item(self, item);
        }
    }

    fn visit_impl_item(&mut self, item: &'tcx ImplItem<'tcx>) {
        if item.owner_id == self.root_owner {
            rustc_hir::intravisit::walk_impl_item(self, item);
        }
    }

    fn visit_trait_item(&mut self, item: &'tcx TraitItem<'tcx>) {
        if item.owner_id == self.root_owner {
            rustc_hir::intravisit::walk_trait_item(self, item);
        }
    }

    fn visit_foreign_item(&mut self, item: &'tcx ForeignItem<'tcx>) {
        if item.owner_id == self.root_owner {
            rustc_hir::intravisit::walk_foreign_item(self, item);
        }
    }

    fn visit_fn(
        &mut self,
        kind: FnKind<'tcx>,
        decl: &'tcx FnDecl<'tcx>,
        body_id: BodyId,
        _span: Span,
        def_id: LocalDefId,
    ) {
        if self.signature_only && def_id == self.root_owner.def_id {
            rustc_hir::intravisit::walk_fn_kind(self, kind);
            rustc_hir::intravisit::walk_fn_decl(self, decl);
            self.scan_signature_headers(body_id);
        } else {
            rustc_hir::intravisit::walk_fn(self, kind, decl, body_id, def_id);
        }
    }

    fn visit_expr(&mut self, expr: &'tcx Expr<'tcx>) {
        self.check_span(expr.span);
        rustc_hir::intravisit::walk_expr(self, expr);
    }

    fn visit_stmt(&mut self, stmt: &'tcx rustc_hir::Stmt<'tcx>) {
        self.check_span(stmt.span);
        rustc_hir::intravisit::walk_stmt(self, stmt);
    }

    fn visit_pat(&mut self, pat: &'tcx rustc_hir::Pat<'tcx>) {
        self.check_span(pat.span);
        rustc_hir::intravisit::walk_pat(self, pat);
    }

    fn visit_ty(&mut self, t: &'tcx rustc_hir::Ty<'tcx, AmbigArg>) {
        self.check_span(t.span);
        rustc_hir::intravisit::walk_ty(self, t);
    }
}

/// Run `ExpansionChecker` on every trusted owner that was recorded in the manifest.
struct TrustedExpansionScanner<'a, 'tcx> {
    ctxt: &'a ContextX<'tcx>,
    policies: &'a HashMap<LocalDefId, EffectiveTrust>,
    trusted_ranges: &'a HashMap<LocalDefId, SourceRange>,
    errors: Vec<VirErr>,
}

impl<'a, 'tcx> TrustedExpansionScanner<'a, 'tcx> {
    fn checker(&self, owner_id: OwnerId) -> Option<ExpansionChecker<'a, 'tcx>> {
        let range = self.trusted_ranges.get(&owner_id.def_id)?;
        let policy = self.policies.get(&owner_id.def_id).copied()?;
        Some(ExpansionChecker {
            ctxt: self.ctxt,
            policies: self.policies,
            root_owner: owner_id,
            signature_only: policy == EffectiveTrust::TrustedSpec,
            range,
            reported: HashSet::new(),
            errors: Vec::new(),
        })
    }
}

impl<'a, 'tcx> Visitor<'tcx> for TrustedExpansionScanner<'a, 'tcx> {
    type NestedFilter = nested_filter::All;

    fn maybe_tcx(&mut self) -> TyCtxt<'tcx> {
        self.ctxt.tcx
    }

    fn visit_item(&mut self, item: &'tcx Item<'tcx>) {
        if let Some(mut checker) = self.checker(item.owner_id) {
            checker.visit_item(item);
            self.errors.append(&mut checker.errors);
        }
        rustc_hir::intravisit::walk_item(self, item);
    }

    fn visit_impl_item(&mut self, item: &'tcx ImplItem<'tcx>) {
        if let Some(mut checker) = self.checker(item.owner_id) {
            checker.visit_impl_item(item);
            self.errors.append(&mut checker.errors);
        }
        rustc_hir::intravisit::walk_impl_item(self, item);
    }

    fn visit_trait_item(&mut self, item: &'tcx TraitItem<'tcx>) {
        if let Some(mut checker) = self.checker(item.owner_id) {
            checker.visit_trait_item(item);
            self.errors.append(&mut checker.errors);
        }
        rustc_hir::intravisit::walk_trait_item(self, item);
    }

    fn visit_foreign_item(&mut self, item: &'tcx ForeignItem<'tcx>) {
        if let Some(mut checker) = self.checker(item.owner_id) {
            checker.visit_foreign_item(item);
            self.errors.append(&mut checker.errors);
        }
        rustc_hir::intravisit::walk_foreign_item(self, item);
    }
}

fn write_tcb_manifest(
    ctxt: &ContextX<'_>,
    policies: &HashMap<LocalDefId, EffectiveTrust>,
    path: &Path,
) -> Result<(), Vec<VirErr>> {
    let tcx = ctxt.tcx;
    let mut collector = ManifestCollector {
        tcx,
        policies,
        nodes: Vec::new(),
        trusted_ranges: HashMap::new(),
        errors: Vec::new(),
        parents: Vec::new(),
        files: HashSet::new(),
        next_id: 1,
    };
    let root_module = tcx.hir_root_module();
    let root_owner = tcx.hir_owner_node(rustc_hir::CRATE_OWNER_ID);
    collector.visit_mod(root_module, root_owner.span(), rustc_span::def_id::CRATE_MOD_ID);
    let mut errors = std::mem::take(&mut collector.errors);
    let mut scanner = TrustedExpansionScanner {
        ctxt,
        policies,
        trusted_ranges: &collector.trusted_ranges,
        errors: Vec::new(),
    };
    scanner.visit_mod(root_module, root_owner.span(), rustc_span::def_id::CRATE_MOD_ID);
    errors.append(&mut scanner.errors);
    if !errors.is_empty() {
        return Err(errors);
    }
    let io_err = |message: String| vec![vir_err_span_str(root_owner.span(), &message)];
    let crate_attributes: Vec<SourceRange> = tcx
        .hir_attrs(rustc_hir::CRATE_HIR_ID)
        .iter()
        .filter(|attr| {
            get_trust_attributes(std::slice::from_ref(*attr)).is_ok_and(|attrs| !attrs.is_empty())
        })
        .filter_map(|attr| source_attr_span(attr).and_then(|span| source_range(tcx, span)))
        .collect();
    collector.files.extend(crate_attributes.iter().map(|range| range.file.clone()));
    let mut files = Vec::new();
    for file in collector.files {
        let bytes =
            std::fs::read(&file).map_err(|err| io_err(format!("failed to read {file}: {err}")))?;
        files.push(SourceFile { path: file, sha256: source_hash(&bytes) });
    }
    files.sort_by(|a, b| a.path.cmp(&b.path));
    let root_trust = policies
        .get(&rustc_hir::CRATE_OWNER_ID.def_id)
        .copied()
        .unwrap_or(EffectiveTrust::Untrusted);
    let manifest = Manifest {
        format_version: MANIFEST_VERSION,
        crate_name: tcx.crate_name(rustc_span::def_id::LOCAL_CRATE).to_string(),
        root_trust: manifest_trust(root_trust),
        crate_attributes,
        files,
        nodes: collector.nodes,
    };
    if let Some(parent) = path.parent()
        && !parent.as_os_str().is_empty()
    {
        std::fs::create_dir_all(parent)
            .map_err(|err| io_err(format!("failed to create {}: {err}", parent.display())))?;
    }
    let json = serde_json::to_vec_pretty(&manifest)
        .map_err(|err| io_err(format!("failed to serialize TCB manifest: {err}")))?;
    std::fs::write(path, json)
        .map_err(|err| io_err(format!("failed to write {}: {err}", path.display())))
}

struct PolicyCollector<'tcx> {
    tcx: TyCtxt<'tcx>,
    inherited: InheritedPolicy,
    policies: HashMap<LocalDefId, EffectiveTrust>,
    errors: Vec<VirErr>,
}

impl<'tcx> PolicyCollector<'tcx> {
    fn enter(
        &mut self,
        hir_id: HirId,
        owner_id: OwnerId,
        trusted_spec_allowed: bool,
    ) -> InheritedPolicy {
        let saved = self.inherited;
        let local = match local_trust_attribute(self.tcx.hir_attrs(hir_id)) {
            Ok(local) => local,
            Err(err) => {
                self.errors.push(err);
                None
            }
        };

        if let Some((TrustAttribute::TrustedSpec, span)) = local
            && !trusted_spec_allowed
        {
            self.errors.push(vir_err_span_str(
                span,
                "`#[verus::trusted(spec)]` may only be applied to a function",
            ));
        }
        if let Some((TrustAttribute::Trusted | TrustAttribute::TrustedSpec, span)) = local
            && self.inherited.untrusted_locked
        {
            self.errors.push(vir_err_span_str(
                span,
                "a child of an item marked `#[verus::untrusted]` or `#[verus::trusted(spec)]` cannot be marked trusted",
            ));
        }

        let effective = apply_trust_attribute(
            &mut self.inherited,
            local.map(|(attr, _)| attr),
            trusted_spec_allowed,
        );
        self.policies.insert(owner_id.def_id, effective);
        saved
    }
}

impl<'tcx> Visitor<'tcx> for PolicyCollector<'tcx> {
    type NestedFilter = nested_filter::All;

    fn maybe_tcx(&mut self) -> TyCtxt<'tcx> {
        self.tcx
    }

    fn visit_item(&mut self, item: &'tcx Item<'tcx>) {
        let saved =
            self.enter(item.hir_id(), item.owner_id, matches!(item.kind, ItemKind::Fn { .. }));
        rustc_hir::intravisit::walk_item(self, item);
        self.inherited = saved;
    }

    fn visit_impl_item(&mut self, item: &'tcx ImplItem<'tcx>) {
        let saved =
            self.enter(item.hir_id(), item.owner_id, matches!(item.kind, ImplItemKind::Fn(..)));
        rustc_hir::intravisit::walk_impl_item(self, item);
        self.inherited = saved;
    }

    fn visit_trait_item(&mut self, item: &'tcx TraitItem<'tcx>) {
        let saved =
            self.enter(item.hir_id(), item.owner_id, matches!(item.kind, TraitItemKind::Fn(..)));
        rustc_hir::intravisit::walk_trait_item(self, item);
        self.inherited = saved;
    }

    fn visit_foreign_item(&mut self, item: &'tcx ForeignItem<'tcx>) {
        let saved =
            self.enter(item.hir_id(), item.owner_id, matches!(item.kind, ForeignItemKind::Fn(..)));
        rustc_hir::intravisit::walk_foreign_item(self, item);
        self.inherited = saved;
    }
}

struct HeaderFinder<'a, 'tcx> {
    ctxt: &'a ContextX<'tcx>,
    root_owner: OwnerId,
    header_exprs: Vec<&'tcx Expr<'tcx>>,
}

impl<'a, 'tcx> HeaderFinder<'a, 'tcx> {
    fn is_specification_header(&self, def_id: DefId) -> bool {
        matches!(
            self.ctxt.get_verus_item(def_id),
            Some(VerusItem::Spec(
                SpecItem::Requires
                    | SpecItem::Recommends
                    | SpecItem::Ensures
                    | SpecItem::Returns
                    | SpecItem::Decreases
                    | SpecItem::DecreasesWhen
                    | SpecItem::DecreasesBy
                    | SpecItem::RecommendsBy
                    | SpecItem::OpensInvariantMask
                    | SpecItem::NoUnwind
                    | SpecItem::NoUnwindWhen
                    | SpecItem::AtomicSpec
            )) | Some(VerusItem::Directive(DirectiveItem::ExtraDependency))
        )
    }
}

impl<'a, 'tcx> Visitor<'tcx> for HeaderFinder<'a, 'tcx> {
    type NestedFilter = nested_filter::All;

    fn maybe_tcx(&mut self) -> TyCtxt<'tcx> {
        self.ctxt.tcx
    }

    fn visit_expr(&mut self, expr: &'tcx Expr<'tcx>) {
        if expr.hir_id.owner != self.root_owner {
            return;
        }
        if let ExprKind::Call(callee, args) = expr.kind
            && let ExprKind::Path(qpath) = callee.kind
            && let Res::Def(_, def_id) =
                self.ctxt.tcx.typeck(self.root_owner.def_id).qpath_res(&qpath, callee.hir_id)
            && self.is_specification_header(def_id)
        {
            self.header_exprs.extend(args);
            return;
        }
        rustc_hir::intravisit::walk_expr(self, expr);
    }
}

/// Bound on how deeply `check_trait_ref` follows the nested obligations of selected impls.
const MAX_IMPL_DEPTH: usize = 16;

struct RefChecker<'a, 'tcx> {
    ctxt: &'a ContextX<'tcx>,
    policies: &'a HashMap<LocalDefId, EffectiveTrust>,
    root_owner: OwnerId,
    signature_only: bool,
    /// Typeck results for the body currently being visited (`None` outside of bodies)
    typeck: Option<&'tcx TypeckResults<'tcx>>,
    /// Trait references whose impls have already been checked
    checked_trait_refs: HashSet<TraitRef<'tcx>>,
    /// Items already reported, to avoid repeating the same error at every use
    reported: HashSet<DefId>,
    errors: Vec<VirErr>,
}

impl<'a, 'tcx> RefChecker<'a, 'tcx> {
    fn new(
        ctxt: &'a ContextX<'tcx>,
        policies: &'a HashMap<LocalDefId, EffectiveTrust>,
        root_owner: OwnerId,
        signature_only: bool,
    ) -> Self {
        Self {
            ctxt,
            policies,
            root_owner,
            signature_only,
            typeck: None,
            checked_trait_refs: HashSet::new(),
            reported: HashSet::new(),
            errors: Vec::new(),
        }
    }

    fn target_is_trusted(&self, def_id: DefId) -> bool {
        let Some(mut local) = def_id.as_local() else {
            return true;
        };
        let tcx = self.ctxt.tcx;
        // generic parameters carry no code
        if matches!(
            tcx.def_kind(def_id),
            DefKind::TyParam | DefKind::ConstParam | DefKind::LifetimeParam
        ) {
            return true;
        }
        if is_vstd_in_core(self.ctxt, def_id) {
            return true;
        }
        loop {
            if let Some(policy) = self.policies.get(&local) {
                return policy.in_trusted_closure();
            }
            if local == rustc_hir::CRATE_OWNER_ID.def_id {
                return false;
            }
            let parent = self.ctxt.tcx.parent(local.to_def_id());
            let Some(parent) = parent.as_local() else {
                return true;
            };
            local = parent;
        }
    }

    fn check_ref(&mut self, def_id: DefId, span: Span) {
        if self.target_is_trusted(def_id) {
            return;
        }
        self.errors.push(vir_err_span_str(
            span,
            &format!(
                "trusted code may not reference an untrusted item in the same crate (`{}`); trusted code must be transitively closed",
                self.ctxt.tcx.def_path_str(def_id)
            ),
        ));
    }

    /// An impl is trusted if it is in the trusted closure, or if it is derived (by
    /// `#[derive]`) for a type that is in the trusted closure.
    fn impl_is_trusted(&self, impl_def_id: DefId) -> bool {
        if self.target_is_trusted(impl_def_id) {
            return true;
        }
        let tcx = self.ctxt.tcx;
        tcx.is_automatically_derived(impl_def_id)
            && match tcx.type_of(impl_def_id).instantiate_identity().skip_norm_wip().kind() {
                ty::Adt(adt, _) => self.target_is_trusted(adt.did()),
                _ => false,
            }
    }

    /// An impl item is trusted if it is in the trusted closure or belongs to a trusted derived impl.
    fn impl_item_is_trusted(&self, item_def_id: DefId) -> bool {
        if self.target_is_trusted(item_def_id) {
            return true;
        }
        let tcx = self.ctxt.tcx;
        let impl_def_id = tcx.parent(item_def_id);
        tcx.is_automatically_derived(impl_def_id) && self.impl_is_trusted(impl_def_id)
    }

    fn report_untrusted_impl(&mut self, def_id: DefId, span: Span, what: &str) {
        if !self.reported.insert(def_id) {
            return;
        }
        let name = self.ctxt.tcx.def_path_str(def_id);
        self.errors.push(vir_err_span_str(
            span,
            &format!(
                "trusted code may not depend on the untrusted {what} `{name}` in the same crate; trusted code must be transitively closed"
            ),
        ));
    }

    fn typing_env(&self) -> TypingEnv<'tcx> {
        TypingEnv::post_analysis(self.ctxt.tcx, self.root_owner.def_id)
    }

    /// Select the impl that satisfies `trait_ref`, and require it (and every impl it in turn
    /// relies on) to be trusted if it is local.  References to trait items resolve to the trait,
    /// not the impl, so without this check trusted code could silently depend on untrusted
    /// impls (e.g., an untrusted `impl View for S` giving meaning to `s@` in a trusted spec).
    fn check_trait_ref(&mut self, trait_ref: TraitRef<'tcx>, span: Span, depth: usize) {
        let tcx = self.ctxt.tcx;
        if depth > MAX_IMPL_DEPTH || trait_ref.references_error() {
            return;
        }
        let typing_env = self.typing_env();
        let Ok(trait_ref) = tcx.try_normalize_erasing_regions(
            typing_env,
            rustc_middle::ty::Unnormalized::new_wip(trait_ref),
        ) else {
            return;
        };
        if !self.checked_trait_refs.insert(trait_ref) {
            return;
        }
        let Ok(ImplSource::UserDefined(impl_data)) =
            tcx.codegen_select_candidate(typing_env.as_query_input(trait_ref))
        else {
            // Builtin impls carry no user code; `Param` means the obligation is discharged by a
            // where-clause of the trusted item, which is itself checked at each use.
            return;
        };
        let impl_def_id = impl_data.impl_def_id;
        if impl_def_id.is_local() && !self.impl_is_trusted(impl_def_id) {
            self.report_untrusted_impl(impl_def_id, span, "impl");
        }
        let predicates = tcx.clauses_of(impl_def_id).instantiate(tcx, impl_data.args);
        self.check_clauses(
            predicates.clauses.into_iter().map(|c| c.skip_norm_wip()),
            span,
            depth + 1,
        );
    }

    fn check_clauses(
        &mut self,
        clauses: impl IntoIterator<Item = ty::Clause<'tcx>>,
        span: Span,
        depth: usize,
    ) {
        let tcx = self.ctxt.tcx;
        for clause in clauses {
            if let Some(trait_clause) = clause.as_trait_clause() {
                let trait_ref = tcx.instantiate_bound_regions_with_erased(trait_clause).trait_ref;
                self.check_trait_ref(trait_ref, span, depth);
            }
        }
    }

    /// Check a use of `def_id` instantiated with `args`: every trait bound of `def_id` must be
    /// satisfied by trusted impls, and a trait item must resolve to a trusted impl item.
    fn check_instantiation(&mut self, def_id: DefId, args: GenericArgsRef<'tcx>, span: Span) {
        let tcx = self.ctxt.tcx;
        if args.references_error()
            || !matches!(
                tcx.def_kind(def_id),
                DefKind::Fn
                    | DefKind::AssocFn
                    | DefKind::AssocConst { .. }
                    | DefKind::AssocTy
                    | DefKind::Const { .. }
                    | DefKind::Struct
                    | DefKind::Enum
                    | DefKind::Union
                    | DefKind::Ctor(..)
                    | DefKind::Variant
                    | DefKind::TyAlias
            )
        {
            return;
        }
        if args.len() != tcx.generics_of(def_id).count() {
            return;
        }
        let predicates = tcx.clauses_of(def_id).instantiate(tcx, args);
        self.check_clauses(predicates.clauses.into_iter().map(|c| c.skip_norm_wip()), span, 0);
        if tcx.trait_of_assoc(def_id).is_some()
            && let Ok(crate::resolve_traits::ResolutionResult::Resolved {
                resolved_item: crate::resolve_traits::ResolvedItem::FromImpl(item_def_id, _),
                ..
            }) = crate::resolve_traits::resolve_trait_item(
                span,
                tcx,
                self.typing_env(),
                def_id,
                args,
            )
            && item_def_id.is_local()
            && !self.impl_item_is_trusted(item_def_id)
        {
            self.report_untrusted_impl(item_def_id, span, "impl item");
        }
    }

    /// Trusted code that drops a value runs the value's `Drop` impl.
    fn check_drop_ty(&mut self, ty: Ty<'tcx>, span: Span, depth: usize) {
        if depth > MAX_IMPL_DEPTH {
            return;
        }
        match ty.kind() {
            ty::Adt(adt, args) => {
                if adt.is_phantom_data() {
                    return;
                }
                if let Some(destructor) = self.ctxt.tcx.adt_destructor(adt.did())
                    && destructor.did.is_local()
                    && !self.impl_item_is_trusted(destructor.did)
                {
                    self.report_untrusted_impl(destructor.did, span, "destructor");
                }
                for arg_ty in args.types() {
                    self.check_drop_ty(arg_ty, span, depth + 1);
                }
            }
            ty::Tuple(tys) => {
                for t in tys.iter() {
                    self.check_drop_ty(t, span, depth + 1);
                }
            }
            ty::Array(t, _) | ty::Slice(t) => self.check_drop_ty(*t, span, depth + 1),
            _ => {}
        }
    }

    /// Check the def that typeck resolved for a type-dependent node (method calls, overloaded
    /// operators, and type-relative paths such as `S::f` or `Self::C`).
    fn check_type_dependent(&mut self, hir_id: HirId, span: Span) {
        let Some(typeck) = self.typeck else { return };
        if let Some((_, def_id)) = typeck.type_dependent_def(hir_id) {
            self.check_ref(def_id, span);
            self.check_instantiation(def_id, typeck.node_args(hir_id), span);
        }
    }

    fn check_adjustments(&mut self, expr: &'tcx Expr<'tcx>) {
        let Some(typeck) = self.typeck else { return };
        let tcx = self.ctxt.tcx;
        let mut source = typeck.expr_ty(expr);
        for adjustment in typeck.expr_adjustments(expr) {
            if let Adjust::Deref(DerefAdjustKind::Overloaded(overloaded)) = adjustment.kind {
                let method = overloaded.method_call(tcx);
                let args = tcx.mk_args(&[source.into()]);
                self.check_ref(method, expr.span);
                self.check_instantiation(method, args, expr.span);
            }
            source = adjustment.target;
        }
    }

    /// Projections written in types (`<S as Tr>::Out`, `Self::Out`) are resolved through impls.
    fn check_ty_projections(&mut self, hir_ty: &'tcx rustc_hir::Ty<'tcx>) {
        let tcx = self.ctxt.tcx;
        let ty = rustc_hir_analysis::lower_ty(tcx, hir_ty);
        for arg in ty.walk() {
            if let ty::GenericArgKind::Type(t) = arg.kind()
                && let ty::Alias(_, alias_ty) = t.kind()
                && let ty::AliasTyKind::Projection { def_id } = alias_ty.kind
            {
                self.check_instantiation(def_id, alias_ty.args, hir_ty.span);
            }
        }
    }

    fn scan_signature_headers(&mut self, body_id: BodyId) {
        let body = self.ctxt.tcx.hir_body(body_id);
        let mut finder =
            HeaderFinder { ctxt: self.ctxt, root_owner: self.root_owner, header_exprs: Vec::new() };
        finder.visit_expr(body.value);
        let saved = self.typeck.replace(self.ctxt.tcx.typeck_body(body_id));
        for expr in finder.header_exprs {
            self.visit_expr(expr);
        }
        self.typeck = saved;
    }
}

impl<'a, 'tcx> Visitor<'tcx> for RefChecker<'a, 'tcx> {
    type NestedFilter = nested_filter::All;

    fn maybe_tcx(&mut self) -> TyCtxt<'tcx> {
        self.ctxt.tcx
    }

    fn visit_nested_body(&mut self, body_id: BodyId) {
        let saved = self.typeck.replace(self.ctxt.tcx.typeck_body(body_id));
        self.visit_body(self.ctxt.tcx.hir_body(body_id));
        self.typeck = saved;
    }

    fn visit_item(&mut self, item: &'tcx Item<'tcx>) {
        if item.owner_id == self.root_owner {
            rustc_hir::intravisit::walk_item(self, item);
        }
    }

    fn visit_impl_item(&mut self, item: &'tcx ImplItem<'tcx>) {
        if item.owner_id == self.root_owner {
            rustc_hir::intravisit::walk_impl_item(self, item);
        }
    }

    fn visit_trait_item(&mut self, item: &'tcx TraitItem<'tcx>) {
        if item.owner_id == self.root_owner {
            rustc_hir::intravisit::walk_trait_item(self, item);
        }
    }

    fn visit_foreign_item(&mut self, item: &'tcx ForeignItem<'tcx>) {
        if item.owner_id == self.root_owner {
            rustc_hir::intravisit::walk_foreign_item(self, item);
        }
    }

    fn visit_fn(
        &mut self,
        kind: FnKind<'tcx>,
        decl: &'tcx FnDecl<'tcx>,
        body_id: BodyId,
        _span: Span,
        def_id: LocalDefId,
    ) {
        if self.signature_only && def_id == self.root_owner.def_id {
            rustc_hir::intravisit::walk_fn_kind(self, kind);
            rustc_hir::intravisit::walk_fn_decl(self, decl);
            self.scan_signature_headers(body_id);
        } else {
            rustc_hir::intravisit::walk_fn(self, kind, decl, body_id, def_id);
        }
    }

    fn visit_path(&mut self, path: &rustc_hir::Path<'tcx>, _id: HirId) {
        if let Res::Def(_, def_id) = path.res {
            self.check_ref(def_id, path.span);
        }
        rustc_hir::intravisit::walk_path(self, path);
    }

    fn visit_ty(&mut self, t: &'tcx rustc_hir::Ty<'tcx, AmbigArg>) {
        if matches!(
            t.kind,
            TyKind::Path(QPath::TypeRelative(..)) | TyKind::Path(QPath::Resolved(Some(_), _))
        ) {
            self.check_ty_projections(t.as_unambig_ty());
        }
        rustc_hir::intravisit::walk_ty(self, t);
    }

    fn visit_pat(&mut self, pat: &'tcx rustc_hir::Pat<'tcx>) {
        if let Some(typeck) = self.typeck
            && let Some(ty) = typeck.node_type_opt(pat.hir_id)
            && matches!(pat.kind, rustc_hir::PatKind::Binding(..))
        {
            self.check_drop_ty(ty, pat.span, 0);
        }
        rustc_hir::intravisit::walk_pat(self, pat);
    }

    fn visit_pat_expr(&mut self, expr: &'tcx PatExpr<'tcx>) {
        if let PatExprKind::Path(_) = expr.kind {
            self.check_type_dependent(expr.hir_id, expr.span);
        }
        rustc_hir::intravisit::walk_pat_expr(self, expr);
    }

    fn visit_expr(&mut self, expr: &'tcx Expr<'tcx>) {
        // Method calls, overloaded operators, and type-relative paths (`S::f`)
        self.check_type_dependent(expr.hir_id, expr.span);
        if let Some(typeck) = self.typeck {
            if let ExprKind::Path(qpath) = &expr.kind
                && let Res::Def(_, def_id) = typeck.qpath_res(qpath, expr.hir_id)
                && typeck.type_dependent_def(expr.hir_id).is_none()
            {
                // Paths resolved directly (`f::<S>`, `<S as Tr>::f`, lang items like
                // `IntoIterator::into_iter` in `for` loops)
                self.check_ref(def_id, expr.span);
                self.check_instantiation(def_id, typeck.node_args(expr.hir_id), expr.span);
            }
            if let Some(ty) = typeck.node_type_opt(expr.hir_id)
                && !matches!(expr.kind, ExprKind::Path(..))
            {
                // Temporaries are dropped by the trusted code
                self.check_drop_ty(ty, expr.span, 0);
            }
            self.check_adjustments(expr);
        }
        rustc_hir::intravisit::walk_expr(self, expr);
    }
}

struct TrustedItemScanner<'a, 'tcx> {
    ctxt: &'a ContextX<'tcx>,
    policies: &'a HashMap<LocalDefId, EffectiveTrust>,
    errors: Vec<VirErr>,
}

impl<'a, 'tcx> TrustedItemScanner<'a, 'tcx> {
    fn scan_item(&mut self, item: &'tcx Item<'tcx>) {
        let Some(policy) = self.policies.get(&item.owner_id.def_id).copied() else {
            return;
        };
        if !policy.in_trusted_closure() {
            return;
        }
        if matches!(item.kind, ItemKind::Use(..)) {
            return;
        }
        let mut checker = RefChecker::new(
            self.ctxt,
            self.policies,
            item.owner_id,
            policy == EffectiveTrust::TrustedSpec,
        );
        checker.visit_item(item);
        self.errors.append(&mut checker.errors);
    }

    fn scan_impl_item(&mut self, item: &'tcx ImplItem<'tcx>) {
        let Some(policy) = self.policies.get(&item.owner_id.def_id).copied() else {
            return;
        };
        if !policy.in_trusted_closure() {
            return;
        }
        let mut checker = RefChecker::new(
            self.ctxt,
            self.policies,
            item.owner_id,
            policy == EffectiveTrust::TrustedSpec,
        );
        checker.visit_impl_item(item);
        self.errors.append(&mut checker.errors);
    }

    fn scan_trait_item(&mut self, item: &'tcx TraitItem<'tcx>) {
        let Some(policy) = self.policies.get(&item.owner_id.def_id).copied() else {
            return;
        };
        if !policy.in_trusted_closure() {
            return;
        }
        let mut checker = RefChecker::new(
            self.ctxt,
            self.policies,
            item.owner_id,
            policy == EffectiveTrust::TrustedSpec,
        );
        checker.visit_trait_item(item);
        self.errors.append(&mut checker.errors);
    }

    fn scan_foreign_item(&mut self, item: &'tcx ForeignItem<'tcx>) {
        let Some(policy) = self.policies.get(&item.owner_id.def_id).copied() else {
            return;
        };
        if !policy.in_trusted_closure() {
            return;
        }
        let mut checker = RefChecker::new(
            self.ctxt,
            self.policies,
            item.owner_id,
            policy == EffectiveTrust::TrustedSpec,
        );
        checker.visit_foreign_item(item);
        self.errors.append(&mut checker.errors);
    }
}

impl<'a, 'tcx> Visitor<'tcx> for TrustedItemScanner<'a, 'tcx> {
    type NestedFilter = nested_filter::All;

    fn maybe_tcx(&mut self) -> TyCtxt<'tcx> {
        self.ctxt.tcx
    }

    fn visit_item(&mut self, item: &'tcx Item<'tcx>) {
        self.scan_item(item);
        rustc_hir::intravisit::walk_item(self, item);
    }

    fn visit_impl_item(&mut self, item: &'tcx ImplItem<'tcx>) {
        self.scan_impl_item(item);
        rustc_hir::intravisit::walk_impl_item(self, item);
    }

    fn visit_trait_item(&mut self, item: &'tcx TraitItem<'tcx>) {
        self.scan_trait_item(item);
        rustc_hir::intravisit::walk_trait_item(self, item);
    }

    fn visit_foreign_item(&mut self, item: &'tcx ForeignItem<'tcx>) {
        self.scan_foreign_item(item);
        rustc_hir::intravisit::walk_foreign_item(self, item);
    }
}

/// Validate trust attributes and check that trusted local code is closed under references.
pub(crate) fn check_trust<'tcx>(ctxt: &ContextX<'tcx>) -> Vec<VirErr> {
    let tcx = ctxt.tcx;
    let root_module = tcx.hir_root_module();
    let root_owner = tcx.hir_owner_node(rustc_hir::CRATE_OWNER_ID);
    let mut collector = PolicyCollector {
        tcx,
        inherited: InheritedPolicy { trusted: false, untrusted_locked: false },
        policies: HashMap::new(),
        errors: Vec::new(),
    };
    let saved = collector.enter(rustc_hir::CRATE_HIR_ID, rustc_hir::CRATE_OWNER_ID, false);
    collector.visit_mod(root_module, root_owner.span(), rustc_span::def_id::CRATE_MOD_ID);
    collector.inherited = saved;

    let mut errors = collector.errors;
    let policies = collector.policies;
    let mut scanner = TrustedItemScanner { ctxt, policies: &policies, errors: Vec::new() };
    scanner.visit_mod(root_module, root_owner.span(), rustc_span::def_id::CRATE_MOD_ID);
    errors.append(&mut scanner.errors);
    errors.append(&mut check_embedded_verus_modules(ctxt));
    errors.append(&mut check_verus_diagnostic_items(ctxt));
    if errors.is_empty()
        && let Some(path) = &ctxt.cmd_line_args.emit_trust_manifest
        && let Err(mut manifest_errors) = write_tcb_manifest(ctxt, &policies, Path::new(path))
    {
        errors.append(&mut manifest_errors);
    }
    errors
}
