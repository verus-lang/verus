use std::{fmt::Debug, rc::Rc};

use verus_syn::{Attribute, File, Meta, Signature, spanned::Spanned};

use crate::attribution::{CodeKind, ItemAttrExit, LineContent, StateMachineCode, ToCodeKind};
use crate::config::Config;
use crate::stats::FileStats;

pub(crate) struct Visitor<'f> {
    pub(crate) inside_verus_macro_or_verify_or_consider: u64,
    pub(crate) file_stats: &'f mut FileStats,
    pub(crate) in_body: Option<CodeKind>,
    pub(crate) trusted: u64,
    pub(crate) in_proof_directive: u64,
    pub(crate) in_state_machine_macro: u64,
    pub(crate) inside_line_count_ignore_or_external: u64,
    pub(crate) config: Rc<Config>,
}

impl<'f> Visitor<'f> {
    fn active(&self) -> bool {
        self.inside_line_count_ignore_or_external == 0
            && (self.inside_verus_macro_or_verify_or_consider > 0
                || self.config.no_external_by_default)
    }

    #[allow(dead_code)]
    fn mark_kind(&mut self, spanned: &impl Spanned, kind: CodeKind) {
        if self.active() {
            self.file_stats.mark_kind(spanned, kind);
        }
    }

    #[allow(dead_code)]
    fn mark_additional_kind(&mut self, spanned: &impl Spanned, kind: CodeKind) {
        if self.active() {
            self.file_stats.mark_additional_kind(spanned, kind)
        }
    }

    fn mark_content(&mut self, spanned: &impl Spanned, content: LineContent) {
        if self.active() {
            self.file_stats.mark_content(spanned, content);
        }
    }

    fn mark(&mut self, spanned: &(impl Spanned + Debug), kind: CodeKind, content: LineContent) {
        if self.active() {
            self.file_stats.mark(spanned, kind, content);
        }
    }

    fn mark_with_additional_kind(
        &mut self,
        spanned: &impl Spanned,
        kind: CodeKind,
        content: LineContent,
    ) {
        if self.active() {
            self.file_stats.mark_with_additional_kind(spanned, kind, content);
        }
    }

    fn item_attr_enter(&mut self, attrs: &Vec<Attribute>) -> ItemAttrExit {
        let mut exit = ItemAttrExit {
            entered_trusted: false,
            entered_ignore: false,
            entered_verify: false,
            entered_external: false,
            entered_consider: false,
            entered_verus_spec: false,
        };

        for attr in attrs.iter() {
            let mut recognized = false;
            // Each path this attribute refers to; the old-style #[verifier(a, b)] syntax
            // is treated as #[verifier::a] #[verifier::b]
            let paths: Vec<Vec<String>> = match &attr.meta {
                Meta::Path(path) => vec![Self::path_segments(path)],
                Meta::List(meta) if meta.path.is_ident("verus_verify") => {
                    vec![Self::path_segments(&meta.path)]
                }
                Meta::List(meta) if meta.path.is_ident("verifier") => attr
                    .parse_args_with(
                        verus_syn::punctuated::Punctuated::<Meta, verus_syn::Token![,]>::parse_terminated,
                    )
                    .unwrap_or_default()
                    .iter()
                    .filter_map(|m| m.path().get_ident())
                    .map(|ident| vec!["verifier".to_string(), ident.to_string()])
                    .collect(),
                _ => vec![],
            };
            for path in paths.iter() {
                let path: Vec<&str> = path.iter().map(String::as_str).collect();
                match path[..] {
                    ["verus", "trusted"] => {
                        Self::enter(&mut exit.entered_trusted, &mut self.trusted);
                        recognized = true;
                    }
                    ["verus", "line_count", "ignore"] => {
                        Self::enter(
                            &mut exit.entered_ignore,
                            &mut self.inside_line_count_ignore_or_external,
                        );
                        recognized = true;
                    }
                    ["verus", "line_count", "consider"] => {
                        Self::enter(
                            &mut exit.entered_consider,
                            &mut self.inside_verus_macro_or_verify_or_consider,
                        );
                        recognized = true;
                    }
                    ["verus_verify"] | ["verifier", "verify"] => {
                        Self::enter(
                            &mut exit.entered_verify,
                            &mut self.inside_verus_macro_or_verify_or_consider,
                        );
                        recognized = true;
                    }
                    ["verifier", "external"] => {
                        Self::enter(
                            &mut exit.entered_external,
                            &mut self.inside_line_count_ignore_or_external,
                        );
                        recognized = true;
                    }
                    // Assumed rather than verified, thus part of the trusted base.
                    // Not `recognized`: the attribute line itself is still counted
                    // (as a trusted directive).
                    ["verifier", "external_body" | "external_fn_specification"] => {
                        Self::enter(&mut exit.entered_trusted, &mut self.trusted);
                    }
                    _ => {}
                }
            }

            if recognized {
                continue;
            }

            // Treat #[verus_spec(...)] as entering a Verus region so that
            // the enclosed code is considered by the visitor like verus! code.
            if attr.path().segments.first().map(|s| s.ident == "verus_spec").unwrap_or(false) {
                if !exit.entered_verus_spec {
                    self.inside_verus_macro_or_verify_or_consider += 1;
                    exit.entered_verus_spec = true;
                }
                self.mark(&attr, CodeKind::Spec, LineContent::FunctionSpec);
                continue;
            }

            if attr.path().segments.first().map(|x| x.ident == "doc").unwrap_or(false) {
            } else {
                self.mark(
                    &attr,
                    self.mode_or_trusted(CodeKind::Directives),
                    LineContent::Directive,
                );
            }
        }
        exit
    }

    fn path_segments(path: &verus_syn::Path) -> Vec<String> {
        path.segments.iter().map(|s| s.ident.to_string()).collect()
    }

    /// Increment `counter` the first time an item enters a region
    fn enter(entered: &mut bool, counter: &mut u64) {
        if !*entered {
            *counter += 1;
            *entered = true;
        }
    }

    fn fn_code_kind(&self, kind: CodeKind) -> CodeKind {
        if self.in_state_machine_macro > 0 { kind.join_prefer_left(CodeKind::Spec) } else { kind }
    }

    fn mode_or_trusted(&self, kind: CodeKind) -> CodeKind {
        if self.trusted > 0 { CodeKind::Trusted } else { kind }
    }

    fn handle_signature(
        &mut self,
        content_code_kind: CodeKind,
        code_kind: CodeKind,
        sig: &Signature,
    ) {
        self.mark(&sig, code_kind, LineContent::Signature(content_code_kind));
        if code_kind != CodeKind::Spec {
            if let Some(requires) = &sig.spec.requires {
                self.mark(
                    requires,
                    self.mode_or_trusted(CodeKind::Spec),
                    LineContent::FunctionSpec,
                );
            }
            if let Some(ensures) = &sig.spec.ensures {
                self.mark(ensures, self.mode_or_trusted(CodeKind::Spec), LineContent::FunctionSpec);
            }
            if let Some(decreases) = &sig.spec.decreases {
                self.mark(
                    decreases,
                    self.mode_or_trusted(CodeKind::Spec),
                    LineContent::FunctionSpec,
                );
            }
            if let Some(recommends) = &sig.spec.recommends {
                self.mark(
                    recommends,
                    self.mode_or_trusted(CodeKind::Spec),
                    LineContent::FunctionSpec,
                );
            }
            if let Some(default_ensures) = &sig.spec.default_ensures {
                self.mark(
                    default_ensures,
                    self.mode_or_trusted(CodeKind::Spec),
                    LineContent::FunctionSpec,
                );
            }
            if let Some(returns) = &sig.spec.returns {
                self.mark(returns, self.mode_or_trusted(CodeKind::Spec), LineContent::FunctionSpec);
            }
            // `opens_invariants ..`
            if let Some(invariants) = &sig.spec.invariants {
                self.mark(
                    invariants,
                    self.mode_or_trusted(CodeKind::Spec),
                    LineContent::FunctionSpec,
                );
            }
            // `no_unwind ..`
            if let Some(unwind) = &sig.spec.unwind {
                self.mark(unwind, self.mode_or_trusted(CodeKind::Spec), LineContent::FunctionSpec);
            }
            // `atomically (au) { ... requires ... ensures ... }`: the specification of
            // an atomic update, i.e. part of the function's contract
            if let Some(atomic_spec) = &sig.spec.atomic_spec {
                self.mark(
                    atomic_spec,
                    self.mode_or_trusted(CodeKind::Spec),
                    LineContent::FunctionSpec,
                );
            }
        }
        // In a spec function everything is spec, so `Ghost`/`Tracked` add nothing
        if content_code_kind != CodeKind::Spec {
            for p in &sig.inputs {
                match &p.kind {
                    verus_syn::FnArgKind::Receiver(_) => (),
                    verus_syn::FnArgKind::Typed(pt) => self.mark_ghost_types(&pt.ty),
                }
            }
        }
        // Only exec functions mix ghost and non-ghost return values
        if content_code_kind == CodeKind::Exec {
            if let verus_syn::ReturnType::Type(_, _, _, ty) = &sig.output {
                self.mark_ghost_types(ty);
            }
        }
    }

    /// If `name` is `Ghost` or `Tracked`, the kind of the wrapped value
    /// (inside a spec function, everything is spec)
    fn ghost_wrapper_kind(&self, name: &str) -> Option<CodeKind> {
        match name {
            "Ghost" | "Tracked" if self.in_body == Some(CodeKind::Spec) => {
                Some(self.mode_or_trusted(CodeKind::Spec))
            }
            "Ghost" | "Tracked" => Some(self.mode_or_trusted(CodeKind::Proof)),
            _ => None,
        }
    }

    fn single_segment(path: &verus_syn::Path) -> Option<String> {
        (path.segments.len() == 1).then(|| path.segments[0].ident.to_string())
    }

    /// Mark every `Ghost<..>` / `Tracked<..>` occurring in a parameter or return type,
    /// including inside tuples and references, e.g. `(Vec<u64>, Tracked<&mut Perm>)`
    fn mark_ghost_types(&mut self, ty: &verus_syn::Type) {
        match ty {
            verus_syn::Type::Path(path) => {
                if let Some(kind) =
                    Self::single_segment(&path.path).and_then(|c| self.ghost_wrapper_kind(&c))
                {
                    self.mark_additional_kind(ty, kind);
                }
            }
            verus_syn::Type::Tuple(t) => {
                for elem in &t.elems {
                    self.mark_ghost_types(elem);
                }
            }
            verus_syn::Type::Reference(r) => self.mark_ghost_types(&r.elem),
            verus_syn::Type::Paren(p) => self.mark_ghost_types(&p.elem),
            _ => (),
        }
    }

    /// Macros that open an invariant or atomic update, e.g.
    /// `open_atomic_invariant!(&inv => x => { body })`. Their body is ordinary
    /// (exec or proof) code that must be visited; the opening itself is ghost.
    fn is_invariant_opening_macro(name: &str) -> bool {
        matches!(
            name,
            "open_atomic_invariant"
                | "open_local_invariant"
                | "open_atomic_invariant_in_proof"
                | "open_local_invariant_in_proof"
                | "open_atomic_update"
                | "open_atomic_update_in_proof"
                | "try_open_atomic_update"
                | "try_open_atomic_update_in_proof"
        )
    }
}

impl<'ast, 'f> verus_syn::visit::Visit<'ast> for Visitor<'f> {
    fn visit_assert(&mut self, i: &'ast verus_syn::Assert) {
        self.in_proof_directive += 1;
        self.mark(i, self.mode_or_trusted(CodeKind::Proof), LineContent::ProofDirective);
        verus_syn::visit::visit_assert(self, i);
        self.in_proof_directive -= 1;
    }

    fn visit_assert_forall(&mut self, i: &'ast verus_syn::AssertForall) {
        self.in_proof_directive += 1;
        self.mark(i, self.mode_or_trusted(CodeKind::Proof), LineContent::ProofDirective);
        verus_syn::visit::visit_assert_forall(self, i);
        self.in_proof_directive -= 1;
    }

    fn visit_assume(&mut self, i: &'ast verus_syn::Assume) {
        self.in_proof_directive += 1;
        // An assumption is unverified, so the line is part of the trusted base
        self.mark(i, CodeKind::Trusted, LineContent::Assumption);
        verus_syn::visit::visit_assume(self, i);
        self.in_proof_directive -= 1;
    }

    #[allow(unreachable_code)]
    fn visit_data(&mut self, _i: &'ast verus_syn::Data) {
        panic!("data unsupported");
        verus_syn::visit::visit_data(self, _i);
    }

    fn visit_decreases(&mut self, i: &'ast verus_syn::Decreases) {
        // self.mark(i, self.mode_or_trusted(CodeKind::Spec), LineContent::FunctionSpec);
        verus_syn::visit::visit_decreases(self, i);
    }

    fn visit_ensures(&mut self, i: &'ast verus_syn::Ensures) {
        // self.mark(i, self.mode_or_trusted(CodeKind::Spec), LineContent::FunctionSpec);
        verus_syn::visit::visit_ensures(self, i);
    }

    fn visit_block(&mut self, i: &'ast verus_syn::Block) {
        if let Some(content_code_kind) = self.in_body {
            if self.in_proof_directive == 0 {
                self.mark(
                    &i,
                    self.mode_or_trusted(content_code_kind),
                    LineContent::Code(content_code_kind),
                )
            }
        }
        verus_syn::visit::visit_block(self, i);
    }

    fn visit_expr(&mut self, i: &'ast verus_syn::Expr) {
        if let Some(content_code_kind) = self.in_body {
            if self.in_proof_directive == 0 {
                self.mark(
                    &i,
                    self.mode_or_trusted(content_code_kind),
                    LineContent::Code(content_code_kind),
                );
            }
        }
        let entered_proof_directive = match i {
            verus_syn::Expr::Unary(verus_syn::ExprUnary {
                op: verus_syn::UnOp::Proof(..),
                attrs: _,
                expr,
            }) => {
                self.mark(expr, self.mode_or_trusted(CodeKind::Proof), LineContent::ProofBlock);
                self.in_proof_directive += 1;
                true
            }
            _ => false,
        };
        verus_syn::visit::visit_expr(self, i);
        if entered_proof_directive {
            self.in_proof_directive -= 1;
        }
    }

    fn visit_expr_block(&mut self, i: &'ast verus_syn::ExprBlock) {
        verus_syn::visit::visit_expr_block(self, i);
    }

    fn visit_expr_call(&mut self, i: &'ast verus_syn::ExprCall) {
        if let verus_syn::Expr::Path(path) = &*i.func {
            // admit() is unverified, so the line is part of the trusted base
            if i.args.is_empty() && path.path.segments.last().is_some_and(|s| s.ident == "admit") {
                self.mark(i, CodeKind::Trusted, LineContent::Assumption);
                return;
            }
        }
        // Ghost / Tracked ?
        if let verus_syn::Expr::Path(path) = &*i.func {
            if let Some(wrapper_code_kind) =
                Self::single_segment(&path.path).and_then(|c| self.ghost_wrapper_kind(&c))
            {
                self.mark_with_additional_kind(
                    i,
                    wrapper_code_kind,
                    LineContent::GhostTracked(wrapper_code_kind),
                );
                return;
            }
        }
        verus_syn::visit::visit_expr_call(self, i);
    }

    fn visit_expr_closure(&mut self, i: &'ast verus_syn::ExprClosure) {
        // A closure's `requires` / `ensures` are its contract, classified like a
        // function's. They are marked here and not visited, so that `visit_expr`
        // does not re-mark them with the mode of the enclosing body.
        if let Some(requires) = &i.requires {
            self.mark(requires, self.mode_or_trusted(CodeKind::Spec), LineContent::FunctionSpec);
        }
        if let Some(ensures) = &i.ensures {
            self.mark(ensures, self.mode_or_trusted(CodeKind::Spec), LineContent::FunctionSpec);
        }
        // As for function signatures, `Ghost`/`Tracked` parameter and return types
        // add a ghost kind to their lines (nothing to add inside spec code)
        if self.in_body.is_some_and(|k| k != CodeKind::Spec) {
            for arg in &i.inputs {
                if let verus_syn::Pat::Type(pt) = &arg.pat {
                    self.mark_ghost_types(&pt.ty);
                }
            }
            if let verus_syn::ReturnType::Type(_, _, _, ty) = &i.output {
                self.mark_ghost_types(ty);
            }
        }
        for it in &i.attrs {
            self.visit_attribute(it);
        }
        for arg in &i.inputs {
            self.visit_closure_arg(arg);
        }
        self.visit_return_type(&i.output);
        for it in &i.inner_attrs {
            self.visit_attribute(it);
        }
        self.visit_expr(&i.body);
    }

    fn visit_atomically_block(&mut self, i: &'ast verus_syn::AtomicallyBlock) {
        // `f(..) atomically |update| { .. }` (optionally `atomically loop`, with
        // invariants) is erased entirely: the block is ghost code, so it is proof,
        // and its invariants are proof directives as for ordinary loops.
        self.mark(i, self.mode_or_trusted(CodeKind::Proof), LineContent::ProofBlock);
        if let Some(it) = &i.invariant_except_breaks {
            self.mark(it, self.mode_or_trusted(CodeKind::Proof), LineContent::ProofDirective);
        }
        if let Some(it) = &i.invariants {
            self.mark(it, self.mode_or_trusted(CodeKind::Proof), LineContent::ProofDirective);
        }
        if let Some(it) = &i.ensures {
            self.mark(it, self.mode_or_trusted(CodeKind::Proof), LineContent::ProofDirective);
        }
        self.in_proof_directive += 1;
        self.visit_block(&i.body);
        self.in_proof_directive -= 1;
    }

    fn visit_expr_loop(&mut self, i: &'ast verus_syn::ExprLoop) {
        for it in &i.attrs {
            self.visit_attribute(it);
        }
        if let Some(decreases) = &i.decreases {
            self.mark(
                decreases,
                self.mode_or_trusted(CodeKind::Proof),
                LineContent::ProofDirective,
            );
        }
        if let Some(invariant_except_break) = &i.invariant_except_break {
            self.mark(
                &invariant_except_break,
                self.mode_or_trusted(CodeKind::Proof),
                LineContent::ProofDirective,
            );
        }
        if let Some(invariant) = &i.invariant {
            self.mark(
                &invariant,
                self.mode_or_trusted(CodeKind::Proof),
                LineContent::ProofDirective,
            );
        }
        if let Some(invariant_ensures) = &i.invariant_ensures {
            self.mark(
                &invariant_ensures,
                self.mode_or_trusted(CodeKind::Proof),
                LineContent::ProofDirective,
            );
        }
        if let Some(ensures) = &i.ensures {
            self.mark(&ensures, self.mode_or_trusted(CodeKind::Proof), LineContent::ProofDirective);
        }
        self.visit_block(&i.body);
    }

    fn visit_expr_while(&mut self, i: &'ast verus_syn::ExprWhile) {
        for it in &i.attrs {
            self.visit_attribute(it);
        }
        if let Some(decreases) = &i.decreases {
            self.mark(
                decreases,
                self.mode_or_trusted(CodeKind::Proof),
                LineContent::ProofDirective,
            );
        }
        if let Some(invariant_except_break) = &i.invariant_except_break {
            self.mark(
                &invariant_except_break,
                self.mode_or_trusted(CodeKind::Proof),
                LineContent::ProofDirective,
            );
        }
        if let Some(invariant) = &i.invariant {
            self.mark(
                &invariant,
                self.mode_or_trusted(CodeKind::Proof),
                LineContent::ProofDirective,
            );
        }
        if let Some(invariant_ensures) = &i.invariant_ensures {
            self.mark(
                &invariant_ensures,
                self.mode_or_trusted(CodeKind::Proof),
                LineContent::ProofDirective,
            );
        }
        if let Some(ensures) = &i.ensures {
            self.mark(&ensures, self.mode_or_trusted(CodeKind::Proof), LineContent::ProofDirective);
        }
        self.visit_expr(&i.cond);
        self.visit_block(&i.body);
    }

    fn visit_expr_for_loop(&mut self, i: &'ast verus_syn::ExprForLoop) {
        for it in &i.attrs {
            self.visit_attribute(it);
        }
        if let Some(decreases) = &i.decreases {
            self.mark(
                decreases,
                self.mode_or_trusted(CodeKind::Proof),
                LineContent::ProofDirective,
            );
        }
        if let Some(invariant) = &i.invariant {
            self.mark(
                &invariant,
                self.mode_or_trusted(CodeKind::Proof),
                LineContent::ProofDirective,
            );
        }
        self.visit_expr(&i.expr);
        self.visit_block(&i.body);
    }

    fn visit_impl_item_fn(&mut self, i: &'ast verus_syn::ImplItemFn) {
        let content_code_kind = i.sig.mode.to_code_kind();
        let exit = self.item_attr_enter(&i.attrs);
        let code_kind = self.mode_or_trusted(content_code_kind);
        // self.mark(&i.block, code_kind, LineContent::Code(content_code_kind));
        self.mark_content(&i.block, LineContent::Body(content_code_kind));
        self.handle_signature(content_code_kind, code_kind, &i.sig);
        self.in_body = Some(content_code_kind);
        self.visit_block(&i.block);
        self.in_body = None;
        exit.exit(self);
    }

    fn visit_item(&mut self, i: &'ast verus_syn::Item) {
        match i {
            verus_syn::Item::Impl(_) => {
                self.mark_content(i, LineContent::Impl);
            }
            _ => (),
        }
        verus_syn::visit::visit_item(self, i);
    }

    fn visit_assume_specification(&mut self, i: &'ast verus_syn::AssumeSpecification) {
        let exit = self.item_attr_enter(&i.attrs);
        // An assume_specification is an unverified axiom about an external function
        self.trusted += 1;
        self.mark(i, CodeKind::Trusted, LineContent::FunctionSpec);
        verus_syn::visit::visit_assume_specification(self, i);
        self.trusted -= 1;
        exit.exit(self);
    }

    fn visit_item_const(&mut self, i: &'ast verus_syn::ItemConst) {
        let exit = self.item_attr_enter(&i.attrs);
        self.mark(
            i,
            self.mode_or_trusted(i.mode.to_code_kind()),
            LineContent::Const(i.mode.to_code_kind()),
        );
        verus_syn::visit::visit_item_const(self, i);
        exit.exit(self);
    }

    fn visit_item_enum(&mut self, i: &'ast verus_syn::ItemEnum) {
        let exit = self.item_attr_enter(&i.attrs);
        self.mark(&i, self.mode_or_trusted(i.mode.to_code_kind()), LineContent::DatatypeDecl);
        verus_syn::visit::visit_item_enum(self, i);
        exit.exit(self);
    }

    fn visit_item_extern_crate(&mut self, i: &'ast verus_syn::ItemExternCrate) {
        let exit = self.item_attr_enter(&i.attrs);
        verus_syn::visit::visit_item_extern_crate(self, i);
        exit.exit(self);
    }

    fn visit_item_fn(&mut self, i: &'ast verus_syn::ItemFn) {
        let exit = self.item_attr_enter(&i.attrs);
        let content_code_kind = self.fn_code_kind(i.sig.mode.to_code_kind());
        let code_kind = self.mode_or_trusted(content_code_kind);
        // self.mark(&i.block, code_kind, LineContent::Code(content_code_kind));
        self.mark_content(&i.block, LineContent::Body(content_code_kind));
        self.handle_signature(content_code_kind, code_kind, &i.sig);
        self.in_body = Some(content_code_kind);
        self.visit_block(&i.block);
        self.in_body = None;
        exit.exit(self);
    }

    fn visit_item_foreign_mod(&mut self, i: &'ast verus_syn::ItemForeignMod) {
        let exit = self.item_attr_enter(&i.attrs);
        verus_syn::visit::visit_item_foreign_mod(self, i);
        exit.exit(self);
    }

    fn visit_item_impl(&mut self, i: &'ast verus_syn::ItemImpl) {
        let exit = self.item_attr_enter(&i.attrs);
        verus_syn::visit::visit_item_impl(self, i);
        exit.exit(self);
    }

    fn visit_item_macro(&mut self, i: &'ast verus_syn::ItemMacro) {
        verus_syn::visit::visit_item_macro(self, i);
    }

    fn visit_item_mod(&mut self, i: &'ast verus_syn::ItemMod) {
        let exit = self.item_attr_enter(&i.attrs);
        if i.content.is_none() {
            self.mark(&i, CodeKind::Directives, LineContent::Directive);
        }
        verus_syn::visit::visit_item_mod(self, i);
        exit.exit(self);
    }

    fn visit_item_static(&mut self, i: &'ast verus_syn::ItemStatic) {
        let exit = self.item_attr_enter(&i.attrs);
        verus_syn::visit::visit_item_static(self, i);
        exit.exit(self);
    }

    fn visit_item_struct(&mut self, i: &'ast verus_syn::ItemStruct) {
        let exit = self.item_attr_enter(&i.attrs);
        self.mark(&i, self.mode_or_trusted(i.mode.to_code_kind()), LineContent::DatatypeDecl);
        verus_syn::visit::visit_item_struct(self, i);
        exit.exit(self);
    }

    fn visit_item_trait(&mut self, i: &'ast verus_syn::ItemTrait) {
        let exit = self.item_attr_enter(&i.attrs);
        self.mark_content(&i, LineContent::Trait);
        if self.trusted > 0 {
            self.mark_kind(&i, CodeKind::Trusted);
        }
        verus_syn::visit::visit_item_trait(self, i);
        exit.exit(self);
    }

    fn visit_field(&mut self, i: &'ast verus_syn::Field) {
        if let verus_syn::Type::Path(path) = &i.ty {
            if let Some(wrapper_code_kind) =
                Self::single_segment(&path.path).and_then(|c| self.ghost_wrapper_kind(&c))
            {
                self.mark(i, wrapper_code_kind, LineContent::GhostTracked(wrapper_code_kind));
                return;
            }
        }
        verus_syn::visit::visit_field(self, i);
    }

    fn visit_item_trait_alias(&mut self, i: &'ast verus_syn::ItemTraitAlias) {
        let exit = self.item_attr_enter(&i.attrs);
        verus_syn::visit::visit_item_trait_alias(self, i);
        exit.exit(self);
    }

    fn visit_item_type(&mut self, i: &'ast verus_syn::ItemType) {
        let exit = self.item_attr_enter(&i.attrs);
        verus_syn::visit::visit_item_type(self, i);
        exit.exit(self);
    }

    fn visit_item_use(&mut self, i: &'ast verus_syn::ItemUse) {
        let exit = self.item_attr_enter(&i.attrs);
        verus_syn::visit::visit_item_use(self, i);
        exit.exit(self);
    }

    fn visit_label(&mut self, i: &'ast verus_syn::Label) {
        verus_syn::visit::visit_label(self, i);
    }

    fn visit_lifetime(&mut self, i: &'ast verus_syn::Lifetime) {
        verus_syn::visit::visit_lifetime(self, i);
    }

    fn visit_lit(&mut self, i: &'ast verus_syn::Lit) {
        verus_syn::visit::visit_lit(self, i);
    }

    fn visit_lit_bool(&mut self, i: &'ast verus_syn::LitBool) {
        verus_syn::visit::visit_lit_bool(self, i);
    }

    fn visit_lit_byte(&mut self, i: &'ast verus_syn::LitByte) {
        verus_syn::visit::visit_lit_byte(self, i);
    }

    fn visit_lit_byte_str(&mut self, i: &'ast verus_syn::LitByteStr) {
        verus_syn::visit::visit_lit_byte_str(self, i);
    }

    fn visit_lit_char(&mut self, i: &'ast verus_syn::LitChar) {
        verus_syn::visit::visit_lit_char(self, i);
    }

    fn visit_lit_float(&mut self, i: &'ast verus_syn::LitFloat) {
        verus_syn::visit::visit_lit_float(self, i);
    }

    fn visit_lit_int(&mut self, i: &'ast verus_syn::LitInt) {
        verus_syn::visit::visit_lit_int(self, i);
    }

    fn visit_lit_str(&mut self, i: &'ast verus_syn::LitStr) {
        verus_syn::visit::visit_lit_str(self, i);
    }

    fn visit_local(&mut self, i: &'ast verus_syn::Local) {
        if i.ghost.is_some() || i.tracked.is_some() {
            self.mark(i, self.mode_or_trusted(CodeKind::Proof), LineContent::ProofBinding);
        }
        verus_syn::visit::visit_local(self, i);
    }

    fn visit_macro(&mut self, i: &'ast verus_syn::Macro) {
        let mut entered_state_machine_macro = false;
        let mut entered_struct_with_invariants = false;
        let outer_last_segment = i.path.segments.last().map(|s| s.ident.to_string());
        if outer_last_segment == Some("macro_rules".into()) {
            self.mark(i, self.mode_or_trusted(CodeKind::Definitions), LineContent::MacroDefinition);
        } else if outer_last_segment == Some("verus".into()) {
            let source_toks = &i.tokens;
            let macro_content: File = verus_syn::parse2(source_toks.clone())
                .map_err(|e| {
                    dbg!(&e.span().start(), &e.span().end());
                    format!("failed to parse file macro contents: {} {:?}", e, e.span())
                })
                .expect("unexpected verus! macro content");
            self.inside_verus_macro_or_verify_or_consider += 1;
            self.visit_file(&macro_content);
            self.inside_verus_macro_or_verify_or_consider -= 1;
        } else if outer_last_segment == Some("tokenized_state_machine".into())
            || outer_last_segment == Some("state_machine".into())
        {
            // self.mark(
            //     i,
            //     self.mode_or_trusted(CodeKind::Spec),
            //     LineContent::StateMachine(StateMachineCode::NameAndFields),
            // );
            entered_state_machine_macro = true;
            self.inside_verus_macro_or_verify_or_consider += 1;
            self.in_state_machine_macro += 1;
            use proc_macro2::TokenTree;
            for tok in i.tokens.clone() {
                match tok {
                    TokenTree::Group(g) => {
                        let mut g_stream = g.stream().into_iter().peekable();
                        if !(g.delimiter() == proc_macro2::Delimiter::Brace
                            && g_stream.next().map(|t| t.to_string()) == Some("fields".into()))
                        {
                            continue;
                        }
                        if let Some(fields_g) = g_stream.next() {
                            if let TokenTree::Group(g) = fields_g {
                                self.mark(
                                    &g,
                                    self.mode_or_trusted(CodeKind::Spec),
                                    LineContent::StateMachine(StateMachineCode::NameAndFields),
                                );
                            } else {
                                continue;
                            }
                        } else {
                            continue;
                        }
                        // let mut next_t = g_stream.next();
                        let content_as_file: Option<verus_syn::File> =
                            verus_syn::parse2(proc_macro2::TokenStream::from_iter(g_stream)).ok();
                        if let Some(content_as_file) = content_as_file {
                            // self.visit_file(&content_as_file);
                            for item in content_as_file.items {
                                match item {
                                    verus_syn::Item::Macro(m) => {
                                        let last_segment =
                                            m.mac.path.segments.last().map(|s| s.ident.to_string());
                                        if last_segment == Some("transition".into())
                                            || last_segment == Some("init".into())
                                        {
                                            self.mark(
                                                &m,
                                                self.mode_or_trusted(CodeKind::Spec),
                                                LineContent::StateMachine(
                                                    StateMachineCode::Transition,
                                                ),
                                            );
                                        } else if last_segment == Some("property".into()) {
                                            self.mark(
                                                &m,
                                                self.mode_or_trusted(CodeKind::Spec),
                                                LineContent::StateMachine(
                                                    StateMachineCode::Property,
                                                ),
                                            );
                                        }
                                    }
                                    _ => self.visit_item(&item),
                                }
                            }
                        }
                    }
                    TokenTree::Ident(ident) => {
                        self.mark(
                            &ident,
                            self.mode_or_trusted(CodeKind::Spec),
                            LineContent::StateMachine(StateMachineCode::NameAndFields),
                        );
                    }
                    TokenTree::Punct(_) => (),
                    TokenTree::Literal(_) => (),
                }
            }
        } else if outer_last_segment == Some("struct_with_invariants".into()) {
            entered_struct_with_invariants = true;
            self.inside_verus_macro_or_verify_or_consider += 1;

            let mut found_braced_group = false;
            let mut tokens_here = i.tokens.clone().into_iter();
            let s = proc_macro2::TokenStream::from_iter(tokens_here.by_ref().take_while(|t| {
                match t {
                    proc_macro2::TokenTree::Group(g) => {
                        if g.delimiter() == proc_macro2::Delimiter::Brace {
                            found_braced_group = true;
                            return true;
                        }
                    }
                    _ => (),
                }
                !found_braced_group
            }));
            let content_as_file: Option<verus_syn::File> = verus_syn::parse2(s).ok();
            if let Some(content_as_file) = content_as_file {
                for item in content_as_file.items {
                    self.visit_item(&item);
                }
            }
            for tok in tokens_here {
                self.mark(
                    &tok.span(),
                    CodeKind::Spec,
                    LineContent::StateMachine(StateMachineCode::StructWithInvariantBody),
                );
            }
        } else if outer_last_segment == Some("proof".into())
            || outer_last_segment == Some("proof_decl".into())
            || outer_last_segment == Some("proof_with".into())
        {
            self.mark(i, self.mode_or_trusted(CodeKind::Proof), LineContent::ProofBlock);
        } else if outer_last_segment.as_deref().is_some_and(Self::is_invariant_opening_macro) {
            // The body is the last brace-delimited group; visit it like any other block.
            // Everything before it (the invariant/atomic update and the binder) is ghost.
            let body = i.tokens.clone().into_iter().filter_map(|tok| match tok {
                proc_macro2::TokenTree::Group(g)
                    if g.delimiter() == proc_macro2::Delimiter::Brace =>
                {
                    Some(g)
                }
                _ => None,
            });
            if let Some(body) = body.last() {
                let body_start = body.span().start();
                let block: Option<verus_syn::Block> =
                    verus_syn::parse2(proc_macro2::TokenTree::Group(body).into()).ok();
                // Does the head (`open_..!(inv => x => {`) share a line with other code,
                // e.g. `let r = open_..!(..)` or a body on the same line?
                let head_shares_line = {
                    let path_start = i.path.span().start();
                    let before_path: String = path_start
                        .line
                        .checked_sub(1)
                        .and_then(|l| self.file_stats.lines.get(l))
                        .map(|l| l.text.chars().take(path_start.column).collect())
                        .unwrap_or_default();
                    let body_on_head_line = block
                        .as_ref()
                        .and_then(|b| b.stmts.first())
                        .is_some_and(|s| s.span().start().line == body_start.line);
                    !before_path.trim().is_empty() || body_on_head_line
                };
                if let Some(block) = &block {
                    self.visit_block(block);
                }
                // After visiting the body, so that the opening line ends up as proof
                // (visit_block marks the whole block, including the line with `{`)
                if self.in_body.is_some() && self.in_proof_directive == 0 {
                    let head = i.tokens.clone().into_iter().filter(|tok| {
                        let start = tok.span().start();
                        (start.line, start.column) < (body_start.line, body_start.column)
                    });
                    let kind = self.mode_or_trusted(CodeKind::Proof);
                    for tok in head {
                        if head_shares_line {
                            self.mark_with_additional_kind(
                                &tok.span(),
                                kind,
                                LineContent::ProofBlock,
                            );
                        } else {
                            self.mark(&tok.span(), kind, LineContent::ProofBlock);
                        }
                    }
                    // Likewise the closing line, if it only closes the macro (e.g. `});`)
                    let close = match &i.delimiter {
                        verus_syn::MacroDelimiter::Paren(d) => d.span.close(),
                        verus_syn::MacroDelimiter::Brace(d) => d.span.close(),
                        verus_syn::MacroDelimiter::Bracket(d) => d.span.close(),
                    };
                    let close_line_only_closes = close
                        .start()
                        .line
                        .checked_sub(1)
                        .and_then(|l| self.file_stats.lines.get(l))
                        .is_some_and(|l| {
                            l.text.trim().chars().all(|c| matches!(c, '}' | ')' | ';' | ','))
                        });
                    if close_line_only_closes && close.start().line != body_start.line {
                        self.mark(&close, kind, LineContent::ProofBlock);
                    }
                }
            }
        } else if outer_last_segment == Some("atomic_with_ghost".into())
            || outer_last_segment == Some("my_atomic_with_ghost".into())
        // for mem allocator
        {
            let mut tokens_here = i.tokens.clone().into_iter();
            for tok in proc_macro2::TokenStream::from_iter(
                tokens_here.by_ref().take_while(|t| t.to_string() != ";"),
            ) {
                self.mark(&tok.span(), CodeKind::Exec, LineContent::Atomic);
            }
            for tok in tokens_here {
                self.mark(&tok.span(), CodeKind::Proof, LineContent::Atomic);
            }
        } else if outer_last_segment == Some("tld_get_mut".into())
            || outer_last_segment == Some("page_get_mut_inner".into())
            || outer_last_segment == Some("unused_page_get_mut_prev".into())
            || outer_last_segment == Some("unused_page_get_mut_inner".into())
            || outer_last_segment == Some("unused_page_get_mut_next".into())
            || outer_last_segment == Some("unused_page_get_mut_count".into())
            || outer_last_segment == Some("unused_page_get_mut".into())
            || outer_last_segment == Some("used_page_get_mut_prev".into())
            || outer_last_segment == Some("heap_get_pages".into())
            || outer_last_segment == Some("heap_get_pages_free_direct".into())
            || outer_last_segment == Some("used_page_get_mut_next".into())
            || outer_last_segment == Some("segment_get_mut_main".into())
            || outer_last_segment == Some("segment_get_mut_main2".into())
            || outer_last_segment == Some("segment_get_mut_local".into())
        {
            for tok in i.tokens.clone().into_iter() {
                match tok.clone() {
                    proc_macro2::TokenTree::Group(g) => {
                        if g.delimiter() == proc_macro2::Delimiter::Brace {
                            let content_as_block: Option<verus_syn::Block> =
                                verus_syn::parse2(tok.into()).ok();
                            if let Some(content_as_block) = content_as_block {
                                self.visit_block(&content_as_block);
                            }
                        }
                    }
                    _ => (),
                }
            }
        }
        verus_syn::visit::visit_macro(self, i);
        if entered_state_machine_macro {
            self.in_state_machine_macro -= 1;
            self.inside_verus_macro_or_verify_or_consider -= 1;
        }
        if entered_struct_with_invariants {
            self.inside_verus_macro_or_verify_or_consider -= 1;
        }
    }

    fn visit_attribute(&mut self, i: &'ast verus_syn::Attribute) {
        if i.path().segments.first().map(|s| s.ident == "verus_spec").unwrap_or(false) {
            self.mark(i, CodeKind::Proof, LineContent::ProofDirective);
        }
        verus_syn::visit::visit_attribute(self, i);
    }

    fn visit_macro_delimiter(&mut self, i: &'ast verus_syn::MacroDelimiter) {
        verus_syn::visit::visit_macro_delimiter(self, i);
    }

    fn visit_member(&mut self, i: &'ast verus_syn::Member) {
        verus_syn::visit::visit_member(self, i);
    }

    fn visit_meta(&mut self, i: &'ast verus_syn::Meta) {
        verus_syn::visit::visit_meta(self, i);
    }

    fn visit_meta_list(&mut self, i: &'ast verus_syn::MetaList) {
        verus_syn::visit::visit_meta_list(self, i);
    }

    fn visit_meta_name_value(&mut self, i: &'ast verus_syn::MetaNameValue) {
        verus_syn::visit::visit_meta_name_value(self, i);
    }

    fn visit_mode(&mut self, i: &'ast verus_syn::Mode) {
        verus_syn::visit::visit_mode(self, i);
    }

    fn visit_mode_exec(&mut self, i: &'ast verus_syn::ModeExec) {
        verus_syn::visit::visit_mode_exec(self, i);
    }

    fn visit_mode_ghost(&mut self, i: &'ast verus_syn::ModeGhost) {
        verus_syn::visit::visit_mode_ghost(self, i);
    }

    fn visit_mode_proof(&mut self, i: &'ast verus_syn::ModeProof) {
        verus_syn::visit::visit_mode_proof(self, i);
    }

    fn visit_mode_spec(&mut self, i: &'ast verus_syn::ModeSpec) {
        verus_syn::visit::visit_mode_spec(self, i);
    }

    fn visit_mode_spec_checked(&mut self, i: &'ast verus_syn::ModeSpecChecked) {
        verus_syn::visit::visit_mode_spec_checked(self, i);
    }

    fn visit_mode_tracked(&mut self, i: &'ast verus_syn::ModeTracked) {
        verus_syn::visit::visit_mode_tracked(self, i);
    }

    fn visit_open(&mut self, i: &'ast verus_syn::Open) {
        verus_syn::visit::visit_open(self, i);
    }

    fn visit_open_restricted(&mut self, i: &'ast verus_syn::OpenRestricted) {
        verus_syn::visit::visit_open_restricted(self, i);
    }

    fn visit_parenthesized_generic_arguments(
        &mut self,
        i: &'ast verus_syn::ParenthesizedGenericArguments,
    ) {
        verus_syn::visit::visit_parenthesized_generic_arguments(self, i);
    }

    fn visit_pat(&mut self, i: &'ast verus_syn::Pat) {
        verus_syn::visit::visit_pat(self, i);
    }

    fn visit_pat_ident(&mut self, i: &'ast verus_syn::PatIdent) {
        verus_syn::visit::visit_pat_ident(self, i);
    }

    fn visit_pat_or(&mut self, i: &'ast verus_syn::PatOr) {
        verus_syn::visit::visit_pat_or(self, i);
    }

    fn visit_pat_slice(&mut self, i: &'ast verus_syn::PatSlice) {
        verus_syn::visit::visit_pat_slice(self, i);
    }

    fn visit_pat_struct(&mut self, i: &'ast verus_syn::PatStruct) {
        verus_syn::visit::visit_pat_struct(self, i);
    }

    fn visit_pat_tuple(&mut self, i: &'ast verus_syn::PatTuple) {
        verus_syn::visit::visit_pat_tuple(self, i);
    }

    fn visit_pat_tuple_struct(&mut self, i: &'ast verus_syn::PatTupleStruct) {
        // `let Tracked(x) = e;` / `let (v, Tracked(perm)) = f();` bind ghost values in
        // exec code (in spec and proof code, every binding is already ghost)
        if self.in_body == Some(CodeKind::Exec) {
            if let Some(kind) =
                Self::single_segment(&i.path).and_then(|c| self.ghost_wrapper_kind(&c))
            {
                self.mark_additional_kind(i, kind);
            }
        }
        verus_syn::visit::visit_pat_tuple_struct(self, i);
    }

    fn visit_pat_type(&mut self, i: &'ast verus_syn::PatType) {
        verus_syn::visit::visit_pat_type(self, i);
    }

    fn visit_pat_wild(&mut self, i: &'ast verus_syn::PatWild) {
        verus_syn::visit::visit_pat_wild(self, i);
    }

    fn visit_path(&mut self, i: &'ast verus_syn::Path) {
        verus_syn::visit::visit_path(self, i);
    }

    fn visit_path_arguments(&mut self, i: &'ast verus_syn::PathArguments) {
        verus_syn::visit::visit_path_arguments(self, i);
    }

    fn visit_path_segment(&mut self, i: &'ast verus_syn::PathSegment) {
        verus_syn::visit::visit_path_segment(self, i);
    }

    fn visit_predicate_lifetime(&mut self, i: &'ast verus_syn::PredicateLifetime) {
        verus_syn::visit::visit_predicate_lifetime(self, i);
    }

    fn visit_predicate_type(&mut self, i: &'ast verus_syn::PredicateType) {
        verus_syn::visit::visit_predicate_type(self, i);
    }

    fn visit_publish(&mut self, i: &'ast verus_syn::Publish) {
        verus_syn::visit::visit_publish(self, i);
    }

    fn visit_qself(&mut self, i: &'ast verus_syn::QSelf) {
        verus_syn::visit::visit_qself(self, i);
    }

    fn visit_range_limits(&mut self, i: &'ast verus_syn::RangeLimits) {
        verus_syn::visit::visit_range_limits(self, i);
    }

    fn visit_receiver(&mut self, i: &'ast verus_syn::Receiver) {
        verus_syn::visit::visit_receiver(self, i);
    }

    fn visit_recommends(&mut self, i: &'ast verus_syn::Recommends) {
        // self.mark(i, self.mode_or_trusted(CodeKind::Spec), LineContent::FunctionSpec);
        verus_syn::visit::visit_recommends(self, i);
    }

    fn visit_requires(&mut self, i: &'ast verus_syn::Requires) {
        // self.mark(i, self.mode_or_trusted(CodeKind::Spec), LineContent::FunctionSpec);
        verus_syn::visit::visit_requires(self, i);
    }

    fn visit_return_type(&mut self, i: &'ast verus_syn::ReturnType) {
        verus_syn::visit::visit_return_type(self, i);
    }

    fn visit_reveal_hide(&mut self, i: &'ast verus_syn::RevealHide) {
        verus_syn::visit::visit_reveal_hide(self, i);
    }

    fn visit_signature(&mut self, i: &'ast verus_syn::Signature) {
        verus_syn::visit::visit_signature(self, i);
    }

    fn visit_signature_decreases(&mut self, i: &'ast verus_syn::SignatureDecreases) {
        verus_syn::visit::visit_signature_decreases(self, i);
    }

    fn visit_signature_invariants(&mut self, i: &'ast verus_syn::SignatureInvariants) {
        verus_syn::visit::visit_signature_invariants(self, i);
    }

    fn visit_span(&mut self, i: &proc_macro2::Span) {
        verus_syn::visit::visit_span(self, i);
    }

    fn visit_specification(&mut self, i: &'ast verus_syn::Specification) {
        verus_syn::visit::visit_specification(self, i);
    }

    fn visit_stmt(&mut self, i: &'ast verus_syn::Stmt) {
        match i {
            verus_syn::Stmt::Local(verus_syn::Local {
                attrs: _,
                let_token: _,
                tracked,
                ghost,
                pat: _,
                init,
                semi_token: _,
            }) => {
                if tracked.is_some() {
                    self.mark(i, CodeKind::Proof, LineContent::GhostTracked(CodeKind::Proof));
                    return;
                }
                if ghost.is_some() {
                    if self.in_body == Some(CodeKind::Spec) {
                        self.mark(i, CodeKind::Spec, LineContent::GhostTracked(CodeKind::Spec));
                    } else {
                        self.mark(i, CodeKind::Proof, LineContent::GhostTracked(CodeKind::Proof));
                    }
                    return;
                }
                // let a = Ghost(...)
                if let Some(right) = init {
                    if right.diverge.is_some() {
                        // the else branch of let
                        warn("else branch in let currently not supported");
                    }
                    match &*right.expr {
                        verus_syn::Expr::Call(call_expr) => {
                            let verus_syn::ExprCall { func, .. } = &*call_expr;
                            if let verus_syn::Expr::Path(path) = &**func {
                                if let Some(wrapper_code_kind) = (path.path.segments.len() == 1)
                                    .then(|| path.path.segments[0].ident.to_string())
                                    .and_then(|c| match c.as_str() {
                                        "Ghost" => {
                                            if self.in_body == Some(CodeKind::Spec) {
                                                Some(self.mode_or_trusted(CodeKind::Spec))
                                            } else {
                                                Some(self.mode_or_trusted(CodeKind::Proof))
                                            }
                                        }
                                        "Tracked" => Some(self.mode_or_trusted(CodeKind::Proof)),
                                        _ => None,
                                    })
                                {
                                    self.mark(
                                        i,
                                        wrapper_code_kind,
                                        LineContent::GhostTracked(wrapper_code_kind),
                                    );
                                    return;
                                }
                            }
                        }
                        _ => (),
                    }
                }
            }
            _ => (),
        }
        verus_syn::visit::visit_stmt(self, i);
    }

    fn visit_trait_bound(&mut self, i: &'ast verus_syn::TraitBound) {
        verus_syn::visit::visit_trait_bound(self, i);
    }

    fn visit_trait_bound_modifier(&mut self, i: &'ast verus_syn::TraitBoundModifier) {
        verus_syn::visit::visit_trait_bound_modifier(self, i);
    }

    fn visit_trait_item(&mut self, i: &'ast verus_syn::TraitItem) {
        verus_syn::visit::visit_trait_item(self, i);
    }

    fn visit_trait_item_const(&mut self, i: &'ast verus_syn::TraitItemConst) {
        verus_syn::visit::visit_trait_item_const(self, i);
    }

    fn visit_trait_item_macro(&mut self, i: &'ast verus_syn::TraitItemMacro) {
        verus_syn::visit::visit_trait_item_macro(self, i);
    }

    fn visit_trait_item_fn(&mut self, i: &'ast verus_syn::TraitItemFn) {
        let exit = self.item_attr_enter(&i.attrs);
        let content_code_kind = i.sig.mode.to_code_kind();
        let code_kind = self.mode_or_trusted(content_code_kind);
        self.mark_content(&i, LineContent::Trait);
        // self.mark(&i.default, code_kind, LineContent::Code(content_code_kind));
        self.mark_content(&i.default, LineContent::Body(content_code_kind));
        self.handle_signature(content_code_kind, code_kind, &i.sig);
        self.in_body = Some(content_code_kind);
        if let Some(default) = &i.default {
            self.visit_block(default);
        }
        verus_syn::visit::visit_trait_item_fn(self, i);
        self.in_body = None;
        exit.exit(self);
    }

    fn visit_trait_item_type(&mut self, i: &'ast verus_syn::TraitItemType) {
        self.mark(&i, CodeKind::Definitions, LineContent::TypeDefinition);
        verus_syn::visit::visit_trait_item_type(self, i);
    }

    fn visit_type(&mut self, i: &'ast verus_syn::Type) {
        // self.mark(&i, CodeKind::Definitions, LineContent::TypeDefinition);
        verus_syn::visit::visit_type(self, i);
    }

    fn visit_use_tree(&mut self, i: &'ast verus_syn::UseTree) {
        self.mark(i, CodeKind::Directives, LineContent::Directive);
        verus_syn::visit::visit_use_tree(self, i);
    }

    fn visit_view(&mut self, i: &'ast verus_syn::View) {
        verus_syn::visit::visit_view(self, i);
    }

    fn visit_where_clause(&mut self, i: &'ast verus_syn::WhereClause) {
        verus_syn::visit::visit_where_clause(self, i);
    }

    fn visit_where_predicate(&mut self, i: &'ast verus_syn::WherePredicate) {
        verus_syn::visit::visit_where_predicate(self, i);
    }
}

fn warn(msg: &str) {
    eprintln!("warning: {}", msg);
}
