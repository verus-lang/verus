//! Provides an AIR-level interface to the model returned by the SMT solver
//! when it reaches a SAT conclusion

use crate::ast::{Binders, Decl, DeclX, Expr, Ident, Snapshots, Typ};
use std::collections::HashSet;
use std::sync::Arc;

/// For now, expressions are just strings, but we can later change this to a more detailed enum
pub type ModelExpr = Arc<String>;

/// Represent (define-fun f (...parameters...) return-type body) from SMT model
/// (This includes constants, which have an empty parameter list.)
pub type ModelDef = Arc<ModelDefX>;
pub type ModelDefs = Arc<Vec<ModelDef>>;
#[derive(Debug)]
pub struct ModelDefX {
    pub name: Ident,
    pub params: Binders<Typ>,
    pub ret: Typ,
    pub body: ModelExpr,
}

#[derive(Clone, Debug)]
/// AIR-level model of a concrete counterexample
pub struct Model {
    /// Internal mapping of snapshot IDs to snapshots that map AIR variables to usage counts.
    /// Generated when converting mutable variables to Z3-level constants.
    id_snapshots: Snapshots,
    /// The list of paramters of the function
    parameters: HashSet<Ident>,
    /// What `Context::observations` reports about this model
    pub observed: Observed,
}

/// How a function parameter is reported by `--counterexample`
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ParamKind {
    /// an integer or bool
    Scalar,
    /// a `char`, whose value is the code point
    Char,
    /// `&mut` of a scalar
    MutRef,
    Slice,
    Array,
    /// `&[T; N]`
    ArrayRef,
    /// a structured value, reported field by field
    Value,
}

impl ParamKind {
    pub fn as_str(self) -> &'static str {
        match self {
            ParamKind::Scalar => "scalar",
            ParamKind::Char => "char",
            ParamKind::MutRef => "mutref",
            ParamKind::Slice => "slice",
            ParamKind::Array => "array",
            ParamKind::ArrayRef => "array_ref",
            ParamKind::Value => "value",
        }
    }
}

/// One item of a counterexample request (`Context::set_observations`)
#[derive(Clone, Debug)]
pub enum Observation {
    /// Report the value of the expression in the model under this name
    Value(String, Expr),
    /// A condition that the re-check for a small model asserts
    Bound(Expr),
    /// A parameter of the function; `mut_ref`: the call passes a mutable reference
    Param { name: String, kind: ParamKind, mut_ref: bool },
    /// The Rust type of the value reported at `path`
    Type { path: String, typ: String },
    /// `path` is the value of the uninterpreted spec function `func`
    View { path: String, func: String },
}

/// The result of a counterexample request for a failed query
#[derive(Clone, Debug, Default)]
pub struct Observed {
    /// (name, value) for each `Observation::Value` the solver evaluated
    pub values: Vec<(String, String)>,
    /// The `Param`, `Type` and `View` items of the request
    pub meta: Vec<Observation>,
    /// `values` are from a model with short containers (see `Observation::Bound`)
    pub small: bool,
    /// The answer (`sat`, `unsat` or `unknown`) of the solver to the failed assertion with
    /// the reported values fixed; None when no value could be fixed
    pub replay: Option<String>,
}

impl Model {
    /// Returns an (unpopulated) AIR model object.  Must call [build()] to fully populate.
    /// # Arguments
    /// * `model` - The model that Z3 returns
    /// * `snapshots` - Internal mapping of snapshot IDs to snapshots that map AIR variables to usage counts.
    pub fn new(snapshots: Snapshots, params: Vec<Decl>) -> Model {
        // println!("Creating a new model with {} snapshots", snapshots.len());
        // for (sid, snapshot) in &snapshots {
        //     println!("{:?}", sid);
        //     for (name, num) in snapshot {
        //         println!("{:?} {}", name, num);
        //     }
        // }

        let mut parameters = HashSet::new();
        for param in params {
            if let DeclX::Const(name, _) = &*param {
                parameters.insert(name.clone());
            }
        }

        Model { id_snapshots: snapshots, parameters, observed: Observed::default() }
    }

    pub fn translate_variable(&self, sid: &Ident, name: &Ident) -> Option<String> {
        // look for variable in the snapshot first
        let id_snapshot = &self.id_snapshots.get(sid)?;
        if let Some(var_label) = id_snapshot.get(name) {
            return Some(crate::var_to_const::rename_var(name, *var_label));
        }
        // then look in the parameter list
        if self.parameters.contains(name) {
            return Some((**name).clone());
        }
        None
    }
}
