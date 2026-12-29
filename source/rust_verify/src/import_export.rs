use crate::config::Args;
use crate::fun_facts::{ExportedFunFacts, FUN_FACTS_VERSION};
use crate::spans::FileStartEndPos;
use crate::verifier::io_vir_err;
use serde::{Deserialize, Serialize};
use std::collections::HashMap;
use std::sync::Arc;
use vir::ast::{Krate, Mode, VirErr};

#[derive(Debug, Deserialize, Serialize)]
pub(crate) struct CrateMetadata {
    pub crate_id: u64,
    pub original_files: HashMap<Vec<u8>, FileStartEndPos>,
}

#[derive(Debug, Deserialize, Serialize)]
pub(crate) struct CrateWithMetadata {
    krate: Krate,
    metadata: CrateMetadata,
    /// The facts about the crate's functions (private ones too) and those of the crates that it
    /// imported
    fun_facts: ExportedFunFacts,
}

pub(crate) struct ImportOutput {
    pub(crate) vir_crates: Vec<Krate>,
    pub(crate) metadatas: Vec<CrateMetadata>,
    pub(crate) fun_facts: Vec<ExportedFunFacts>,
}

pub(crate) fn import_crates(
    args: &Args,
    import_virs_via_cargo: Vec<(String, String)>,
) -> Result<ImportOutput, VirErr> {
    let mut metadatas = Vec::new();
    let mut vir_crates = Vec::new();
    let mut fun_facts = Vec::new();
    for (_, file_path) in args.import.iter().chain(import_virs_via_cargo.iter()) {
        let mut file = std::io::BufReader::new(match std::fs::File::open(file_path) {
            Ok(file) => file,
            Err(err) => {
                return Err(io_vir_err(
                    format!("could not open imported library file `{file_path}`"),
                    err,
                ));
            }
        });
        let CrateWithMetadata { krate, metadata, fun_facts: crate_fun_facts } =
            match bincode_next::serde::decode_from_std_read(
                &mut file,
                bincode_next::config::legacy(),
            ) {
                Ok(crate_with_metadata) => crate_with_metadata,
                Err(_e) => {
                    return Err(crate::util::error(format!(
                        "failed to deserialize imported library file `{file_path}` - it may need to be rebuilt by Verus"
                    )));
                }
            };
        if crate_fun_facts.version() != FUN_FACTS_VERSION {
            return Err(crate::util::error(format!(
                "imported library file `{file_path}` has facts of version {}, expected {FUN_FACTS_VERSION} - it may need to be rebuilt by Verus",
                crate_fun_facts.version()
            )));
        }
        fun_facts.push(crate_fun_facts);
        //   let libcrate: Krate = serde_json::from_reader(file).expect("read crate from file");
        // We can also look at other packages: https://github.com/djkoloski/rust_serialization_benchmark
        vir_crates.push(krate);
        metadatas.push(metadata);
    }
    Ok(ImportOutput { vir_crates, metadatas, fun_facts })
}

pub(crate) fn export_crate(
    args: &Args,
    export_vir_path_via_cargo: &Option<std::path::PathBuf>,
    vir_metadata: CrateMetadata,
    vir_crate: Krate,
    fun_facts: ExportedFunFacts,
) -> Result<(), VirErr> {
    let export = args.export.as_ref().map(|s| s.clone().into());
    if let Some(file_path) = export.as_ref().or(export_vir_path_via_cargo.as_ref()) {
        // for efficiency's sake, prune out elements of AST that won't be needed by importers:
        let mut kratex = (*vir_crate).clone();
        kratex.functions.retain(|f| f.x.visibility.restricted_to.is_none());
        for func in kratex.functions.iter_mut() {
            let mut functionx = func.x.clone();
            functionx.decrease_by = None;
            functionx.return_opaque_type_eqs = Arc::new(vec![]);
            if (functionx.mode != Mode::Spec || !functionx.body_visibility.is_public())
                && !matches!(&functionx.kind, vir::ast::FunctionKind::TraitMethodDecl { .. })
            {
                functionx.body = None;
            }
            *func = func.new_x(functionx);
        }
        let vir_crate = Arc::new(kratex);

        let mut file = std::io::BufWriter::new(match std::fs::File::create(file_path) {
            Ok(file) => file,
            Err(err) => {
                return Err(io_vir_err(
                    format!("could not create exported library file `{:?}`", file_path),
                    err,
                ));
            }
        });
        let krate_with_metadata =
            CrateWithMetadata { krate: vir_crate, metadata: vir_metadata, fun_facts };
        if let Err(err) = bincode_next::serde::encode_into_std_write(
            &krate_with_metadata,
            &mut file,
            bincode_next::config::legacy(),
        ) {
            return Err(crate::util::error(format!(
                "could not write exported library file `{:?}`: {}",
                file_path, err
            )));
        }
        // BufWriter's Drop impl ignores errors, so flush explicitly to surface write failures
        if let Err(err) = std::io::Write::flush(&mut file) {
            return Err(io_vir_err(
                format!("could not write exported library file `{:?}`", file_path),
                err,
            ));
        }
        //serde_json::to_writer(file, &vir_crate).expect("write crate to file");
        //serde_json::to_writer_pretty(file, &vir_crate).expect("write crate to file");
    }
    Ok(())
}

/// Adds what the drop check of the crate found to the export that was written before the check ran
/// (the check needs the crate's VIR and runs after the export): what it found about calls through
/// `dyn` values (`own`, with whether the imports' facts are complete; added to what the export has
/// from the imported crates, and complete if the imports' facts are) and the problems that a
/// crate built with `--no-check-drops` records (`recorded`).
pub(crate) fn add_check_results(
    file_path: &std::path::Path,
    own: Option<(crate::fun_facts::DynFacts, bool)>,
    recorded: Vec<crate::fun_facts::RecordedFinding>,
) -> Result<(), VirErr> {
    let mut file = std::io::BufReader::new(std::fs::File::open(file_path).map_err(|err| {
        io_vir_err(format!("could not open exported library file `{:?}`", file_path), err)
    })?);
    let mut c: CrateWithMetadata =
        bincode_next::serde::decode_from_std_read(&mut file, bincode_next::config::legacy())
            .map_err(|_| {
                crate::util::error(format!(
                    "failed to read back exported library file `{:?}`",
                    file_path
                ))
            })?;
    drop(file);
    if let Some((own, imports_complete)) = own {
        let d = &mut c.fun_facts.dyn_facts;
        d.complete = imports_complete && own.complete;
        for u in own.unknown {
            if !d.unknown.contains(&u) {
                d.unknown.push(u);
            }
        }
        for p in own.problems {
            if !d.problems.contains(&p) {
                d.problems.push(p);
            }
        }
        for r in own.relied {
            if !d.relied.contains(&r) {
                d.relied.push(r);
            }
        }
    }
    for r in recorded {
        if !c.fun_facts.recorded.contains(&r) {
            c.fun_facts.recorded.push(r);
        }
    }
    let mut file = std::io::BufWriter::new(std::fs::File::create(file_path).map_err(|err| {
        io_vir_err(format!("could not create exported library file `{:?}`", file_path), err)
    })?);
    bincode_next::serde::encode_into_std_write(&c, &mut file, bincode_next::config::legacy())
        .map_err(|err| {
            crate::util::error(format!(
                "could not write exported library file `{:?}`: {}",
                file_path, err
            ))
        })?;
    std::io::Write::flush(&mut file).map_err(|err| {
        io_vir_err(format!("could not write exported library file `{:?}`", file_path), err)
    })?;
    Ok(())
}
