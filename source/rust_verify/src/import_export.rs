use crate::config::Args;
use crate::spans::FileStartEndPos;
use crate::verifier::io_vir_err;
use serde::{Deserialize, Serialize};
use std::collections::HashMap;
use std::sync::Arc;
use vir::ast::{Krate, Mode, VirErr};

/// An exported library file starts with this magic string and the format version, then the
/// bincode of `CrateWithMetadata`. Bump the version whenever the serialized `Krate` changes (an
/// older file would otherwise decode as garbage, or abort with a huge allocation: bincode's
/// legacy configuration has no size limit). Version 1: the first versioned format. Version 3:
/// `FunctionAttrsX::only_runs_its_closure` (version 2 was a format of the hand-over check's lending
/// summaries, which the check after monomorphization replaces).
const EXPORT_MAGIC: &[u8; 12] = b"VERUS-VIR\0\0\0";
const EXPORT_FORMAT_VERSION: u32 = 3;

#[derive(Debug, Deserialize, Serialize)]
pub(crate) struct CrateMetadata {
    pub crate_id: u64,
    pub original_files: HashMap<Vec<u8>, FileStartEndPos>,
}

#[derive(Debug, Deserialize, Serialize)]
pub(crate) struct CrateWithMetadata {
    krate: Krate,
    metadata: CrateMetadata,
}

pub(crate) struct ImportOutput {
    pub(crate) vir_crates: Vec<Krate>,
    pub(crate) metadatas: Vec<CrateMetadata>,
}

pub(crate) fn import_crates(
    args: &Args,
    import_virs_via_cargo: Vec<(String, String)>,
) -> Result<ImportOutput, VirErr> {
    let mut metadatas = Vec::new();
    let mut vir_crates = Vec::new();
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
        let mut header = [0u8; 16];
        let header_ok = std::io::Read::read_exact(&mut file, &mut header).is_ok()
            && &header[..12] == EXPORT_MAGIC
            && header[12..] == EXPORT_FORMAT_VERSION.to_le_bytes();
        if !header_ok {
            return Err(crate::util::error(format!(
                "imported library file `{file_path}` was not written by this version of Verus (its export format differs) - it may need to be rebuilt by Verus"
            )));
        }
        let CrateWithMetadata { krate, metadata } = match bincode_next::serde::decode_from_std_read(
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
        //   let libcrate: Krate = serde_json::from_reader(file).expect("read crate from file");
        // We can also look at other packages: https://github.com/djkoloski/rust_serialization_benchmark
        vir_crates.push(krate);
        metadatas.push(metadata);
    }
    Ok(ImportOutput { vir_crates, metadatas })
}

pub(crate) fn export_crate(
    args: &Args,
    export_vir_path_via_cargo: &Option<std::path::PathBuf>,
    vir_metadata: CrateMetadata,
    vir_crate: Krate,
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
        let krate_with_metadata = CrateWithMetadata { krate: vir_crate, metadata: vir_metadata };
        if let Err(err) = std::io::Write::write_all(&mut file, EXPORT_MAGIC).and_then(|_| {
            std::io::Write::write_all(&mut file, &EXPORT_FORMAT_VERSION.to_le_bytes())
        }) {
            return Err(io_vir_err(
                format!("could not write exported library file `{:?}`", file_path),
                err,
            ));
        }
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
