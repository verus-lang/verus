use clap::Parser;
use std::path::PathBuf;

/// Infer specifications for the loop-free functions of a Verus file, callees first, and write
/// them into the source. Prints a JSON report of what was done to each function.
#[derive(Parser)]
struct Args {
    /// The Verus executable
    #[arg(long, default_value = "verus")]
    verus: PathBuf,
    /// The crate root; it and the files of its modules are edited in place
    file: PathBuf,
    /// Extra arguments for every run of Verus
    #[arg(last = true)]
    verus_args: Vec<String>,
}

fn main() {
    let args = Args::parse();
    let config =
        spec_infer_lib::Config { verus: args.verus, file: args.file, verus_args: args.verus_args };
    match spec_infer_lib::run(&config) {
        Ok(report) => {
            println!("{}", serde_json::to_string_pretty(&report).expect("report serializes"));
        }
        Err(message) => {
            eprintln!("error: {}", message);
            std::process::exit(1);
        }
    }
}
