//! `leanvm-verus-verify`: CLI runner for the Verus-verified `leanvm_verifier_verus` crate,
//! matching the exact CLI & `--batch` protocol of `leanEthereum/leanVM`'s `leanvm-rust-verify`.

extern crate leanvm_verifier_verus as v;

use std::io::{BufRead, Write};
use std::panic::{AssertUnwindSafe, catch_unwind};
use v::error::VerifierError;

fn error_message(err: VerifierError) -> String {
    match err {
        VerifierError::MultilinearSize => "multilinear table has the wrong size".into(),
        VerifierError::NotPowerOfTwo => "expected a power of two".into(),
        VerifierError::ProofExhausted => "proof too short".into(),
        VerifierError::GrindingNonce => "invalid grinding nonce".into(),
        VerifierError::MerkleRootMismatch => "Merkle root mismatch".into(),
        VerifierError::ProofNotConsumed => "proof longer than the protocol reads".into(),
        VerifierError::GkrLayer(layer) => format!("GKR layer {layer}: children do not match the sumcheck"),
        VerifierError::BusCountZero => "a bus count is zero".into(),
        VerifierError::BytecodeShare => "bytecode sumcheck terminal mismatch".into(),
        VerifierError::BytecodeValue => "bytecode evaluation mismatch".into(),
        VerifierError::TableSumcheckTerminal => "table sumcheck terminal mismatch".into(),
        VerifierError::AnnouncedTableSizes => "invalid announced table sizes".into(),
        VerifierError::WhirShape => "invalid WHIR shape".into(),
        VerifierError::QueryCountLadder => "tabulated query count does not match the ladder".into(),
        VerifierError::InducedBasisDimensions => "bad induced-basis dimensions".into(),
        VerifierError::WhirFinalQuery => "WHIR final query does not match the final polynomial".into(),
        VerifierError::WhirTerminal => "WHIR terminal check failed".into(),
        VerifierError::WhirNoTerminalLevel => "WHIR verification ended without a terminal level".into(),
        VerifierError::KeccakProduct => "Keccak product polynomial does not carry the claim".into(),
        VerifierError::KeccakLayer => "Keccak layer evaluations do not match the sumcheck".into(),
        VerifierError::KeccakOutputOpening => "Keccak output opening ends on the wrong value".into(),
        VerifierError::KeccakInputOpening => "Keccak input opening ends on the wrong value".into(),
        VerifierError::AnnouncedHighLimb => "announced size has a nonzero high limb".into(),
        VerifierError::PcsInverseRate => "invalid PCS inverse rate".into(),
        VerifierError::CommittedSize => "committed size outside the PCS window".into(),
        VerifierError::StackedClaims => "too many stacked claims".into(),
        VerifierError::BytecodeShape => "bytecode is not the encoding of a program".into(),
    }
}

enum Verdict {
    Accept,
    Reject(String),
    Panic(String),
}

fn verify_bytes(bytecode: &[u8], public_input: &[u8], proof: &[u8]) -> Result<(), String> {
    if bytecode.len() % 8 != 0 {
        return Err("bytecode is not a whole number of 64-bit words".into());
    }
    let stacked_bytecode: Vec<u64> = bytecode
        .chunks_exact(8)
        .map(|word| u64::from_le_bytes(word.try_into().expect("eight bytes")))
        .collect();
    let public_input: &[u8; 32] = public_input
        .try_into()
        .map_err(|_| format!("the public input has {} bytes, not 32", public_input.len()))?;
    let bytecode = v::Bytecode::new(&stacked_bytecode).map_err(error_message)?;
    let sum_checked = v::verify_execution(&bytecode, public_input, proof).map_err(error_message)?;
    // Also verify `replay_unchecked` produces the exact same Summary on every accepted proof!
    let sum_replay = v::replay_unchecked(&bytecode, public_input, proof).map_err(error_message)?;
    if sum_checked.log_memory != sum_replay.log_memory
        || sum_checked.table_rows != sum_replay.table_rows
        || sum_checked.log_inv_rate != sum_replay.log_inv_rate
        || sum_checked.bytecode_point != sum_replay.bytecode_point
        || sum_checked.keccak_scalars_start != sum_replay.keccak_scalars_start
        || sum_checked.keccak_scalars_end != sum_replay.keccak_scalars_end
        || sum_checked.read.scalars != sum_replay.read.scalars
    {
        return Err("replay_unchecked summary diverged from verify_execution".into());
    }
    Ok(())
}

fn verify_files(paths: &[&str; 3]) -> Verdict {
    let mut files = Vec::new();
    for path in paths {
        match std::fs::read(path) {
            Ok(bytes) => files.push(bytes),
            Err(error) => return Verdict::Reject(format!("{path}: {error}")),
        }
    }
    match catch_unwind(AssertUnwindSafe(|| verify_bytes(&files[0], &files[1], &files[2]))) {
        Ok(Ok(())) => Verdict::Accept,
        Ok(Err(reason)) => Verdict::Reject(reason),
        Err(payload) => Verdict::Panic(
            payload
                .downcast_ref::<String>()
                .cloned()
                .or_else(|| payload.downcast_ref::<&str>().map(|s| s.to_string()))
                .unwrap_or_else(|| "a panic without a message".into()),
        ),
    }
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    std::panic::set_hook(Box::new(|_| {}));
    match args.iter().map(String::as_str).collect::<Vec<_>>().as_slice() {
        ["--batch"] => {
            let stdout = std::io::stdout();
            let mut out = stdout.lock();
            for line in std::io::stdin().lock().lines() {
                let line = line.expect("read standard input");
                if line.is_empty() {
                    continue;
                }
                let verdict = match line.split('\t').collect::<Vec<_>>().try_into() {
                    Ok(paths) => verify_files(&paths),
                    Err(_) => Verdict::Reject(format!("expected three tab-separated paths: {line}")),
                };
                let text = match verdict {
                    Verdict::Accept => "accept".to_string(),
                    Verdict::Reject(reason) => format!("reject {}", reason.replace('\n', " ")),
                    Verdict::Panic(message) => format!("panic {}", message.replace('\n', " ")),
                };
                writeln!(out, "{text}").expect("write standard output");
                out.flush().expect("flush standard output");
            }
        }
        &[bytecode, public_input, proof] if bytecode != "--batch" => match verify_files(&[bytecode, public_input, proof]) {
            Verdict::Accept => println!("verification succeeded"),
            Verdict::Reject(reason) => {
                println!("verification failed: {reason}");
                std::process::exit(1);
            }
            Verdict::Panic(message) => {
                println!("verification panicked: {message}");
                std::process::exit(3);
            }
        },
        _ => {
            eprintln!("usage: leanvm-verus-verify <bytecode> <public input> <proof>");
            eprintln!("       leanvm-verus-verify --batch < lines of three tab-separated paths");
            std::process::exit(2);
        }
    }
}
