use vstd::prelude::*;

verus! {

/// Why a proof was rejected (matches `leanVM/crates/verifier/src/lib.rs`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VerifierError {
    MultilinearSize,
    NotPowerOfTwo,
    ProofExhausted,
    GrindingNonce,
    MerkleRootMismatch,
    ProofNotConsumed,
    /// The GKR layer whose children do not match its sumcheck.
    GkrLayer(usize),
    BusCountZero,
    BytecodeShare,
    BytecodeValue,
    TableSumcheckTerminal,
    AnnouncedTableSizes,
    WhirShape,
    QueryCountLadder,
    InducedBasisDimensions,
    WhirFinalQuery,
    WhirTerminal,
    WhirNoTerminalLevel,
    KeccakProduct,
    KeccakLayer,
    KeccakOutputOpening,
    KeccakInputOpening,
    AnnouncedHighLimb,
    PcsInverseRate,
    CommittedSize,
    StackedClaims,
    BytecodeShape,
}

pub fn require(condition: bool, error: VerifierError) -> (res: Result<(), VerifierError>)
    ensures
        condition ==> res is Ok,
        !condition ==> res == Err::<(), VerifierError>(error),
{
    if condition {
        Ok(())
    } else {
        Err(error)
    }
}

} // verus!
