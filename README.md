# `leanvm-verifier-verus`

Independent Verus (Z3/SMT) verification of [`leanEthereum/leanVM`](https://github.com/leanEthereum/leanVM)'s Rust verifier (`crates/verifier`, pinned to commit `c2212e53be`) with zero Lean 4 kernel overlap: **complete executable safety, 100% termination, universal primitive/algebraic proofs, and end-to-end machine-checked `<==>` functional refinement against a clean-room mathematical protocol specification (`src/protocol_spec.rs`)**.

## Summary of Results

- **Full-crate formal verification:** `1,405 verified, 0 errors` across all 13 upstream verifier modules plus `src/protocol_spec.rs` (15 Rust source files, 27,452 verified LOC vs. 3,673 upstream LOC; ~29s wall time including `-O` native compilation on `verus 0.2026.12.06.d8ac11a`, Z3 SMT backend).
- **End-to-end functional spec-refinement (`<==>`):** Both top-level verifier entry points prove exact bi-implication against the clean-room mathematical protocol specification in `src/protocol_spec.rs` (mirroring `leanVM/formal/Statement/Verifier/*.lean`, zero executable code, zero dependencies on protocol implementation modules: `transcript`, `ring_switch`, `keccak`, `whir`, `layout`, `bus`, `lib`):
  ```rust
  pub fn verify_execution(
      bytecode: &Bytecode,
      public_input: &[u8; 32],
      proof: &[u8],
  ) -> (res: Result<Summary, VerifierError>)
      requires bytecode.wf(),
      ensures  res is Ok <==> spec_verify_execution(bytecode.raw_words_spec(), public_input@, proof@),
  ```
  and
  ```rust
  pub fn verify_keccak_batch(
      fiat_shamir_iv: &[u8; 32],
      log_steps: usize,
      depth: usize,
      log_inv_rate: usize,
      proof: &[u8],
  ) -> (res: Result<(), VerifierError>)
      ensures  res is Ok <==> spec_verify_keccak_batch(
          fiat_shamir_iv@, log_steps as nat, depth as nat, log_inv_rate as nat, proof@
      ),
  ```
- **Zero proof escapes & 100% termination proved:** `#![forbid(unsafe_code)]`, zero `admit()`, zero `assume(...)`, zero `#[verifier::external_body]`, zero `#[verifier::exec_allows_no_decreases_clause]`, zero `unsafe` blocks, zero exec-mode `panic!`/`unwrap()`/`expect()`, and zero external crate dependencies.
- **Bit-for-bit runtime parity on real `leanVM` proofs:** Compiled via `verus --compile -O` and verified on all **12/12** exported `leanEthereum/leanVM` execution proof fixtures (covering PCS inverse rates 1 through 4: `chain4-rate1`, `wots-walk-rate1`, `hash-slices-rate1`, `chain300-rate2`, `conditionals-rate2`, `heapbuf-dyn-rate2`, `hash-heap-chain-rate3`, `match-arms-rate3`, `chain1000-rate3`, `fibonacci-rate4`, `hint-rate4`, `unroll-rate4`), with `replay_unchecked` matching `verify_execution` identically on every fixture.
- **1,704/1,704 differential parity against upstream `leanvm-rust-verify`:** Tested on all 12 honest fixtures plus 1,692 structured and random mutations (truncations, trailing bytes, header/announced-size edits, single-bit flips across the full proof span, public-input mutations, and malformed bytecodes): **0 verdict mismatches, 0 exact error-message differences across 25 distinct rejection reasons, and 0 panics** (2.70s wall time with `-O`, including `replay_unchecked` on accepted proofs, vs. 1.83s upstream).

## Motivation

`leanEthereum/leanVM` proves soundness of a Lean 4 model of its verifier and bridges to the deployed Rust verifier (`crates/verifier`) via differential fuzzing. That leaves two gaps: single-kernel reliance on Lean 4, and an unverified Rust implementation.

This repository re-implements all 13 upstream modules of `leanEthereum/leanVM/crates/verifier` (3,673 upstream LOC) as a standalone `#![forbid(unsafe_code)]`, zero-dependency Verus crate and proves:
1. **Implementation safety, 100% termination, and universal primitive/algebraic theorems** replacing upstream PRNG sanity checks over all inputs.
2. **End-to-end deterministic protocol refinement (`<==>`)** from every executable Rust module up through `verify_execution` and `verify_keccak_batch` against the independent clean-room specification in `src/protocol_spec.rs`, ruling out missing Fiat-Shamir absorptions, dropped constraints, wrong grinding thresholds, or layout/transcript mismatches relative to the mathematical specification.

## Verified Modules & Key Theorems

| Module | Upstream LOC | Verified LOC | What Is Formally Verified in Verus (Z3/SMT) |
|---|---:|---:|---|
| `src/error.rs` | 0 *(from `lib.rs`)* | 50 | Complete 27-variant `VerifierError` enum and `require` error propagation. |
| `src/field.rs` | 404 | 3,381 | Bit-exact equivalence of two-fold `0x1B` reduction (`reduce == ref_reduce_spec` mod $x^{64}+x^4+x^3+x+1$), `times_x`, `spread`, 4-class nibble `clmul_low`, `rev64`, `clmul`, `base_mul`, Karatsuba `E::mul_e` over $E = K[y]/(y^2 + xy + 1) = \mathrm{GF}(2^{128})$, Itoh-Tsujii inversion `K::inv`, `E::inv`, `E::frobenius` norm-in-$K$, 6-bit windowed linear multiplier `Scaled::mul(a) == e_mul_spec(a, r)`, full commutative ring axioms, Freshman's Dream, and **Fermat's Little Theorem for `E::GEN`** ($g^{2^{64}} = g$). |
| `src/hash.rs` | 156 | 782 | Full FIPS 202 `keccak_f` (including closed-form bijection proof of `KECCAK_PI`), 136-byte sponge absorption with `0x01 \|\| 0^* \|\| 0x80` padding, and exact little-endian `u64 <-> [u8; 8]` and `Digest::halves <-> Digest::from_halves` bijections. |
| `src/merkle.rs` | 25 | 127 | `hash_pair`, `hash_leaf`, `MerklePath`, and recursive bottom-up `merkle_path_root_spec`. |
| `src/protocol_spec.rs` | 0 *(spec)* | 3,777 | Clean-room declarative mathematical specification mirroring `leanVM/formal/Statement/Verifier/*.lean` (`Transcript`, `Multilinear`, `RingSwitch`, `Whir`, `Keccak`, `Layout`, `Bus`, and `Lib`) in pure Verus `spec fn`s, plus canonicality/composition bridge lemmas. Zero executable code. |
| `src/multilinear.rs` | 148 | 2,130 | Exact `log2_ceil` and `log2_strict` bi-implications (including the $v > 2^{63}$ boundary), Kronecker delta `eq_eval`, `eq_kernel` partition of unity, `multilinear_eval` / `multilinear_eval_k` exact dot-product equivalence, **Lemma `lem:suffix`** (`padding_weight(point, n) == MLE([z >= n], point)` universally), **`index_mle == MLE([1, g, g^2, ...])`**, Horner `poly_eval == sum_i c_i x^i`, and canonical `stack_offsets` power-of-two alignment + pairwise disjointness + exact equality to `spec_stack_offsets`. |
| `src/ring_switch.rs` | 125 | 913 | Full Frobenius endomorphism algebra over $\mathrm{GF}(2^{128})$, three **universal theorems** (`Phi(v) == sum_{k<64} c_k v^{2^k}`, `W(u) == Phi(eq(r, u))` for all Boolean $u$, and `ring_target(s, f, g) == poly_eval(s.map(Phi), E::GEN)`), plus exact `<==>` refinement of `ring_switch_transcript` against `spec_ring_switch`. |
| `src/da.rs` | 43 | 183 | LeanDA `try_membership_nonce` (exact PoW bi-implication and squeezed challenge equality), terminating minimal-nonce `membership_challenge` (`decreases u64::MAX - nonce`, surfacing `membership_challenge_post_spec` directly in `ensures`), `digest_with_challenge`, and exact `H(root \|\| z.c0 \|\| z.c1 \|\| 0 \|\| 0)` binding. |
| `src/transcript.rs` | 388 | 2,680 | Duplex Keccak sponge state machine, universal `grinding_bits` security bound (`numerator <= 2^(out + 128 - SECURITY_BITS)`), exact sumcheck round-polynomial identities (`q(0)+q(1) == claim` and `(1+r)q(0)+r q(1) == claim`), cursor-exhaustion enforcement (`finish`), pruned batch Merkle soundness, and **exact `<==>` refinement** of `Sponge`, `Transcript`, `grind_check`, `sumcheck`, and `merkle_open` against `protocol_spec.rs`. |
| `src/bytecode.rs` | 152 | 860 | LeanISA program encoding validation (`is_valid_encoding_of_a_leanisa_program`), Fiat-Shamir IV binding (`keccak("leanvm-v1" \|\| words_le)`), and **universal sparse-bucket MLE equivalence** proving `Bytecode::evaluate(point) == mle_eval_spec(raw_words, point)` for all points and all valid programs. |
| `src/keccak.rs` | 335 | 3,180 | **Universal RMFE multiplication homomorphism theorem** (`project(carryless(embed(a), embed(b))) == a & b` for all $2^{32}$ pairs `(a, b): (u16, u16)`), **universal linear-layer adjointness theorem** (`<w, L(a)> == <L^T(w), a>` for all $w, a \in E^{1600}$), `along` inverse property, and **exact `<==>` refinement** of 24-round `verify_keccak` against `spec_verify_keccak`. |
| `src/whir.rs` | 482 | 2,806 | Complete WHIR ladder geometry (`derive_config`), subspace normalizers (`Subspace`), novel polynomial basis (`novel_basis`, `novel_eval`), **universal `What_mu` high-part split theorem**, query sampling bounds, affine row folding, concrete `GluedWeight` / `StackClaim` evaluation (zero opaque `Box<dyn Fn>`), and **exact `<==>` refinement** of `read_ood_point` and `verify_whir` against `spec_read_ood` and `spec_verify_whir`. |
| `src/layout.rs` | 702 | 3,382 | Symbolic degree-<=2 `Form` with **universal `add_scaled` linearity**, **Keccak 25-lane cell coverage theorem** (even and odd layouts), **`q_keccak` spare-slot disjointness theorem**, all 6 LeanISA instruction tables (`XOR`, `MUL`, `SET`, `DEREF`, `JUMP`, `KECCAK`), and **exact `<==>` refinement** of `build_layout` and `committed_lanes` against `spec_build_layout` and `spec_committed_lanes`. |
| `src/bus.rs` | 306 | 2,178 | Batched 3-tree GKR grand-product verifier (`verify_gkr_grand_products`), framework + padding bus decomposition (`verify_bus_balance`), and back-loaded 6-table sumcheck (`table_sumcheck`), all with **exact `<==>` refinement** against `spec_verify_gkr_grand_products`, `spec_verify_bus_balance`, and `spec_table_sumcheck` (including proof that all runtime layout-depth guards hold unconditionally for every valid layout). |
| `src/lib.rs` | 407 | 1,023 | End-to-end verified `verify_stacked_opening`, `read_ood`, `walk`, `replay_unchecked`, and **top-level `<==>` functional refinement theorems** for `verify_execution` and `verify_keccak_batch` against `spec_verify_execution` and `spec_verify_keccak_batch`. |
| **Total** | **3,673** *(13 files)* | **27,452** *(15 files)* | **1,405 verified items, 0 errors, 0 escapes, 100% termination, end-to-end `<==>` spec refinement.** |

## Reproducing Verification & Tests

Set `VERUS_DIR` to your Verus binary directory (the directory containing `verus`, `libvstd.rlib`, and `libverus_builtin.rlib`).

### 1. Run Full Verus Formal Verification (All 15 Files)

```bash
verus --crate-type=lib --triggers-mode silent src/lib.rs
```

Expected output: `verification results:: 1405 verified, 0 errors`.

### 2. Compile & Run the Reference Vector Test Suite

```bash
mkdir -p target/verus
verus --compile -O --crate-type=lib --crate-name leanvm_verifier_verus \
  --triggers-mode silent --out-dir target/verus src/lib.rs
rustc --edition=2024 -O -L target/verus -L "$VERUS_DIR" \
  --extern leanvm_verifier_verus=target/verus/libleanvm_verifier_verus.rlib \
  tests/reference_vectors.rs -o target/verus/reference_vectors
./target/verus/reference_vectors
```

### 3. Compile & Run End-to-End Proof Verification + Upstream Differential Parity

```bash
rustc --edition=2024 -O -L target/verus -L "$VERUS_DIR" \
  --extern leanvm_verifier_verus=target/verus/libleanvm_verifier_verus.rlib \
  tests/leanvm_verus_verify.rs -o target/verus/leanvm-verus-verify

# Verify a single exported proof fixture
./target/verus/leanvm-verus-verify bytecode.bin public_input.bin proof.bin

# Run full differential parity against upstream leanvm-rust-verify
python3 tests/diff_check.py \
  --verus-bin target/verus/leanvm-verus-verify \
  --upstream-bin /path/to/leanvm-rust-verify \
  --fixtures-dir /path/to/leanVM/formal/lean_vm/tests/fixtures/verifier \
  --random-per-fixture 50 --seed 20261211
```

### 4. Audit for Proof Escapes & Termination

```bash
grep -rnE "admit\(|assume\(|external_body|external_fn_specification|external_type_specification|assume_specification|axiom fn|uninterpreted|arbitrary\(|verifier::skip|exec_allows_no_decreases_clause|unsafe|panic!|unreachable!" src/
```

Expected output: only `#![forbid(unsafe_code)]` and doc comments (zero proof escapes, zero termination escapes).

## Scope & Limitations

- **What this proves:**
  1. **Memory, bounds, overflow, panic, and termination freedom** across all 15 Rust files (covering all 13 upstream modules).
  2. **Universal primitive and algebraic theorems** (GF(2^128) arithmetic, Keccak-f, RMFE multiplication homomorphism, linear-layer adjointness, Frobenius ring-switch identities, LeanDA PoW grinding and binding, WHIR novel-basis split, sparse-bytecode MLE, suffix padding MLE, stack alignment, pruned batch Merkle reconstruction, and Keccak/layout coverage invariants).
  3. **End-to-end machine-checked `<==>` functional refinement** proving that executable Rust `verify_execution` and `verify_keccak_batch` accept a `(bytecode, public_input, proof)` tuple if and only if the clean-room mathematical protocol specification (`src/protocol_spec.rs`, mirroring `leanVM/formal/Statement/Verifier/*.lean`) accepts it.
  4. **Bit-for-bit runtime parity** against upstream `leanvm-rust-verify` across 12 real proofs and 1,692 mutations (1,704/1,704 cases, 0 diffs).
- **What remains open:**
  1. **Probabilistic cryptographic IOP & VM soundness** (knowledge extraction, Schwartz-Zippel, WHIR proximity, Fiat-Shamir ROM soundness bounds, and LeanISA execution trace extraction from an accepting proof), which is better suited to a second higher-order proof assistant (Rocq or Isabelle).
  2. **Cross-language trust boundary:** `src/protocol_spec.rs` is written independently in Verus to mirror `leanVM/formal/Statement/Verifier/*.lean` (`c2212e53be`) and audited line-by-line against it; there is no machine-checked proof linking the Lean 4 AST directly to the Verus `spec fn` AST, and this crate is a standalone port rather than in-place annotations on upstream `crates/verifier`.

## Upstream Target

- Repository: `leanEthereum/leanVM`
- Commit: `c2212e53be` (`crates/verifier/src/` and `formal/Statement/Verifier/`)
- Verification tool: Verus (`0.2026.12.06.d8ac11a`, Z3 SMT backend)
- License: Dual-licensed under MIT or Apache-2.0 (`LICENSE-MIT`, `LICENSE-APACHE`)
