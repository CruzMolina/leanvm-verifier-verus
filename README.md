# `leanvm-verifier-verus`

Independent Verus (Z3/SMT) verification of [`leanEthereum/leanVM`](https://github.com/leanEthereum/leanVM)'s Rust verifier (`crates/verifier`, pinned to commit `c2212e53be`) with zero Lean 4 kernel overlap (**Part 1: executable implementation safety, 100% termination, and universal primitive/algebraic proofs**; end-to-end IOP/VM soundness is Part 2).

## Summary of Results

- **Full-crate formal verification:** `1,163 verified, 0 errors` across all 13 upstream verifier modules (factored into 14 Rust source files, 17,002 verified LOC vs. 3,673 upstream LOC; ~20s wall time on `verus 0.2026.12.06.d8ac11a`, Z3 SMT backend).
- **Zero proof escapes & 100% termination proved:** `#![forbid(unsafe_code)]`, zero `admit()`, zero `assume(...)`, zero `#[verifier::external_body]`, zero `#[verifier::exec_allows_no_decreases_clause]`, zero `unsafe` blocks, zero exec-mode `panic!`/`unwrap()`/`expect()`, and zero external crate dependencies.
- **100% panic, bounds, arithmetic-overflow, and termination freedom** proved across every verifier entry point (`verify_execution`, `replay_unchecked`, `verify_keccak_batch`, `Bytecode::new`, `Bytecode::evaluate`, `da::membership_challenge`, `da::digest`).
- **Bit-for-bit runtime parity on real `leanVM` proofs:** Compiled via `verus --compile -O` and verified on all **12/12** exported `leanEthereum/leanVM` execution proof fixtures (covering PCS inverse rates 1 through 4: `chain4-rate1`, `wots-walk-rate1`, `hash-slices-rate1`, `chain300-rate2`, `conditionals-rate2`, `heapbuf-dyn-rate2`, `hash-heap-chain-rate3`, `match-arms-rate3`, `chain1000-rate3`, `fibonacci-rate4`, `hint-rate4`, `unroll-rate4`), with `replay_unchecked` matching `verify_execution` identically on every fixture.
- **1,704/1,704 differential parity against upstream `leanvm-rust-verify`:** Tested on all 12 honest fixtures plus 1,692 structured and random mutations (truncations, trailing bytes, header/announced-size edits, single-bit flips across the full proof span, public-input mutations, and malformed bytecodes): **0 verdict mismatches, 0 exact error-message differences across 25 distinct rejection reasons, and 0 panics** (2.67s wall time with `-O`, vs. 1.83s upstream).

## Motivation

In December 2026, Vitalik Buterin highlighted the value of a second, independent formal verification of `leanVM`'s verifier outside Lean 4 to achieve both **specification diversity** and **proof-kernel diversity** (avoiding single-toolchain reliance on Lean's kernel).

This repository re-implements and formally verifies all 13 upstream modules of `leanEthereum/leanVM/crates/verifier` (3,673 upstream LOC across 13 files, structured as 14 verified files here with `VerifierError` factored into `src/error.rs`, totaling 17,002 verified LOC) directly in Verus (Z3/SMT), replacing upstream PRNG sanity checks with universal mathematical theorems proved over all inputs.

## Verified Modules & Key Theorems

| Module | Upstream LOC | Verified LOC | What Is Formally Verified in Verus (Z3/SMT) |
|---|---:|---:|---|
| `src/error.rs` | 0 *(from `lib.rs`)* | 50 | Complete 27-variant `VerifierError` enum and `require` error propagation. |
| `src/field.rs` | 404 | 3,381 | Bit-exact equivalence of two-fold `0x1B` reduction (`reduce == ref_reduce_spec` mod $x^{64}+x^4+x^3+x+1$), `times_x`, `spread`, 4-class nibble `clmul_low`, `rev64`, `clmul`, `base_mul`, Karatsuba `E::mul_e` over $E = K[y]/(y^2 + xy + 1) = \mathrm{GF}(2^{128})$, Itoh-Tsujii inversion `K::inv`, `E::inv`, `E::frobenius` norm-in-$K$, 6-bit windowed linear multiplier `Scaled::mul(a) == e_mul_spec(a, r)`, full commutative ring axioms, Freshman's Dream, and **Fermat's Little Theorem for `E::GEN`** ($g^{2^{64}} = g$). |
| `src/hash.rs` | 156 | 782 | Full FIPS 202 `keccak_f` (including closed-form bijection proof of `KECCAK_PI`), 136-byte sponge absorption with `0x01 \|\| 0^* \|\| 0x80` padding, and exact little-endian `u64 <-> [u8; 8]` and `Digest::halves <-> Digest::from_halves` bijections. |
| `src/merkle.rs` | 25 | 127 | `hash_pair`, `hash_leaf`, `MerklePath`, and recursive bottom-up `merkle_path_root_spec`. |
| `src/multilinear.rs` | 148 | 1,989 | Exact `log2_ceil` and `log2_strict` bi-implications (including the $v > 2^{63}$ boundary), Kronecker delta `eq_eval`, `eq_kernel` partition of unity, `multilinear_eval` / `multilinear_eval_k` exact dot-product equivalence, **Lemma `lem:suffix`** (`padding_weight(point, n) == MLE([z >= n], point)` universally), **`index_mle == MLE([1, g, g^2, ...])`**, Horner `poly_eval == sum_i c_i x^i`, and `stack_offsets` power-of-two alignment + pairwise disjointness (pigeonhole bijection proof). |
| `src/ring_switch.rs` | 125 | 773 | Full Frobenius endomorphism algebra over $\mathrm{GF}(2^{128})$ and three **universal theorems** replacing the upstream 1-sample PRNG test: `Phi(v) == sum_{k<64} c_k v^{2^k}`, `W(u) == Phi(eq(r, u))` for all Boolean $u$, and `ring_target(s, f, g) == poly_eval(s.map(Phi), E::GEN)` for all $(s, f, g)$. |
| `src/da.rs` | 43 | 183 | LeanDA `try_membership_nonce` (exact PoW bi-implication and squeezed challenge equality), terminating minimal-nonce `membership_challenge` (`decreases u64::MAX - nonce`, surfacing `membership_challenge_post_spec` directly in `ensures`), `digest_with_challenge`, and exact `H(root \|\| z.c0 \|\| z.c1 \|\| 0 \|\| 0)` binding. |
| `src/transcript.rs` | 388 | 1,847 | Duplex Keccak sponge state machine, universal `grinding_bits` security bound (`numerator <= 2^(out + 128 - SECURITY_BITS)` for all `u128`), exact sumcheck round-polynomial identities (`q(0)+q(1) == claim` and `(1+r)q(0)+r q(1) == claim`), cursor-exhaustion enforcement (`finish`), and **end-to-end pruned batch Merkle soundness** proving every reconstructed `MerklePath` hashes bottom-up to `root` with verified zero-prefix padding. |
| `src/bytecode.rs` | 152 | 856 | LeanISA program encoding validation (`is_valid_encoding_of_a_leanisa_program`), Fiat-Shamir IV binding (`keccak("leanvm-v1" \|\| words_le)`), and **universal sparse-bucket MLE equivalence** proving `Bytecode::evaluate(point) == mle_eval_spec(raw_words, point)` for all points and all valid programs. |
| `src/keccak.rs` | 335 | 2,275 | **Universal RMFE multiplication homomorphism theorem** (`project(carryless(embed(a), embed(b))) == a & b` for all $2^{32}$ pairs `(a, b): (u16, u16)`), **universal linear-layer adjointness theorem** (`<w, L(a)> == <L^T(w), a>` for all $w, a \in E^{1600}$), `along` inverse property, and full 24-round Keccak GKR reduction (`verify_keccak`). |
| `src/whir.rs` | 482 | 1,524 | Complete WHIR ladder geometry (`derive_config`), subspace normalizers (`Subspace`), novel polynomial basis (`novel_basis`, `novel_eval`), **universal `What_mu` high-part split theorem** (`novel_eval(low \|\| high, what) == novel_eval(low, what) + novel_eval(high, what) * what[mu]`), query sampling bounds, affine row folding, concrete `GluedWeight` / `StackClaim` evaluation (zero opaque `Box<dyn Fn>`), and `verify_whir`. |
| `src/layout.rs` | 702 | 1,835 | Symbolic degree-<=2 `Form` with **universal `add_scaled` linearity**, **Keccak 25-lane cell coverage theorem** (even and odd layouts), **`q_keccak` spare-slot disjointness theorem**, all 6 LeanISA instruction tables (`XOR`, `MUL`, `SET`, `DEREF`, `JUMP`, `KECCAK`), and verified `build_layout` / `committed_lanes`. |
| `src/bus.rs` | 306 | 874 | Batched 3-tree GKR grand-product verifier (`verify_gkr_grand_products`), framework + padding bus decomposition (`verify_bus_balance`), and back-loaded 6-table sumcheck (`table_sumcheck`). |
| `src/lib.rs` | 407 | 506 | End-to-end verified `verify_stacked_opening`, `read_ood`, `verify_keccak_batch` (including overflowing `log_steps` rejection), `walk`, `verify_execution`, and `replay_unchecked`. |
| **Total** | **3,673** *(13 files)* | **17,002** *(14 files)* | **1,163 verified items, 0 errors, 0 escapes, 100% termination proved.** |

## Reproducing Verification & Tests

Set `VERUS_DIR` to your Verus binary directory (the directory containing `verus`, `libvstd.rlib`, and `libverus_builtin.rlib`).

### 1. Run Full Verus Formal Verification (All 14 Files)

```bash
verus --crate-type=lib --triggers-mode silent src/lib.rs
```

Expected output: `verification results:: 1163 verified, 0 errors`.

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

- **What this proves:** Complete memory/bounds/overflow/panic/termination freedom of all 14 verifier source files (covering all 13 upstream modules), exact cryptographic primitive and algebraic sub-protocol correctness (GF(2^128) arithmetic, Keccak-f, RMFE multiplication homomorphism, linear-layer adjointness, Frobenius ring-switch identities, LeanDA PoW grinding and binding, WHIR novel-basis split, sparse-bytecode MLE, suffix padding MLE, stack alignment, pruned batch Merkle reconstruction, and Keccak/layout coverage invariants), plus exact bit-for-bit differential equivalence against upstream `leanVM` across 12 real proofs and 1,692 mutations.
- **What remains future work:** Proving full cryptographic soundness (knowledge extraction / soundness error bounds) of the end-to-end interactive oracle proof (IOP) protocol itself in Verus, and formalizing a machine-checked refinement proof linking the Rust AST directly to Lean 4's `LeanVM.Protocol` specification.

## Upstream Target

- Repository: `leanEthereum/leanVM`
- Commit: `c2212e53be` (`crates/verifier/src/`)
- Verification tool: Verus (`0.2026.12.06.d8ac11a`, Z3 SMT backend)
- License: Dual-licensed under MIT or Apache-2.0 (`LICENSE-MIT`, `LICENSE-APACHE`)
