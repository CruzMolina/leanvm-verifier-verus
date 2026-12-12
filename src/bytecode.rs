//! Verified LeanISA bytecode preparation, Fiat-Shamir IV binding, and sparse-block
//! multilinear evaluation (`Bytecode::evaluate == multilinear_eval` universally).
//!
//! Independently verified in Verus (Z3/SMT backend) against `leanEthereum/leanVM`'s
//! `crates/verifier/src/bytecode.rs` with zero `admit()`, zero `assume()`, and zero `external_body`.

use vstd::prelude::*;
use crate::error::{VerifierError, require};
use crate::field::{
    E, K, e_add_spec, e_mul_spec, e_one, e_zero,
    lemma_e_add_assoc, lemma_e_add_comm, lemma_e_add_zero,
    lemma_e_mul_assoc, lemma_e_mul_comm, lemma_e_mul_distrib_left, lemma_e_mul_distrib_right,
    lemma_e_mul_one, lemma_e_mul_zero, pow2,
};
use crate::hash::{Digest, keccak_hash, keccak_hash_spec, u64_to_le_byte_spec, u64_to_le_seq, write_u64_le};
use crate::multilinear::{
    bits_e_spec, dot_spec, e_sum_spec, eq_eval_spec, eq_kernel, eq_kernel_spec,
    lemma_dot_eq_sum, lemma_e_sum_concat, lemma_e_sum_scale_right, lemma_eq_eval_concat,
    lemma_pow2_add_ml, lemma_pow2_mono, lemma_pow2_pos, lemma_pow2_u64_shift, log2_strict, mle_eval_spec,
};

verus! {

pub const BUS_BITS: usize = 4;
pub const MAX_LOG_BYTECODE: usize = 30;
pub const OP_DEREF: usize = 3;
pub const OP_KECCAK: usize = 5;
pub const TAG: [u8; 9] = [108u8, 101u8, 97u8, 110u8, 118u8, 109u8, 45u8, 118u8, 49u8]; // b"leanvm-v1"

/// How many low coordinates one block of `Bytecode::evaluate` spans (`2^14 = 16384`).
pub const BLOCK_LOG: usize = 14;
pub const BLOCK_SIZE: usize = 16384;

pub open spec fn lift_k_seq(words: Seq<u64>) -> Seq<E> {
    Seq::new(words.len(), |i: int| E { c0: words[i], c1: 0u64 })
}

pub open spec fn bucket_positions_sum(at: Seq<u16>, weights: Seq<E>) -> E
    decreases at.len(),
{
    if at.len() == 0 {
        e_zero()
    } else {
        e_add_spec(bucket_positions_sum(at.drop_last(), weights), weights[at.last() as int])
    }
}

pub open spec fn block_buckets_eval(buckets: Seq<(K, Vec<u16>)>, weights: Seq<E>) -> E
    decreases buckets.len(),
{
    if buckets.len() == 0 {
        e_zero()
    } else {
        let last = buckets.last();
        let term = e_mul_spec(
            bucket_positions_sum(last.1@, weights),
            E { c0: last.0.0, c1: 0u64 },
        );
        e_add_spec(block_buckets_eval(buckets.drop_last(), weights), term)
    }
}

pub open spec fn buckets_positions_in_bounds(buckets: Seq<(K, Vec<u16>)>, limit: nat) -> bool {
    forall|b: int, p: int|
        0 <= b < buckets.len() && 0 <= p < buckets[b].1@.len() ==>
        (#[trigger] buckets[b].1@[p] as nat) < limit
}

pub open spec fn buckets_match_words(buckets: Seq<(K, Vec<u16>)>, words: Seq<u64>) -> bool {
    buckets_positions_in_bounds(buckets, words.len()) &&
    forall|weights: Seq<E>| weights.len() == words.len() ==>
        #[trigger] block_buckets_eval(buckets, weights) == dot_spec(lift_k_seq(words), weights)
}

/// Updating bucket `idx` by appending position `pos` adds `weights[pos] * word` to `block_buckets_eval`!
proof fn lemma_buckets_push_pos(
    old_buckets: Seq<(K, Vec<u16>)>,
    new_buckets: Seq<(K, Vec<u16>)>,
    idx: int,
    pos: u16,
    weights: Seq<E>,
)
    requires
        0 <= idx < old_buckets.len(),
        new_buckets.len() == old_buckets.len(),
        forall|b: int| 0 <= b < old_buckets.len() && b != idx ==> new_buckets[b] == old_buckets[b],
        new_buckets[idx].0 == old_buckets[idx].0,
        new_buckets[idx].1@ == old_buckets[idx].1@.push(pos),
        (pos as int) < weights.len(),
    ensures
        block_buckets_eval(new_buckets, weights) == e_add_spec(
            block_buckets_eval(old_buckets, weights),
            e_mul_spec(E { c0: old_buckets[idx].0.0, c1: 0u64 }, weights[pos as int]),
        ),
    decreases old_buckets.len(),
{
    let n = old_buckets.len();
    let word_e = E { c0: old_buckets[idx].0.0, c1: 0u64 };
    let add_val = e_mul_spec(word_e, weights[pos as int]);
    if idx == n - 1 {
        assert(new_buckets.drop_last() =~= old_buckets.drop_last());
        let old_sum = bucket_positions_sum(old_buckets.last().1@, weights);
        assert(new_buckets.last().1@.drop_last() =~= old_buckets.last().1@);
        assert(new_buckets.last().1@.last() == pos);
        lemma_e_mul_distrib_left(old_sum, weights[pos as int], word_e);
        lemma_e_mul_comm(weights[pos as int], word_e);
        lemma_e_add_assoc(block_buckets_eval(old_buckets.drop_last(), weights), e_mul_spec(old_sum, word_e), add_val);
    } else {
        let old_p = old_buckets.drop_last();
        let new_p = new_buckets.drop_last();
        lemma_buckets_push_pos(old_p, new_p, idx, pos, weights);
        assert(new_buckets.last() == old_buckets.last());
        let last_term = e_mul_spec(
            bucket_positions_sum(old_buckets.last().1@, weights),
            E { c0: old_buckets.last().0.0, c1: 0u64 },
        );
        let base = block_buckets_eval(old_p, weights);
        lemma_e_add_assoc(base, add_val, last_term);
        lemma_e_add_comm(add_val, last_term);
        lemma_e_add_assoc(base, last_term, add_val);
    }
}

/// Pure LeanISA program encoding check (exact match to upstream `is_valid_encoding_of_a_leanisa_program`).
pub fn is_valid_encoding_of_a_leanisa_program(stacked_bytecode: &[u64]) -> (out: bool)
    ensures
        out ==> (
            stacked_bytecode.len() >= 16 &&
            stacked_bytecode.len() % 16 == 0 &&
            exists|k: nat| k >= BUS_BITS && k <= MAX_LOG_BYTECODE + BUS_BITS && stacked_bytecode@.len() == pow2(k)
        ),
{
    let n = stacked_bytecode.len() >> BUS_BITS;
    let Ok(log_n) = log2_strict(n as u64) else {
        return false;
    };
    if log_n > MAX_LOG_BYTECODE {
        return false;
    }
    proof {
        lemma_pow2_pos(log_n as nat);
        lemma_pow2_u64_shift(log_n as nat);
        lemma_pow2_mono(log_n as nat, MAX_LOG_BYTECODE as nat);
        assert((1u64 << 30u64) == 1_073_741_824u64) by (bit_vector);
        lemma_pow2_u64_shift(30);
    }
    if n > usize::MAX / 16 || stacked_bytecode.len() != 16 * n {
        return false;
    }
    let mut pc: usize = 0;
    while pc < n
        invariant
            0 <= pc <= n,
            n as nat == pow2(log_n as nat),
            log_n <= MAX_LOG_BYTECODE,
            stacked_bytecode.len() == 16 * n,
        decreases n - pc,
    {
        if stacked_bytecode[pc] != 0 || stacked_bytecode[n + pc] != 0 || stacked_bytecode[2 * n + pc] != 0 {
            return false;
        }
        let op_word = stacked_bytecode[3 * n + pc];
        let mut op_found: Option<usize> = None;
        let mut op: usize = 0;
        while op <= OP_KECCAK
            invariant
                0 <= op <= OP_KECCAK + 1,
            decreases OP_KECCAK + 1 - op,
        {
            if op_word == (1u64 << (op as u64)) {
                op_found = Some(op);
                break;
            }
            op = op + 1;
        }
        match op_found {
            None => return false,
            Some(OP_DEREF) => {
                let s7 = stacked_bytecode[7 * n + pc];
                let s8 = stacked_bytecode[8 * n + pc];
                let ok78 = (s7 == 0 && s8 == 0) || (s7 == 1 && s8 == 0) || (s7 == 0 && s8 == 1);
                if !ok78 {
                    return false;
                }
                let mut s: usize = 9;
                while s < 16
                    invariant
                        9 <= s <= 16,
                        stacked_bytecode.len() == 16 * n,
                        pc < n,
                    decreases 16 - s,
                {
                    proof {
                        assert(s * n + pc < 16 * n) by (nonlinear_arith)
                            requires 9 <= s < 16, pc < n;
                    }
                    if stacked_bytecode[s * n + pc] != 0 {
                        return false;
                    }
                    s = s + 1;
                }
            }
            Some(OP_KECCAK) => {
                let s12 = stacked_bytecode[12 * n + pc];
                let s13 = stacked_bytecode[13 * n + pc];
                let s14 = stacked_bytecode[14 * n + pc];
                let s15 = stacked_bytecode[15 * n + pc];
                let ok1415 = (s14 == 0 && s15 == 0) || (s14 == 1 && s15 == 0) || (s14 == 1 && s15 == 1);
                if s12 > 1 || s13 > 1 || !ok1415 {
                    return false;
                }
            }
            Some(_) => {
                let mut s: usize = 7;
                while s < 16
                    invariant
                        7 <= s <= 16,
                        stacked_bytecode.len() == 16 * n,
                        pc < n,
                    decreases 16 - s,
                {
                    proof {
                        assert(s * n + pc < 16 * n) by (nonlinear_arith)
                            requires 7 <= s < 16, pc < n;
                    }
                    if stacked_bytecode[s * n + pc] != 0 {
                        return false;
                    }
                    s = s + 1;
                }
            }
        }
        pc = pc + 1;
    }
    proof {
        let k: nat = (log_n + BUS_BITS) as nat;
        lemma_pow2_add_ml(log_n as nat, BUS_BITS as nat);
        assert(pow2(0) == 1);
        assert(pow2(1) == 2);
        assert(pow2(2) == 4);
        assert(pow2(3) == 8);
        assert(pow2(4) == 16);
        assert(stacked_bytecode@.len() == pow2(k));
    }
    true
}

/// Prepared stacked bytecode multilinear and its Fiat-Shamir IV.
#[derive(Clone)]
pub struct Bytecode {
    pub len: usize,
    pub fiat_shamir_iv: Digest,
    pub blocks: Vec<Vec<(K, Vec<u16>)>>,
    pub raw_words: Ghost<Seq<u64>>,
}

pub open spec fn bytecode_iv_preimage_spec(words: Seq<u64>) -> Seq<u8> {
    TAG@ + Seq::new(8 * words.len(), |i: int| u64_to_le_byte_spec(words[i / 8], (i % 8) as nat))
}

/// Bit-splitting lemma for `blk * 2^lo + pos` when `pos < 2^lo`:
/// `bits(blk * 2^lo + pos, lo + hi) == bits(pos, lo) || bits(blk, hi)`.
proof fn lemma_bits_split_block(blk: nat, pos: nat, lo: nat, hi: nat)
    requires
        pos < pow2(lo),
    ensures
        bits_e_spec(blk * pow2(lo) + pos, lo + hi) =~= bits_e_spec(pos, lo) + bits_e_spec(blk, hi),
{
    let bsz = pow2(lo);
    lemma_pow2_pos(lo);
    assert forall|j: int| 0 <= j < (lo + hi) as int implies
        bits_e_spec(blk * bsz + pos, lo + hi)[j] == (bits_e_spec(pos, lo) + bits_e_spec(blk, hi))[j]
    by {
        if j < lo as int {
            let jn = j as nat;
            lemma_pow2_add_ml(jn, (lo - jn) as nat);
            assert(bsz == pow2(jn) * pow2((lo - jn) as nat));
            assert((lo - jn) >= 1);
            let h = pow2(((lo - jn) - 1) as nat);
            lemma_pow2_pos(((lo - jn) - 1) as nat);
            assert(pow2((lo - jn) as nat) == 2 * h);
            lemma_pow2_pos(jn);
            assert((blk * (pow2(jn) * (2 * h)) + pos) / pow2(jn) == pos / pow2(jn) + 2 * (blk * h))
                by (nonlinear_arith)
                requires pow2(jn) >= 1, h >= 1;
            assert((pos / pow2(jn) + 2 * (blk * h)) % 2 == (pos / pow2(jn)) % 2);
        } else {
            let k = (j - lo as int) as nat;
            lemma_pow2_add_ml(lo, k);
            lemma_pow2_pos(k);
            assert(pow2(j as nat) == bsz * pow2(k));
            assert((blk * bsz + pos) / (bsz * pow2(k)) == blk / pow2(k)) by (nonlinear_arith)
                requires pos < bsz, bsz >= 1, pow2(k) >= 1;
        }
    };
}

impl Bytecode {
    pub open spec fn raw_words_spec(&self) -> Seq<u64> {
        self.raw_words@
    }

    pub open spec fn wf(&self) -> bool {
        self.raw_words@.len() == self.len &&
        self.fiat_shamir_iv.0@ == keccak_hash_spec(bytecode_iv_preimage_spec(self.raw_words@)) &&
        self.blocks.len() == (self.len + BLOCK_SIZE - 1) / (BLOCK_SIZE as int) &&
        (forall|bi: int| 0 <= bi < self.blocks@.len() ==> ({
            let start = bi * (BLOCK_SIZE as int);
            let end = if start + (BLOCK_SIZE as int) <= self.len as int {
                start + (BLOCK_SIZE as int)
            } else {
                self.len as int
            };
            buckets_match_words(#[trigger] self.blocks@[bi]@, self.raw_words@.subrange(start, end))
        }))
    }

    pub fn fiat_shamir_iv(&self) -> (out: [u8; 32])
        ensures
            out == self.fiat_shamir_iv.0,
    {
        self.fiat_shamir_iv.0
    }

    pub fn len(&self) -> (out: usize)
        ensures
            out == self.len,
    {
        self.len
    }

    pub fn is_empty(&self) -> (out: bool)
        ensures
            out == (self.len == 0),
    {
        self.len == 0
    }

    /// Prepares a valid LeanISA bytecode: binds `fiat_shamir_iv` to `TAG || words_le` and
    /// builds verified sparse-value block tables whose evaluation equals `multilinear_eval`!
    pub fn new(stacked_bytecode: &[u64]) -> (res: Result<Self, VerifierError>)
        requires
            stacked_bytecode.len() <= (usize::MAX - 16) / 8,
        ensures
            res is Ok ==> (
                res.unwrap().wf() &&
                res.unwrap().raw_words@ == stacked_bytecode@
            ),
    {
        require(
            is_valid_encoding_of_a_leanisa_program(stacked_bytecode),
            VerifierError::BytecodeShape,
        )?;
        // Build `TAG || stacked_bytecode_le_bytes` for Fiat-Shamir IV.
        let mut iv_preimage: Vec<u8> = Vec::new();
        let mut ti: usize = 0;
        while ti < TAG.len()
            invariant
                0 <= ti <= TAG.len(),
                iv_preimage@ == TAG@.subrange(0, ti as int),
            decreases TAG.len() - ti,
        {
            iv_preimage.push(TAG[ti]);
            ti = ti + 1;
        }
        let mut wi: usize = 0;
        while wi < stacked_bytecode.len()
            invariant
                0 <= wi <= stacked_bytecode.len(),
                iv_preimage.len() == 9 + 8 * wi,
                iv_preimage@.subrange(0, 9) == TAG@,
                forall|k: int| 0 <= k < 8 * wi ==>
                    #[trigger] iv_preimage@[9 + k] == u64_to_le_byte_spec(stacked_bytecode@[k / 8], (k % 8) as nat),
            decreases stacked_bytecode.len() - wi,
        {
            let bs = write_u64_le(stacked_bytecode[wi]);
            let mut bi: usize = 0;
            while bi < 8
                invariant
                    0 <= wi < stacked_bytecode.len(),
                    0 <= bi <= 8,
                    bs@ == u64_to_le_seq(stacked_bytecode@[wi as int]),
                    iv_preimage.len() == 9 + 8 * wi + bi,
                    iv_preimage@.subrange(0, 9) == TAG@,
                    forall|k: int| 0 <= k < 8 * wi + bi ==>
                        #[trigger] iv_preimage@[9 + k] == u64_to_le_byte_spec(stacked_bytecode@[k / 8], (k % 8) as nat),
                decreases 8 - bi,
            {
                let ghost pos = 8 * (wi as int) + (bi as int);
                iv_preimage.push(bs[bi]);
                proof {
                    assert(pos / 8 == wi as int && pos % 8 == bi as int);
                }
                bi = bi + 1;
            }
            wi = wi + 1;
        }
        proof {
            let spec_iv = bytecode_iv_preimage_spec(stacked_bytecode@);
            assert(iv_preimage@.len() == spec_iv.len());
            assert forall|i: int| 0 <= i < iv_preimage@.len() implies iv_preimage@[i] == spec_iv[i] by {
                if i < 9 {
                    assert(iv_preimage@.subrange(0, 9)[i] == TAG@[i]);
                } else {
                    let k = i - 9;
                    assert(iv_preimage@[9 + k] == u64_to_le_byte_spec(stacked_bytecode@[k / 8], (k % 8) as nat));
                }
            };
            assert(iv_preimage@ =~= spec_iv);
        }
        let fiat_shamir_iv = keccak_hash(iv_preimage.as_slice());

        // Partition into blocks of `BLOCK_SIZE = 2^14` and group identical nonzero words.
        let n_blocks = (stacked_bytecode.len() + BLOCK_SIZE - 1) / BLOCK_SIZE;
        let mut blocks: Vec<Vec<(K, Vec<u16>)>> = Vec::new();
        let mut blk_idx: usize = 0;
        while blk_idx < n_blocks
            invariant
                0 <= blk_idx <= n_blocks,
                n_blocks == (stacked_bytecode.len() + BLOCK_SIZE - 1) / (BLOCK_SIZE as int),
                blocks.len() == blk_idx,
                forall|bi: int| 0 <= bi < blk_idx ==> ({
                    let start = bi * (BLOCK_SIZE as int);
                    let end = if start + (BLOCK_SIZE as int) <= stacked_bytecode@.len() {
                        start + (BLOCK_SIZE as int)
                    } else {
                        stacked_bytecode@.len() as int
                    };
                    buckets_match_words(#[trigger] blocks@[bi]@, stacked_bytecode@.subrange(start, end))
                }),
            decreases n_blocks - blk_idx,
        {
            let start = blk_idx * BLOCK_SIZE;
            let rem = stacked_bytecode.len() - start;
            let blk_len = if rem < BLOCK_SIZE { rem } else { BLOCK_SIZE };
            let ghost blk_words = stacked_bytecode@.subrange(start as int, (start + blk_len) as int);
            let mut buckets: Vec<(K, Vec<u16>)> = Vec::new();
            let mut pos: usize = 0;
            while pos < blk_len
                invariant
                    0 <= pos <= blk_len <= BLOCK_SIZE,
                    start + blk_len <= stacked_bytecode.len(),
                    blk_words == stacked_bytecode@.subrange(start as int, (start + blk_len) as int),
                    buckets_match_words(buckets@, blk_words.subrange(0, pos as int)),
                decreases blk_len - pos,
            {
                let word = stacked_bytecode[start + pos];
                let ghost old_buckets = buckets@;
                if word != 0 {
                    // Find existing bucket for `K(word)` or append a new one.
                    let mut found: Option<usize> = None;
                    let mut bi: usize = 0;
                    while bi < buckets.len()
                        invariant
                            0 <= bi <= buckets.len(),
                            found is Some ==> (
                                found.unwrap() < buckets.len() &&
                                buckets@[found.unwrap() as int].0.0 == word
                            ),
                        decreases buckets.len() - bi,
                    {
                        if buckets[bi].0.0 == word {
                            found = Some(bi);
                            break;
                        }
                        bi = bi + 1;
                    }
                    match found {
                        Some(idx) => {
                            let mut entry = buckets.remove(idx);
                            entry.1.push(pos as u16);
                            buckets.insert(idx, entry);
                            proof {
                                assert(buckets.len() == old_buckets.len());
                                assert forall|b: int| 0 <= b < old_buckets.len() && b != idx as int implies
                                    buckets@[b] == old_buckets[b] by {};
                                assert(buckets@[idx as int].0 == old_buckets[idx as int].0);
                                assert(buckets@[idx as int].1@ == old_buckets[idx as int].1@.push(pos as u16));
                                assert forall|weights: Seq<E>| weights.len() == pos + 1 implies
                                    #[trigger] block_buckets_eval(buckets@, weights) ==
                                        dot_spec(lift_k_seq(blk_words.subrange(0, (pos + 1) as int)), weights)
                                by {
                                    let w_prev = weights.drop_last();
                                    lemma_buckets_eval_prefix_weights(old_buckets, w_prev, weights);
                                    lemma_buckets_push_pos(old_buckets, buckets@, idx as int, pos as u16, weights);
                                    assert(lift_k_seq(blk_words.subrange(0, (pos + 1) as int)).drop_last() =~=
                                        lift_k_seq(blk_words.subrange(0, pos as int)));
                                };
                            }
                        }
                        None => {
                            let mut at: Vec<u16> = Vec::new();
                            at.push(pos as u16);
                            buckets.push((K(word), at));
                            proof {
                                assert forall|weights: Seq<E>| weights.len() == pos + 1 implies
                                    #[trigger] block_buckets_eval(buckets@, weights) ==
                                        dot_spec(lift_k_seq(blk_words.subrange(0, (pos + 1) as int)), weights)
                                by {
                                    let w_prev = weights.drop_last();
                                    lemma_buckets_eval_prefix_weights(old_buckets, w_prev, weights);
                                    assert(buckets@.drop_last() =~= old_buckets);
                                    let last_at = buckets@.last().1@;
                                    assert(last_at.drop_last() =~= Seq::<u16>::empty());
                                    assert(bucket_positions_sum(Seq::<u16>::empty(), weights) == e_zero());
                                    lemma_e_add_zero(weights[pos as int]);
                                    assert(bucket_positions_sum(last_at, weights) == weights[pos as int]);
                                    lemma_e_mul_comm(weights[pos as int], E { c0: word, c1: 0u64 });
                                    assert(lift_k_seq(blk_words.subrange(0, (pos + 1) as int)).drop_last() =~=
                                        lift_k_seq(blk_words.subrange(0, pos as int)));
                                };
                            }
                        }
                    }
                } else {
                    proof {
                        assert forall|weights: Seq<E>| weights.len() == pos + 1 implies
                            #[trigger] block_buckets_eval(buckets@, weights) ==
                                dot_spec(lift_k_seq(blk_words.subrange(0, (pos + 1) as int)), weights)
                        by {
                            let w_prev = weights.drop_last();
                            lemma_buckets_eval_prefix_weights(old_buckets, w_prev, weights);
                            assert(lift_k_seq(blk_words.subrange(0, (pos + 1) as int)).drop_last() =~=
                                lift_k_seq(blk_words.subrange(0, pos as int)));
                            lemma_e_mul_zero(weights[pos as int]);
                            lemma_e_add_zero(dot_spec(lift_k_seq(blk_words.subrange(0, pos as int)), w_prev));
                        };
                    }
                }
                pos = pos + 1;
            }
            proof {
                assert(blk_words.subrange(0, blk_len as int) =~= blk_words);
            }
            blocks.push(buckets);
            blk_idx = blk_idx + 1;
        }
        Ok(Self {
            len: stacked_bytecode.len(),
            fiat_shamir_iv,
            blocks,
            raw_words: Ghost(stacked_bytecode@),
        })
    }

    /// Evaluates the prepared bytecode at an LSB-first `point`.
    /// Formally verified equal to `mle_eval_spec(lift_k_seq(self.raw_words@), point@)` UNIVERSALLY!
    pub fn evaluate(&self, point: &[E]) -> (res: Result<E, VerifierError>)
        requires
            self.wf(),
            point.len() <= 34,
        ensures
            res is Ok ==> (
                self.len as nat == pow2(point@.len()) &&
                res.unwrap() == mle_eval_spec(lift_k_seq(self.raw_words@), point@)
            ),
            res is Err ==> (
                res == Err::<E, VerifierError>(VerifierError::MultilinearSize) &&
                self.len as nat != pow2(point@.len())
            ),
    {
        let expected_u64: u64 = 1u64 << (point.len() as u64);
        proof {
            lemma_pow2_u64_shift(point@.len());
        }
        if (self.len as u64) != expected_u64 {
            return Err(VerifierError::MultilinearSize);
        }
        let split = if point.len() < BLOCK_LOG { point.len() } else { BLOCK_LOG };
        let mut low_pt: Vec<E> = Vec::new();
        let mut i: usize = 0;
        while i < split
            invariant
                0 <= i <= split <= point.len(),
                low_pt@ == point@.subrange(0, i as int),
            decreases split - i,
        {
            low_pt.push(point[i]);
            i = i + 1;
        }
        let mut high_pt: Vec<E> = Vec::new();
        let mut j: usize = split;
        while j < point.len()
            invariant
                split <= j <= point.len(),
                high_pt@ == point@.subrange(split as int, j as int),
            decreases point.len() - j,
        {
            high_pt.push(point[j]);
            j = j + 1;
        }
        let low_weights = eq_kernel(low_pt.as_slice());
        let high_weights = eq_kernel(high_pt.as_slice());
        proof {
            lemma_pow2_u64_shift(split as nat);
            lemma_pow2_u64_shift((point.len() - split) as nat);
            lemma_pow2_add_ml(split as nat, (point.len() - split) as nat);
            assert(pow2(14) == BLOCK_SIZE as nat) by {
                lemma_pow2_u64_shift(14);
                assert((1u64 << 14u64) == 16384u64) by (bit_vector);
            };
            assert(self.blocks.len() == high_weights.len()) by {
                if point.len() <= BLOCK_LOG {
                    assert(high_pt@.len() == 0 && pow2(0) == 1);
                    assert(self.len <= BLOCK_SIZE && self.len >= 1) by {
                        lemma_pow2_pos(point@.len());
                        lemma_pow2_mono(point@.len(), 14);
                    };
                } else {
                    assert(split == BLOCK_LOG);
                    let q = pow2((point.len() - BLOCK_LOG) as nat);
                    lemma_pow2_pos((point.len() - BLOCK_LOG) as nat);
                    assert(self.len as nat == (BLOCK_SIZE as nat) * q);
                    assert(((BLOCK_SIZE as int) * (q as int) + (BLOCK_SIZE as int) - 1) / (BLOCK_SIZE as int) == q as int)
                        by (nonlinear_arith)
                        requires q >= 1, BLOCK_SIZE == 16384;
                    assert(self.blocks.len() == q);
                    assert(self.len == self.blocks.len() * BLOCK_SIZE) by (nonlinear_arith)
                        requires self.len as nat == (BLOCK_SIZE as nat) * q, self.blocks.len() == q;
                }
            };
            if point.len() > BLOCK_LOG {
                assert(self.len == self.blocks.len() * BLOCK_SIZE) by (nonlinear_arith)
                    requires self.len as nat == (BLOCK_SIZE as nat) * pow2((point.len() - BLOCK_LOG) as nat),
                        self.blocks.len() == pow2((point.len() - BLOCK_LOG) as nat);
            }
        }

        let mut total = E::ZERO;
        let mut bi: usize = 0;
        while bi < self.blocks.len()
            invariant
                0 <= bi <= self.blocks.len(),
                self.wf(),
                self.len as nat == pow2(point@.len()),
                split == if point.len() < BLOCK_LOG { point.len() } else { BLOCK_LOG },
                low_pt@ == point@.subrange(0, split as int),
                high_pt@ == point@.subrange(split as int, point.len() as int),
                low_weights@ == eq_kernel_spec(low_pt@),
                high_weights@ == eq_kernel_spec(high_pt@),
                self.blocks.len() == high_weights.len(),
                low_weights.len() as nat == pow2(split as nat),
                pow2(14) == BLOCK_SIZE as nat,
                point.len() <= BLOCK_LOG ==> (self.blocks.len() == 1 && low_weights.len() == self.len && self.len <= BLOCK_SIZE),
                point.len() > BLOCK_LOG ==> self.len == self.blocks.len() * BLOCK_SIZE,
                total == dot_spec(
                    lift_k_seq(self.raw_words@).subrange(0, (bi * low_weights.len()) as int),
                    eq_kernel_spec(point@).subrange(0, (bi * low_weights.len()) as int),
                ),
            decreases self.blocks.len() - bi,
        {
            let block = &self.blocks[bi];
            let mut blk_sum = E::ZERO;
            let mut b_i: usize = 0;
            let ghost blk_start: int = (bi as int) * (BLOCK_SIZE as int);
            let ghost blk_end: int = if blk_start + (BLOCK_SIZE as int) <= self.len as int {
                blk_start + (BLOCK_SIZE as int)
            } else {
                self.len as int
            };
            proof {
                assert(buckets_match_words(self.blocks@[bi as int]@, self.raw_words@.subrange(blk_start, blk_end)));
                assert(blk_start == (bi * low_weights.len()) as int && blk_end == ((bi + 1) * low_weights.len()) as int) by {
                    if point.len() <= BLOCK_LOG {
                        assert(bi == 0);
                        assert(blk_start == 0 && blk_end == self.len as int);
                        assert(low_weights.len() == self.len);
                        assert((bi * low_weights.len()) as int == 0 && ((bi + 1) * low_weights.len()) as int == low_weights.len() as int) by (nonlinear_arith)
                            requires bi == 0;
                    } else {
                        assert(split == BLOCK_LOG && low_weights.len() == BLOCK_SIZE);
                        assert(self.len == self.blocks.len() * BLOCK_SIZE);
                        assert(blk_start + (BLOCK_SIZE as int) <= self.len as int && blk_start + (BLOCK_SIZE as int) == ((bi + 1) * BLOCK_SIZE) as int) by (nonlinear_arith)
                            requires bi < self.blocks.len(), self.len == self.blocks.len() * BLOCK_SIZE, blk_start == (bi as int) * (BLOCK_SIZE as int);
                    }
                };
            }
            while b_i < block.len()
                invariant
                    0 <= b_i <= block.len(),
                    buckets_positions_in_bounds(block@, low_weights@.len()),
                    blk_sum == block_buckets_eval(block@.subrange(0, b_i as int), low_weights@),
                decreases block.len() - b_i,
            {
                let word = block[b_i].0;
                let at = &block[b_i].1;
                let mut pos_sum = E::ZERO;
                let mut pi: usize = 0;
                while pi < at.len()
                    invariant
                        0 <= pi <= at.len(),
                        buckets_positions_in_bounds(block@, low_weights@.len()),
                        b_i < block.len(),
                        at@ == block@[b_i as int].1@,
                        pos_sum == bucket_positions_sum(at@.subrange(0, pi as int), low_weights@),
                    decreases at.len() - pi,
                {
                    let idx_u16 = at[pi];
                    pos_sum = pos_sum.add_e(low_weights[idx_u16 as usize]);
                    proof {
                        assert(at@.subrange(0, (pi + 1) as int).drop_last() =~= at@.subrange(0, pi as int));
                    }
                    pi = pi + 1;
                }
                proof {
                    assert(at@.subrange(0, at.len() as int) =~= at@);
                }
                blk_sum = blk_sum.add_e(pos_sum.mul_k(word));
                proof {
                    assert(block@.subrange(0, (b_i + 1) as int).drop_last() =~= block@.subrange(0, b_i as int));
                }
                b_i = b_i + 1;
            }
            let contrib = high_weights[bi].mul_e(blk_sum);
            total = total.add_e(contrib);
            proof {
                assert(block@.subrange(0, block.len() as int) =~= block@);
                assert(block_buckets_eval(block@, low_weights@) ==
                    dot_spec(lift_k_seq(self.raw_words@.subrange(blk_start, blk_end)), low_weights@));
                lemma_block_dot_step(
                    self.raw_words@,
                    point@,
                    split as nat,
                    bi as nat,
                    low_weights@,
                    high_weights@,
                    blk_sum,
                );
            }
            bi = bi + 1;
        }
        proof {
            lemma_pow2_add_ml(split as nat, (point.len() - split) as nat);
            assert(self.blocks.len() * low_weights.len() == self.len);
            assert(lift_k_seq(self.raw_words@).subrange(0, self.len as int) =~= lift_k_seq(self.raw_words@));
            assert(eq_kernel_spec(point@).subrange(0, self.len as int) =~= eq_kernel_spec(point@));
        }
        Ok(total)
    }
}

proof fn lemma_bucket_pos_sum_prefix(at: Seq<u16>, w1: Seq<E>, w2: Seq<E>)
    requires
        w1.len() <= w2.len(),
        forall|i: int| 0 <= i < w1.len() ==> w1[i] == w2[i],
        forall|p: int| 0 <= p < at.len() ==> (at[p] as int) < w1.len(),
    ensures
        bucket_positions_sum(at, w1) == bucket_positions_sum(at, w2),
    decreases at.len(),
{
    if at.len() > 0 {
        lemma_bucket_pos_sum_prefix(at.drop_last(), w1, w2);
    }
}

proof fn lemma_buckets_eval_prefix_weights(buckets: Seq<(K, Vec<u16>)>, w1: Seq<E>, w2: Seq<E>)
    requires
        w1.len() <= w2.len(),
        forall|i: int| 0 <= i < w1.len() ==> w1[i] == w2[i],
        buckets_positions_in_bounds(buckets, w1.len()),
    ensures
        block_buckets_eval(buckets, w1) == block_buckets_eval(buckets, w2),
    decreases buckets.len(),
{
    if buckets.len() > 0 {
        lemma_buckets_eval_prefix_weights(buckets.drop_last(), w1, w2);
        lemma_bucket_pos_sum_prefix(buckets.last().1@, w1, w2);
    }
}

proof fn lemma_block_dot_step(
    raw_words: Seq<u64>,
    point: Seq<E>,
    split: nat,
    bi: nat,
    low_weights: Seq<E>,
    high_weights: Seq<E>,
    blk_sum: E,
)
    requires
        split <= point.len(),
        raw_words.len() == pow2(point.len()),
        low_weights == eq_kernel_spec(point.subrange(0, split as int)),
        high_weights == eq_kernel_spec(point.subrange(split as int, point.len() as int)),
        bi < high_weights.len(),
        blk_sum == dot_spec(
            lift_k_seq(raw_words.subrange((bi * low_weights.len()) as int, ((bi + 1) * low_weights.len()) as int)),
            low_weights,
        ),
    ensures
        e_add_spec(
            dot_spec(
                lift_k_seq(raw_words).subrange(0, (bi * low_weights.len()) as int),
                eq_kernel_spec(point).subrange(0, (bi * low_weights.len()) as int),
            ),
            e_mul_spec(high_weights[bi as int], blk_sum),
        ) == dot_spec(
            lift_k_seq(raw_words).subrange(0, ((bi + 1) * low_weights.len()) as int),
            eq_kernel_spec(point).subrange(0, ((bi + 1) * low_weights.len()) as int),
        ),
{
    let bsz = low_weights.len();
    let start = (bi * bsz) as int;
    let end = ((bi + 1) * bsz) as int;
    lemma_pow2_add_ml(split, (point.len() - split) as nat);
    assert(0 <= start && start <= end && end <= raw_words.len() && end - start == bsz) by (nonlinear_arith)
        requires
            bi < high_weights.len(),
            high_weights.len() == pow2((point.len() - split) as nat),
            bsz == pow2(split),
            raw_words.len() == pow2(point.len()),
            pow2(point.len()) == bsz * pow2((point.len() - split) as nat),
            start == (bi * bsz) as int,
            end == ((bi + 1) * bsz) as int;
    let lifted = lift_k_seq(raw_words);
    let eq_full = eq_kernel_spec(point);
    let blk_lifted = lifted.subrange(start, end);
    let blk_eq = eq_full.subrange(start, end);
    let hw = high_weights[bi as int];

    // Show `blk_eq[p] == low_weights[p] * hw` for all `p < bsz`:
    let p_lo = point.subrange(0, split as int);
    let p_hi = point.subrange(split as int, point.len() as int);
    assert(point =~= p_lo + p_hi);
    assert forall|p: int| 0 <= p < bsz implies blk_eq[p] == e_mul_spec(low_weights[p], hw) by {
        assert(blk_eq[p] == eq_full[start + p]);
        assert((start + p) as nat == bi * pow2(split) + (p as nat));
        lemma_bits_split_block(bi, p as nat, split, (point.len() - split) as nat);
        lemma_eq_eval_concat(
            bits_e_spec(p as nat, split),
            bits_e_spec(bi, (point.len() - split) as nat),
            p_lo,
            p_hi,
        );
    };
    // `dot(blk_lifted, blk_eq) == hw * dot(blk_lifted, low_weights)`:
    assert(blk_lifted =~= lift_k_seq(raw_words.subrange(start, end)));
    lemma_dot_eq_sum(blk_lifted, blk_eq);
    lemma_dot_eq_sum(blk_lifted, low_weights);
    let raw_prods = Seq::new(bsz, |p: int| e_mul_spec(blk_lifted[p], low_weights[p]));
    let full_prods = Seq::new(bsz, |p: int| e_mul_spec(blk_lifted[p], blk_eq[p]));
    let scaled_prods = Seq::new(bsz, |p: int| e_mul_spec(raw_prods[p], hw));
    assert forall|p: int| 0 <= p < bsz implies full_prods[p] == scaled_prods[p] by {
        lemma_e_mul_assoc(blk_lifted[p], low_weights[p], hw);
    };
    assert(full_prods =~= scaled_prods);
    lemma_e_sum_scale_right(raw_prods, hw);
    lemma_e_mul_comm(hw, blk_sum);
    // Combine prefix `0..start` with block `start..end`:
    lemma_dot_eq_sum(lifted.subrange(0, start), eq_full.subrange(0, start));
    lemma_dot_eq_sum(lifted.subrange(0, end), eq_full.subrange(0, end));
    let p_prefix = Seq::new(start as nat, |k: int| e_mul_spec(lifted[k], eq_full[k]));
    let p_all = Seq::new(end as nat, |k: int| e_mul_spec(lifted[k], eq_full[k]));
    assert(Seq::new(start as nat, |k: int| e_mul_spec(lifted.subrange(0, start)[k], eq_full.subrange(0, start)[k])) =~= p_prefix);
    assert(Seq::new(end as nat, |k: int| e_mul_spec(lifted.subrange(0, end)[k], eq_full.subrange(0, end)[k])) =~= p_all);
    assert(p_all =~= p_prefix + full_prods);
    lemma_e_sum_concat(p_prefix, full_prods);
}

} // verus!
