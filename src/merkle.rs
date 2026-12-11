//! Verified Merkle hashing and path root reconstruction.
//!
//! Independently verified in Verus (Z3/SMT backend) against `leanEthereum/leanVM`'s
//! `crates/verifier/src/merkle.rs` with zero `admit()`, zero `assume()`, and zero `external_body`.

use vstd::prelude::*;
use crate::field::K;
use crate::hash::{Digest, keccak_hash, keccak_hash_spec, u64_to_le_byte_spec, u64_to_le_seq, write_u64_le};

verus! {

pub open spec fn hash_pair_spec(left: Seq<u8>, right: Seq<u8>) -> Seq<u8> {
    keccak_hash_spec(left + right)
}

pub fn hash_pair(left: &[u8], right: &[u8]) -> (out: Digest)
    requires
        left.len() == 32,
        right.len() == 32,
    ensures
        out.0@ == hash_pair_spec(left@, right@),
{
    let mut pair: [u8; 64] = [0u8; 64];
    let mut i: usize = 0;
    while i < 32
        invariant
            0 <= i <= 32,
            left.len() == 32,
            right.len() == 32,
            forall|k: int| 0 <= k < i ==> pair@[k] == left@[k],
            forall|k: int| 0 <= k < i ==> pair@[32 + k] == right@[k],
        decreases 32 - i,
    {
        pair[i] = left[i];
        pair[32 + i] = right[i];
        i = i + 1;
    }
    proof {
        assert(pair@ =~= left@ + right@);
    }
    keccak_hash(&pair)
}

pub open spec fn words_to_le_bytes_spec(image: Seq<K>) -> Seq<u8> {
    Seq::new(8 * image.len(), |i: int| u64_to_le_byte_spec(image[i / 8].0, (i % 8) as nat))
}

pub open spec fn hash_leaf_spec(image: Seq<K>) -> Seq<u8> {
    keccak_hash_spec(words_to_le_bytes_spec(image))
}

pub fn hash_leaf(image: &[K]) -> (out: Digest)
    requires
        image.len() <= usize::MAX / 8,
    ensures
        out.0@ == hash_leaf_spec(image@),
{
    let mut bytes: Vec<u8> = Vec::new();
    let mut i: usize = 0;
    while i < image.len()
        invariant
            0 <= i <= image.len(),
            bytes.len() == 8 * i,
            forall|k: int| 0 <= k < 8 * i ==>
                bytes@[k] == u64_to_le_byte_spec(image@[k / 8].0, (k % 8) as nat),
        decreases image.len() - i,
    {
        let bs = write_u64_le(image[i].0);
        let mut b: usize = 0;
        while b < 8
            invariant
                0 <= i < image.len(),
                0 <= b <= 8,
                bs@ == u64_to_le_seq(image@[i as int].0),
                bytes.len() == 8 * i + b,
                forall|k: int| 0 <= k < 8 * i + b ==>
                    bytes@[k] == u64_to_le_byte_spec(image@[k / 8].0, (k % 8) as nat),
            decreases 8 - b,
        {
            let ghost pos = 8 * (i as int) + (b as int);
            bytes.push(bs[b]);
            proof {
                assert(pos / 8 == i as int && pos % 8 == b as int);
            }
            b = b + 1;
        }
        i = i + 1;
    }
    proof {
        assert(bytes@ =~= words_to_le_bytes_spec(image@));
    }
    keccak_hash(bytes.as_slice())
}

/// One query's whole path, as a walk of an opening rebuilds it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MerklePath {
    pub leaf_index: u64,
    /// The whole leaf image, its zero prefix included.
    pub leaf: Vec<K>,
    /// Bottom level first.
    pub siblings: Vec<[u8; 32]>,
}

/// Pure specification of climbing a `MerklePath` up `levels` steps from `hash_leaf_spec(leaf)`.
pub open spec fn merkle_climb_spec(leaf_index: u64, leaf: Seq<K>, siblings: Seq<[u8; 32]>, level: nat) -> Seq<u8>
    decreases level,
{
    if level == 0 {
        hash_leaf_spec(leaf)
    } else {
        let prev = merkle_climb_spec(leaf_index, leaf, siblings, (level - 1) as nat);
        let sib = siblings[(level - 1) as int]@;
        let idx = leaf_index >> ((level - 1) as u64);
        if (idx & 1u64) == 0u64 {
            hash_pair_spec(prev, sib)
        } else {
            hash_pair_spec(sib, prev)
        }
    }
}

pub open spec fn merkle_path_root_spec(path: MerklePath) -> Seq<u8> {
    merkle_climb_spec(path.leaf_index, path.leaf@, path.siblings@, path.siblings@.len())
}

} // verus!
