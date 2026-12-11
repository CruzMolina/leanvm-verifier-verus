//! Verified LeanDA membership challenge and root-challenge digest binding.
//!
//! Independently verified in Verus (Z3/SMT backend) against `leanEthereum/leanVM`'s
//! `crates/verifier/src/da.rs` with zero `admit()`, zero `assume()`, and zero `external_body`.

use vstd::prelude::*;
use crate::field::{E, pow2};
use crate::hash::{Digest, keccak_f_spec, keccak_hash, keccak_hash_spec, u64_to_le_seq, write_u64_le};
use crate::merkle::{hash_pair, hash_pair_spec};
use crate::transcript::{Sponge, grinding_bits, sponge_absorb_nonce_state_spec, sponge_init_lanes_spec};

verus! {

pub const LOG_BLOB_SYMBOLS: usize = 13;

pub const LABEL_BYTES: [u8; 23] = *b"leanDA/rs-membership/v1";

pub open spec fn membership_nonce_state_spec(sponge: Sponge, nonce: u64) -> Seq<u64> {
    sponge_absorb_nonce_state_spec(sponge, E { c0: nonce, c1: 0u64 })
}

pub open spec fn membership_nonce_valid_spec(sponge: Sponge, nonce: u64, bits: u32) -> bool {
    let st = membership_nonce_state_spec(sponge, nonce);
    let mask: u64 = sub(1u64 << (bits as u64), 1u64);
    (st[2] & mask) == 0u64
}

/// Checks whether a candidate `nonce` satisfies LeanDA's membership grinding PoW
/// and returns the sampled challenge `z` when valid.
pub fn try_membership_nonce(sponge: &Sponge, nonce: u64, bits: u32) -> (out: Option<E>)
    requires
        sponge.wf(),
        sponge.ground is None,
        bits < 64,
    ensures
        out is Some <==> membership_nonce_valid_spec(*sponge, nonce, bits),
        out is Some ==> ({
            let st = membership_nonce_state_spec(*sponge, nonce);
            out.unwrap() == E { c0: st[0], c1: st[1] }
        }),
{
    proof {
        assert((1u64 << (bits as u64)) >= 1u64) by (bit_vector) requires (bits as u64) < 64u64;
    }
    let mask: u64 = (1u64 << (bits as u64)) - 1u64;
    let mut ground = *sponge;
    let pow = ground.absorb_nonce(E::new(nonce, 0));
    if (pow & mask) == 0u64 {
        Some(ground.sample())
    } else {
        None
    }
}

pub open spec fn membership_challenge_post_spec(root: [u8; 32], z: E) -> bool {
    exists|iv: Digest, sponge: Sponge, bits: u32, nonce: u64|
        iv.0@ == keccak_hash_spec(LABEL_BYTES@)
        && sponge.wf()
        && sponge.n_pending == 0
        && sponge.ground is None
        && sponge.state@ == keccak_f_spec(sponge_init_lanes_spec(iv, Digest(root)))
        && bits < 64
        && (8191nat <= pow2((bits + 3) as nat))
        && membership_nonce_valid_spec(sponge, nonce, bits)
        && (forall|k: u64| k < nonce ==> !membership_nonce_valid_spec(sponge, k, bits))
        && z == E {
            c0: membership_nonce_state_spec(sponge, nonce)[0],
            c1: membership_nonce_state_spec(sponge, nonce)[1],
        }
}

/// Searches for the smallest `nonce` in `0..=u64::MAX` satisfying the LeanDA grind
/// (`grinding_bits((1 << LOG_BLOB_SYMBOLS) - 1) == 10` bits), returning `Some(z)`.
pub fn membership_challenge(root: &[u8; 32]) -> (out: Option<E>)
    ensures
        out is Some ==> membership_challenge_post_spec(*root, out.unwrap()),
{
    let iv = keccak_hash(&LABEL_BYTES);
    let sponge = Sponge::new(iv, Digest(*root));
    proof {
        assert((1u128 << 13u128) == 8192u128) by (bit_vector);
    }
    let bits = grinding_bits((1u128 << (LOG_BLOB_SYMBOLS as u128)) - 1u128);
    if bits >= 64 {
        return None;
    }
    let mut nonce: u64 = 0;
    loop
        invariant
            iv.0@ == keccak_hash_spec(LABEL_BYTES@),
            sponge.wf(),
            sponge.n_pending == 0,
            sponge.ground is None,
            sponge.state@ == keccak_f_spec(sponge_init_lanes_spec(iv, Digest(*root))),
            bits < 64,
            8191nat <= pow2((bits + 3) as nat),
            forall|k: u64| k < nonce ==> !membership_nonce_valid_spec(sponge, k, bits),
        decreases u64::MAX - nonce,
    {
        if let Some(z) = try_membership_nonce(&sponge, nonce, bits) {
            proof {
                assert(membership_challenge_post_spec(*root, z));
            }
            return Some(z);
        }
        if nonce == u64::MAX {
            return None;
        }
        nonce = nonce + 1;
    }
}

/// Domain-separated DA binding: `H(root || z.c0 || z.c1 || 0 || 0)` when `root` is `Some`,
/// or `[0; 32]` when `root` is `None`.
pub fn digest_with_challenge(root: Option<[u8; 32]>, z: E) -> (out: [u8; 32])
    ensures
        root is None ==> out@ == Seq::new(32, |_i: int| 0u8),
        root is Some ==> out@ == hash_pair_spec(
            root.unwrap()@,
            u64_to_le_seq(z.c0) + u64_to_le_seq(z.c1) + u64_to_le_seq(0u64) + u64_to_le_seq(0u64),
        ),
{
    match root {
        None => {
            let zeros = [0u8; 32];
            proof {
                assert(zeros@ =~= Seq::new(32, |_i: int| 0u8));
            }
            zeros
        }
        Some(r) => {
            let mut rhs: [u8; 32] = [0u8; 32];
            let b0 = write_u64_le(z.c0);
            let b1 = write_u64_le(z.c1);
            let mut i: usize = 0;
            while i < 8
                invariant
                    0 <= i <= 8,
                    b0@ == u64_to_le_seq(z.c0),
                    b1@ == u64_to_le_seq(z.c1),
                    forall|k: int| 0 <= k < i ==> rhs@[k] == b0@[k],
                    forall|k: int| 0 <= k < i ==> rhs@[8 + k] == b1@[k],
                    forall|k: int| 16 <= k < 32 ==> rhs@[k] == 0u8,
                decreases 8 - i,
            {
                rhs[i] = b0[i];
                rhs[8 + i] = b1[i];
                i = i + 1;
            }
            proof {
                assert forall|k: int| 0 <= k < 8 implies u64_to_le_seq(0u64)[k] == 0u8 by {
                    let sh = (8 * k) as u64;
                    assert(((0u64 >> sh) & 0xFFu64) == 0u64) by (bit_vector) requires sh < 64u64;
                };
                assert(rhs@ =~= u64_to_le_seq(z.c0) + u64_to_le_seq(z.c1) + u64_to_le_seq(0u64) + u64_to_le_seq(0u64));
            }
            hash_pair(&r, &rhs).0
        }
    }
}

pub fn digest(root: Option<[u8; 32]>) -> (out: Option<[u8; 32]>)
    ensures
        root is None ==> (out is Some && out.unwrap()@ == Seq::new(32, |_i: int| 0u8)),
{
    match root {
        None => {
            let zeros = [0u8; 32];
            proof {
                assert(zeros@ =~= Seq::new(32, |_i: int| 0u8));
            }
            Some(zeros)
        }
        Some(r) => {
            match membership_challenge(&r) {
                Some(z) => Some(digest_with_challenge(Some(r), z)),
                None => None,
            }
        }
    }
}

} // verus!
