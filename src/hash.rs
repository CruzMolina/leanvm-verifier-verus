//! Verified Keccak-256 (Ethereum's), Keccak-f[1600], and `Digest`.
//!
//! Independently verified in Verus (Z3/SMT backend) against `leanEthereum/leanVM`'s
//! `crates/verifier/src/hash.rs` with zero `admit()`, zero `assume()`, and zero `external_body`.

use vstd::prelude::*;
use crate::field::E;

verus! {

pub const STATE_LANES: usize = 25;
/// The sponge rate in bytes.
pub const RATE: usize = 136;
pub const ROUNDS: usize = 24;

pub const KECCAK_RC: [u64; ROUNDS] = [
    0x0000000000000001,
    0x0000000000008082,
    0x800000000000808A,
    0x8000000080008000,
    0x000000000000808B,
    0x0000000080000001,
    0x8000000080008081,
    0x8000000000008009,
    0x000000000000008A,
    0x0000000000000088,
    0x0000000080008009,
    0x000000008000000A,
    0x000000008000808B,
    0x800000000000008B,
    0x8000000000008089,
    0x8000000000008003,
    0x8000000000008002,
    0x8000000000000080,
    0x000000000000800A,
    0x800000008000000A,
    0x8000000080008081,
    0x8000000000008080,
    0x0000000080000001,
    0x8000000080008008,
];

pub const KECCAK_RHO: [u32; STATE_LANES] = [
    0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14,
];

/// Where lane `x + 5y` lands under Keccak's `pi` permutation.
pub const KECCAK_PI: [usize; STATE_LANES] = [
    0, 10, 20, 5, 15,
    16, 1, 11, 21, 6,
    7, 17, 2, 12, 22,
    23, 8, 18, 3, 13,
    14, 24, 9, 19, 4,
];

// ============================================================================
// Little-endian u64 <-> [u8; 8] exact specs and round-trip proofs
// ============================================================================

pub open spec fn u64_from_le_bytes_spec(b0: u8, b1: u8, b2: u8, b3: u8, b4: u8, b5: u8, b6: u8, b7: u8) -> u64 {
    (b0 as u64)
        | ((b1 as u64) << 8u64)
        | ((b2 as u64) << 16u64)
        | ((b3 as u64) << 24u64)
        | ((b4 as u64) << 32u64)
        | ((b5 as u64) << 40u64)
        | ((b6 as u64) << 48u64)
        | ((b7 as u64) << 56u64)
}

pub open spec fn u64_from_le_seq(bs: Seq<u8>, off: int) -> u64 {
    u64_from_le_bytes_spec(
        bs[off],
        bs[off + 1],
        bs[off + 2],
        bs[off + 3],
        bs[off + 4],
        bs[off + 5],
        bs[off + 6],
        bs[off + 7],
    )
}

pub open spec fn u64_to_le_byte_spec(w: u64, k: nat) -> u8 {
    ((w >> ((8 * k) as u64)) & 0xFFu64) as u8
}

pub open spec fn u64_to_le_seq(w: u64) -> Seq<u8> {
    Seq::new(8, |k: int| u64_to_le_byte_spec(w, k as nat))
}

pub proof fn lemma_u64_le_roundtrip(w: u64)
    ensures
        u64_from_le_seq(u64_to_le_seq(w), 0) == w,
{
    assert(
        (((w >> 0u64) & 0xFFu64) as u8 as u64)
        | ((((w >> 8u64) & 0xFFu64) as u8 as u64) << 8u64)
        | ((((w >> 16u64) & 0xFFu64) as u8 as u64) << 16u64)
        | ((((w >> 24u64) & 0xFFu64) as u8 as u64) << 24u64)
        | ((((w >> 32u64) & 0xFFu64) as u8 as u64) << 32u64)
        | ((((w >> 40u64) & 0xFFu64) as u8 as u64) << 40u64)
        | ((((w >> 48u64) & 0xFFu64) as u8 as u64) << 48u64)
        | ((((w >> 56u64) & 0xFFu64) as u8 as u64) << 56u64)
        == w
    ) by (bit_vector);
}

pub proof fn lemma_le_bytes_roundtrip(b0: u8, b1: u8, b2: u8, b3: u8, b4: u8, b5: u8, b6: u8, b7: u8)
    ensures
        u64_to_le_byte_spec(u64_from_le_bytes_spec(b0, b1, b2, b3, b4, b5, b6, b7), 0) == b0,
        u64_to_le_byte_spec(u64_from_le_bytes_spec(b0, b1, b2, b3, b4, b5, b6, b7), 1) == b1,
        u64_to_le_byte_spec(u64_from_le_bytes_spec(b0, b1, b2, b3, b4, b5, b6, b7), 2) == b2,
        u64_to_le_byte_spec(u64_from_le_bytes_spec(b0, b1, b2, b3, b4, b5, b6, b7), 3) == b3,
        u64_to_le_byte_spec(u64_from_le_bytes_spec(b0, b1, b2, b3, b4, b5, b6, b7), 4) == b4,
        u64_to_le_byte_spec(u64_from_le_bytes_spec(b0, b1, b2, b3, b4, b5, b6, b7), 5) == b5,
        u64_to_le_byte_spec(u64_from_le_bytes_spec(b0, b1, b2, b3, b4, b5, b6, b7), 6) == b6,
        u64_to_le_byte_spec(u64_from_le_bytes_spec(b0, b1, b2, b3, b4, b5, b6, b7), 7) == b7,
{
    let w = u64_from_le_bytes_spec(b0, b1, b2, b3, b4, b5, b6, b7);
    assert(
        (((w >> 0u64) & 0xFFu64) as u8) == b0 &&
        (((w >> 8u64) & 0xFFu64) as u8) == b1 &&
        (((w >> 16u64) & 0xFFu64) as u8) == b2 &&
        (((w >> 24u64) & 0xFFu64) as u8) == b3 &&
        (((w >> 32u64) & 0xFFu64) as u8) == b4 &&
        (((w >> 40u64) & 0xFFu64) as u8) == b5 &&
        (((w >> 48u64) & 0xFFu64) as u8) == b6 &&
        (((w >> 56u64) & 0xFFu64) as u8) == b7
    ) by (bit_vector)
        requires w == (
            (b0 as u64)
            | ((b1 as u64) << 8u64)
            | ((b2 as u64) << 16u64)
            | ((b3 as u64) << 24u64)
            | ((b4 as u64) << 32u64)
            | ((b5 as u64) << 40u64)
            | ((b6 as u64) << 48u64)
            | ((b7 as u64) << 56u64)
        );
}

pub fn read_u64_le(bytes: &[u8], off: usize) -> (out: u64)
    requires
        off + 8 <= bytes.len(),
    ensures
        out == u64_from_le_seq(bytes@, off as int),
{
    let b0 = bytes[off] as u64;
    let b1 = bytes[off + 1] as u64;
    let b2 = bytes[off + 2] as u64;
    let b3 = bytes[off + 3] as u64;
    let b4 = bytes[off + 4] as u64;
    let b5 = bytes[off + 5] as u64;
    let b6 = bytes[off + 6] as u64;
    let b7 = bytes[off + 7] as u64;
    b0 | (b1 << 8) | (b2 << 16) | (b3 << 24) | (b4 << 32) | (b5 << 40) | (b6 << 48) | (b7 << 56)
}

pub fn write_u64_le(w: u64) -> (out: [u8; 8])
    ensures
        out@ == u64_to_le_seq(w),
{
    let out = [
        (w & 0xFFu64) as u8,
        ((w >> 8) & 0xFFu64) as u8,
        ((w >> 16) & 0xFFu64) as u8,
        ((w >> 24) & 0xFFu64) as u8,
        ((w >> 32) & 0xFFu64) as u8,
        ((w >> 40) & 0xFFu64) as u8,
        ((w >> 48) & 0xFFu64) as u8,
        ((w >> 56) & 0xFFu64) as u8,
    ];
    proof {
        assert((w & 0xFFu64) == ((w >> 0u64) & 0xFFu64)) by (bit_vector);
        assert(out@ =~= u64_to_le_seq(w));
    }
    out
}

// ============================================================================
// Pure functional Keccak-f[1600] specification (FIPS 202)
// ============================================================================

pub open spec fn rotl64_spec(x: u64, r: u32) -> u64 {
    if r == 0u32 {
        x
    } else {
        (x << (r as u64)) | (x >> ((64u32 - r) as u64))
    }
}

pub fn rotl64(x: u64, r: u32) -> (out: u64)
    requires
        r < 64u32,
    ensures
        out == rotl64_spec(x, r),
{
    if r == 0 {
        x
    } else {
        (x << (r as u64)) | (x >> ((64u32 - r) as u64))
    }
}

pub open spec fn keccak_pi_spec(i: nat) -> nat {
    (i / 5) + 5 * ((2 * (i % 5) + 3 * (i / 5)) % 5)
}

pub open spec fn keccak_pi_inv_spec(j: nat) -> nat {
    ((3 * (j / 5) + (j % 5)) % 5) + 5 * (j % 5)
}

/// Proof that `KECCAK_PI` matches the closed-form formula and is a bijection on `0..25`.
pub proof fn lemma_keccak_pi_bijection(i: nat, j: nat)
    requires
        i < 25,
        j < 25,
    ensures
        keccak_pi_spec(i) < 25,
        keccak_pi_inv_spec(j) < 25,
        keccak_pi_inv_spec(keccak_pi_spec(i)) == i,
        keccak_pi_spec(keccak_pi_inv_spec(j)) == j,
        KECCAK_PI@[i as int] as nat == keccak_pi_spec(i),
        KECCAK_RHO@[i as int] < 64u32,
{
    // Both `i` and `j` range over 0..25, so modular arithmetic + const array check closes immediately.
    let x = i % 5;
    let y = i / 5;
    assert(i == x + 5 * y);
    let y_p = (2 * x + 3 * y) % 5;
    assert(keccak_pi_spec(i) == y + 5 * y_p);
    assert(keccak_pi_spec(i) % 5 == y && keccak_pi_spec(i) / 5 == y_p);
    assert((3 * y_p + y) % 5 == x) by (nonlinear_arith)
        requires x < 5, y < 5, y_p == (2 * x + 3 * y) % 5;

    let xp = j % 5;
    let yp = j / 5;
    assert(j == xp + 5 * yp);
    let ox = (3 * yp + xp) % 5;
    assert(keccak_pi_inv_spec(j) == ox + 5 * xp);
    assert(keccak_pi_inv_spec(j) % 5 == ox && keccak_pi_inv_spec(j) / 5 == xp);
    assert((2 * ox + 3 * xp) % 5 == yp) by (nonlinear_arith)
        requires xp < 5, yp < 5, ox == (3 * yp + xp) % 5;
}

pub proof fn lemma_keccak_pi_injective(i1: nat, i2: nat)
    requires
        i1 < 25,
        i2 < 25,
        keccak_pi_spec(i1) == keccak_pi_spec(i2),
    ensures
        i1 == i2,
{
    lemma_keccak_pi_bijection(i1, 0);
    lemma_keccak_pi_bijection(i2, 0);
}

pub open spec fn keccak_theta_c_spec(a: Seq<u64>, x: int) -> u64 {
    a[x] ^ a[x + 5] ^ a[x + 10] ^ a[x + 15] ^ a[x + 20]
}

pub open spec fn keccak_theta_d_spec(a: Seq<u64>, x: int) -> u64 {
    keccak_theta_c_spec(a, (x + 4) % 5) ^ rotl64_spec(keccak_theta_c_spec(a, (x + 1) % 5), 1u32)
}

pub open spec fn keccak_theta_spec(a: Seq<u64>) -> Seq<u64> {
    Seq::new(25, |i: int| a[i] ^ keccak_theta_d_spec(a, i % 5))
}

pub open spec fn keccak_rho_pi_spec(a: Seq<u64>) -> Seq<u64> {
    Seq::new(25, |j: int| {
        let src = keccak_pi_inv_spec(j as nat);
        rotl64_spec(a[src as int], KECCAK_RHO@[src as int])
    })
}

pub open spec fn keccak_chi_spec(b: Seq<u64>) -> Seq<u64> {
    Seq::new(25, |i: int| {
        let row = (i / 5) * 5;
        let x = i % 5;
        b[row + x] ^ (!b[row + (x + 1) % 5] & b[row + (x + 2) % 5])
    })
}

pub open spec fn keccak_iota_spec(a: Seq<u64>, r: nat) -> Seq<u64> {
    a.update(0, a[0] ^ KECCAK_RC@[r as int])
}

pub open spec fn keccak_round_spec(a: Seq<u64>, r: nat) -> Seq<u64> {
    keccak_iota_spec(keccak_chi_spec(keccak_rho_pi_spec(keccak_theta_spec(a))), r)
}

pub open spec fn keccak_rounds_spec(a: Seq<u64>, n: nat) -> Seq<u64>
    decreases n,
{
    if n == 0 {
        a
    } else {
        keccak_round_spec(keccak_rounds_spec(a, (n - 1) as nat), (n - 1) as nat)
    }
}

pub open spec fn keccak_f_spec(a: Seq<u64>) -> Seq<u64> {
    keccak_rounds_spec(a, ROUNDS as nat)
}

pub proof fn lemma_keccak_rounds_len(a: Seq<u64>, n: nat)
    requires
        a.len() == 25,
    ensures
        keccak_rounds_spec(a, n).len() == 25,
    decreases n,
{
    if n > 0 {
        lemma_keccak_rounds_len(a, (n - 1) as nat);
    }
}

/// Verified Keccak-f[1600] permutation matching the FIPS 202 specification round-by-round.
pub fn keccak_f(a: &mut [u64; STATE_LANES])
    ensures
        final(a)@ == keccak_f_spec(old(a)@),
{
    let ghost init_a = a@;
    let mut r: usize = 0;
    while r < ROUNDS
        invariant
            0 <= r <= ROUNDS,
            a@ == keccak_rounds_spec(init_a, r as nat),
            a@.len() == 25,
        decreases ROUNDS - r,
    {
        let ghost a_before = a@;
        // Step 1: theta
        let mut c: [u64; 5] = [0u64; 5];
        let mut x: usize = 0;
        while x < 5
            invariant
                0 <= x <= 5,
                a@ == a_before,
                forall|k: int| 0 <= k < x ==> c@[k] == keccak_theta_c_spec(a_before, k),
            decreases 5 - x,
        {
            c[x] = a[x] ^ a[x + 5] ^ a[x + 10] ^ a[x + 15] ^ a[x + 20];
            x = x + 1;
        }
        let mut d: [u64; 5] = [0u64; 5];
        let mut x2: usize = 0;
        while x2 < 5
            invariant
                0 <= x2 <= 5,
                a@ == a_before,
                forall|k: int| 0 <= k < 5 ==> c@[k] == keccak_theta_c_spec(a_before, k),
                forall|k: int| 0 <= k < x2 ==> d@[k] == keccak_theta_d_spec(a_before, k),
            decreases 5 - x2,
        {
            d[x2] = c[(x2 + 4) % 5] ^ rotl64(c[(x2 + 1) % 5], 1);
            x2 = x2 + 1;
        }
        let mut y: usize = 0;
        while y < 5
            invariant
                0 <= y <= 5,
                a@.len() == 25,
                forall|k: int| 0 <= k < 5 ==> d@[k] == keccak_theta_d_spec(a_before, k),
                forall|i: int| 0 <= i < 5 * y ==> a@[i] == (a_before[i] ^ keccak_theta_d_spec(a_before, i % 5)),
                forall|i: int| 5 * y <= i < 25 ==> a@[i] == a_before[i],
            decreases 5 - y,
        {
            let mut lx: usize = 0;
            while lx < 5
                invariant
                    0 <= y < 5,
                    0 <= lx <= 5,
                    a@.len() == 25,
                    forall|k: int| 0 <= k < 5 ==> d@[k] == keccak_theta_d_spec(a_before, k),
                    forall|i: int| 0 <= i < 5 * y + lx ==> a@[i] == (a_before[i] ^ keccak_theta_d_spec(a_before, i % 5)),
                    forall|i: int| 5 * y + lx <= i < 25 ==> a@[i] == a_before[i],
                decreases 5 - lx,
            {
                let idx = 5 * y + lx;
                a[idx] = a[idx] ^ d[lx];
                proof {
                    assert((idx as int) % 5 == lx as int);
                }
                lx = lx + 1;
            }
            y = y + 1;
        }
        let ghost a_theta = keccak_theta_spec(a_before);
        proof {
            assert(a@ =~= a_theta);
        }

        // Step 2: rho + pi
        let mut b: [u64; STATE_LANES] = [0u64; STATE_LANES];
        let mut i: usize = 0;
        while i < STATE_LANES
            invariant
                0 <= i <= STATE_LANES,
                a@ == a_theta,
                b@.len() == 25,
                forall|k: nat| k < i as nat ==>
                    #[trigger] b@[keccak_pi_spec(k) as int] == rotl64_spec(a_theta[k as int], KECCAK_RHO@[k as int]),
            decreases STATE_LANES - i,
        {
            proof {
                lemma_keccak_pi_bijection(i as nat, 0);
            }
            let target = KECCAK_PI[i];
            let rot = KECCAK_RHO[i];
            let val = rotl64(a[i], rot);
            b[target] = val;
            proof {
                assert forall|k: nat| k < (i + 1) as nat implies
                    #[trigger] b@[keccak_pi_spec(k) as int] == rotl64_spec(a_theta[k as int], KECCAK_RHO@[k as int]) by {
                    if k < i as nat {
                        lemma_keccak_pi_bijection(k, 0);
                        if keccak_pi_spec(k) == keccak_pi_spec(i as nat) {
                            lemma_keccak_pi_injective(k, i as nat);
                        }
                    }
                };
            }
            i = i + 1;
        }
        let ghost b_rp = keccak_rho_pi_spec(a_theta);
        proof {
            assert forall|j: int| 0 <= j < 25 implies b@[j] == b_rp[j] by {
                lemma_keccak_pi_bijection(0, j as nat);
                let src = keccak_pi_inv_spec(j as nat);
                assert(keccak_pi_spec(src) == j as nat);
                assert(b@[keccak_pi_spec(src) as int] == rotl64_spec(a_theta[src as int], KECCAK_RHO@[src as int]));
            };
            assert(b@ =~= b_rp);
        }

        // Step 3: chi
        let mut ry: usize = 0;
        while ry < 5
            invariant
                0 <= ry <= 5,
                a@.len() == 25,
                b@ == b_rp,
                forall|idx: int| 0 <= idx < 5 * ry ==> a@[idx] == keccak_chi_spec(b_rp)[idx],
            decreases 5 - ry,
        {
            let row = 5 * ry;
            let mut rx: usize = 0;
            while rx < 5
                invariant
                    0 <= ry < 5,
                    row == 5 * ry,
                    0 <= rx <= 5,
                    a@.len() == 25,
                    b@ == b_rp,
                    forall|idx: int| 0 <= idx < row + rx ==> a@[idx] == keccak_chi_spec(b_rp)[idx],
                decreases 5 - rx,
            {
                let idx = row + rx;
                a[idx] = b[row + rx] ^ (!b[row + (rx + 1) % 5] & b[row + (rx + 2) % 5]);
                proof {
                    assert((idx as int) / 5 == ry as int && (idx as int) % 5 == rx as int);
                }
                rx = rx + 1;
            }
            ry = ry + 1;
        }
        proof {
            assert(a@ =~= keccak_chi_spec(b_rp));
        }

        // Step 4: iota
        a[0] = a[0] ^ KECCAK_RC[r];
        proof {
            assert(a@ =~= keccak_round_spec(a_before, r as nat));
            assert(a@ == keccak_rounds_spec(init_a, (r + 1) as nat));
        }
        r = r + 1;
    }
}

// ============================================================================
// Sponge absorb, padding, and Keccak-256 hash
// ============================================================================

pub open spec fn xor_block_spec(state: Seq<u64>, block: Seq<u8>) -> Seq<u64> {
    Seq::new(25, |i: int| if i < 17 { state[i] ^ u64_from_le_seq(block, 8 * i) } else { state[i] })
}

pub fn xor_block(state: &mut [u64; STATE_LANES], block: &[u8; RATE])
    ensures
        final(state)@ == xor_block_spec(old(state)@, block@),
{
    let ghost init_s = state@;
    let mut i: usize = 0;
    while i < 17
        invariant
            0 <= i <= 17,
            state@.len() == 25,
            forall|k: int| 0 <= k < i ==> state@[k] == (init_s[k] ^ u64_from_le_seq(block@, 8 * k)),
            forall|k: int| i <= k < 25 ==> state@[k] == init_s[k],
        decreases 17 - i,
    {
        let word = read_u64_le(block, 8 * i);
        state[i] = state[i] ^ word;
        i = i + 1;
    }
    proof {
        assert(state@ =~= xor_block_spec(init_s, block@));
    }
}

pub open spec fn pad_tail_spec(tail: Seq<u8>) -> Seq<u8> {
    Seq::new(RATE as nat, |i: int| {
        let base: u8 = if i < tail.len() { tail[i] } else { 0u8 };
        let with_01: u8 = if i == tail.len() { base ^ 0x01u8 } else { base };
        if i == (RATE - 1) as int { with_01 ^ 0x80u8 } else { with_01 }
    })
}

pub open spec fn keccak_absorb_blocks_spec(state: Seq<u64>, data: Seq<u8>, off: nat) -> Seq<u64>
    decreases data.len() - off,
{
    if off + RATE <= data.len() {
        let blk = data.subrange(off as int, (off + RATE) as int);
        keccak_absorb_blocks_spec(keccak_f_spec(xor_block_spec(state, blk)), data, (off + RATE) as nat)
    } else {
        let tail = data.subrange(off as int, data.len() as int);
        keccak_f_spec(xor_block_spec(state, pad_tail_spec(tail)))
    }
}

pub open spec fn keccak_hash_spec(data: Seq<u8>) -> Seq<u8> {
    let final_state = keccak_absorb_blocks_spec(Seq::new(25, |_i: int| 0u64), data, 0);
    Seq::new(32, |i: int| u64_to_le_byte_spec(final_state[i / 8], (i % 8) as nat))
}

/// Keccak-256 of `data`: 136-byte blocks, the last holding the remaining 0..135 bytes
/// and the padding `0x01 || 0^* || 0x80`.
pub fn keccak_hash(data: &[u8]) -> (out: Digest)
    ensures
        out.0@ == keccak_hash_spec(data@),
{
    let mut state: [u64; STATE_LANES] = [0u64; STATE_LANES];
    let ghost init_state = state@;
    proof {
        assert(init_state =~= Seq::new(25, |_i: int| 0u64));
    }
    let len = data.len();
    let mut off: usize = 0;
    while len - off >= RATE
        invariant
            0 <= off <= len,
            len == data.len(),
            state@.len() == 25,
            keccak_absorb_blocks_spec(init_state, data@, 0) ==
                keccak_absorb_blocks_spec(state@, data@, off as nat),
        decreases len - off,
    {
        let mut blk: [u8; RATE] = [0u8; RATE];
        let mut j: usize = 0;
        while j < RATE
            invariant
                0 <= j <= RATE,
                off + RATE <= data.len(),
                forall|k: int| 0 <= k < j ==> blk@[k] == data@[off as int + k],
            decreases RATE - j,
        {
            blk[j] = data[off + j];
            j = j + 1;
        }
        proof {
            assert(blk@ =~= data@.subrange(off as int, (off + RATE) as int));
        }
        xor_block(&mut state, &blk);
        keccak_f(&mut state);
        off = off + RATE;
    }
    let tail_len = len - off;
    let mut block: [u8; RATE] = [0u8; RATE];
    let mut t: usize = 0;
    while t < tail_len
        invariant
            0 <= t <= tail_len < RATE,
            off + tail_len == data.len(),
            forall|k: int| 0 <= k < t ==> block@[k] == data@[off as int + k],
            forall|k: int| t <= k < RATE ==> block@[k] == 0u8,
        decreases tail_len - t,
    {
        block[t] = data[off + t];
        t = t + 1;
    }
    block[tail_len] = block[tail_len] ^ 0x01u8;
    block[RATE - 1] = block[RATE - 1] ^ 0x80u8;
    proof {
        let tail = data@.subrange(off as int, data.len() as int);
        assert(tail.len() == tail_len);
        assert(block@ =~= pad_tail_spec(tail));
    }
    xor_block(&mut state, &block);
    keccak_f(&mut state);
    proof {
        assert(state@ == keccak_absorb_blocks_spec(init_state, data@, 0));
    }
    let mut value: [u8; 32] = [0u8; 32];
    let mut w_idx: usize = 0;
    while w_idx < 4
        invariant
            0 <= w_idx <= 4,
            state@ == keccak_absorb_blocks_spec(init_state, data@, 0),
            forall|k: int| 0 <= k < 8 * w_idx ==>
                value@[k] == u64_to_le_byte_spec(state@[k / 8], (k % 8) as nat),
        decreases 4 - w_idx,
    {
        let bs = write_u64_le(state[w_idx]);
        let mut b_idx: usize = 0;
        while b_idx < 8
            invariant
                0 <= w_idx < 4,
                0 <= b_idx <= 8,
                bs@ == u64_to_le_seq(state@[w_idx as int]),
                forall|k: int| 0 <= k < 8 * w_idx + b_idx ==>
                    value@[k] == u64_to_le_byte_spec(state@[k / 8], (k % 8) as nat),
            decreases 8 - b_idx,
        {
            let pos = 8 * w_idx + b_idx;
            value[pos] = bs[b_idx];
            proof {
                assert((pos as int) / 8 == w_idx as int && (pos as int) % 8 == b_idx as int);
            }
            b_idx = b_idx + 1;
        }
        w_idx = w_idx + 1;
    }
    proof {
        assert(value@ =~= keccak_hash_spec(data@));
    }
    Digest(value)
}

// ============================================================================
// Verified `Digest` (256 bits) with exact `halves` <-> `from_halves` bijection
// ============================================================================

/// 256 bits
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Digest(pub [u8; 32]);

impl Digest {
    pub open spec fn words_spec(self) -> Seq<u64> {
        Seq::new(4, |i: int| u64_from_le_seq(self.0@, 8 * i))
    }

    pub open spec fn halves_spec(self) -> (E, E) {
        let ws = self.words_spec();
        (E { c0: ws[0], c1: ws[1] }, E { c0: ws[2], c1: ws[3] })
    }

    pub open spec fn from_halves_spec(low: E, high: E) -> Seq<u8> {
        u64_to_le_seq(low.c0) + u64_to_le_seq(low.c1) + u64_to_le_seq(high.c0) + u64_to_le_seq(high.c1)
    }

    /// Its four 64-bit little-endian words.
    pub fn words(&self) -> (out: [u64; 4])
        ensures
            out@ == self.words_spec(),
    {
        let out = [
            read_u64_le(&self.0, 0),
            read_u64_le(&self.0, 8),
            read_u64_le(&self.0, 16),
            read_u64_le(&self.0, 24),
        ];
        proof {
            assert(out@ =~= self.words_spec());
        }
        out
    }

    /// Its two 128-bit halves (`(E, E)`).
    pub fn halves(&self) -> (out: (E, E))
        ensures
            out == self.halves_spec(),
    {
        let ws = self.words();
        (E::new(ws[0], ws[1]), E::new(ws[2], ws[3]))
    }

    pub fn from_halves(low: E, high: E) -> (out: Self)
        ensures
            out.0@ == Self::from_halves_spec(low, high),
            out.halves_spec() == (low, high),
    {
        let ws: [u64; 4] = [low.c0, low.c1, high.c0, high.c1];
        let mut value: [u8; 32] = [0u8; 32];
        let mut w_idx: usize = 0;
        while w_idx < 4
            invariant
                0 <= w_idx <= 4,
                ws@ == seq![low.c0, low.c1, high.c0, high.c1],
                forall|k: int| 0 <= k < 8 * w_idx ==>
                    value@[k] == u64_to_le_byte_spec(ws@[k / 8], (k % 8) as nat),
            decreases 4 - w_idx,
        {
            let bs = write_u64_le(ws[w_idx]);
            let mut b_idx: usize = 0;
            while b_idx < 8
                invariant
                    0 <= w_idx < 4,
                    0 <= b_idx <= 8,
                    bs@ == u64_to_le_seq(ws@[w_idx as int]),
                    forall|k: int| 0 <= k < 8 * w_idx + b_idx ==>
                        value@[k] == u64_to_le_byte_spec(ws@[k / 8], (k % 8) as nat),
                decreases 8 - b_idx,
            {
                let pos = 8 * w_idx + b_idx;
                value[pos] = bs[b_idx];
                proof {
                    assert((pos as int) / 8 == w_idx as int && (pos as int) % 8 == b_idx as int);
                }
                b_idx = b_idx + 1;
            }
            w_idx = w_idx + 1;
        }
        let out = Self(value);
        proof {
            assert(out.0@ =~= Self::from_halves_spec(low, high));
            lemma_u64_le_roundtrip(low.c0);
            lemma_u64_le_roundtrip(low.c1);
            lemma_u64_le_roundtrip(high.c0);
            lemma_u64_le_roundtrip(high.c1);
            assert(out.0@.subrange(0, 8) =~= u64_to_le_seq(low.c0));
            assert(out.0@.subrange(8, 16) =~= u64_to_le_seq(low.c1));
            assert(out.0@.subrange(16, 24) =~= u64_to_le_seq(high.c0));
            assert(out.0@.subrange(24, 32) =~= u64_to_le_seq(high.c1));
            assert(u64_from_le_seq(out.0@, 0) == u64_from_le_seq(u64_to_le_seq(low.c0), 0));
            assert(u64_from_le_seq(out.0@, 8) == u64_from_le_seq(u64_to_le_seq(low.c1), 0));
            assert(u64_from_le_seq(out.0@, 16) == u64_from_le_seq(u64_to_le_seq(high.c0), 0));
            assert(u64_from_le_seq(out.0@, 24) == u64_from_le_seq(u64_to_le_seq(high.c1), 0));
            assert(out.halves_spec() == (low, high));
        }
        out
    }

    pub fn eq_digest(&self, other: &Self) -> (out: bool)
        ensures
            out == (self.0@ == other.0@),
    {
        let mut i: usize = 0;
        while i < 32
            invariant
                0 <= i <= 32,
                forall|k: int| 0 <= k < i ==> self.0@[k] == other.0@[k],
            decreases 32 - i,
        {
            if self.0[i] != other.0[i] {
                return false;
            }
            i = i + 1;
        }
        proof {
            assert(self.0@ =~= other.0@);
        }
        true
    }

    pub proof fn lemma_from_halves_roundtrip(self)
        ensures
            Self::from_halves_spec(self.halves_spec().0, self.halves_spec().1) == self.0@,
    {
        let b = self.0@;
        lemma_le_bytes_roundtrip(b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]);
        lemma_le_bytes_roundtrip(b[8], b[9], b[10], b[11], b[12], b[13], b[14], b[15]);
        lemma_le_bytes_roundtrip(b[16], b[17], b[18], b[19], b[20], b[21], b[22], b[23]);
        lemma_le_bytes_roundtrip(b[24], b[25], b[26], b[27], b[28], b[29], b[30], b[31]);
        assert(Self::from_halves_spec(self.halves_spec().0, self.halves_spec().1) =~= self.0@);
    }
}

} // verus!
