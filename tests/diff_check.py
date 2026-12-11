#!/usr/bin/env python3
"""Differential verifier harness comparing Verus-verified `leanvm-verus-verify`
against upstream `leanEthereum/leanVM` `leanvm-rust-verify` across all exported
proof fixtures and structured + random mutations."""

import argparse
import os
import random
import subprocess
import sys
import tempfile
import time
from pathlib import Path


def run_batch(binary: str, cases: list[tuple[str, str, str]]) -> tuple[list[str], float]:
    t0 = time.perf_counter()
    proc = subprocess.Popen(
        [binary, "--batch"],
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
    )
    payload = "".join(f"{b}\t{p}\t{pr}\n" for b, p, pr in cases)
    out, err = proc.communicate(payload)
    dt = time.perf_counter() - t0
    if proc.returncode != 0:
        raise RuntimeError(f"{binary} exited with {proc.returncode}: {err}")
    lines = [ln for ln in out.splitlines() if ln]
    if len(lines) != len(cases):
        raise RuntimeError(
            f"{binary} returned {len(lines)} lines for {len(cases)} cases (stderr={err})"
        )
    return lines, dt


def generate_mutations(
    fixture_name: str,
    bc: bytes,
    pub: bytes,
    proof: bytes,
    tmpdir: Path,
    rng: random.Random,
    random_count: int,
) -> list[tuple[str, str, str, str]]:
    """Returns list of (label, bc_path, pub_path, proof_path)."""
    fdir = tmpdir / fixture_name
    fdir.mkdir(parents=True, exist_ok=True)

    bc_orig = fdir / "orig_bc.bin"
    pub_orig = fdir / "orig_pub.bin"
    proof_orig = fdir / "orig_proof.bin"
    bc_orig.write_bytes(bc)
    pub_orig.write_bytes(pub)
    proof_orig.write_bytes(proof)

    cases: list[tuple[str, str, str, str]] = []
    idx = 0

    def add_case(label: str, b: bytes | None = None, p: bytes | None = None, pr: bytes | None = None):
        nonlocal idx
        idx += 1
        bp = str(bc_orig)
        pp = str(pub_orig)
        prp = str(proof_orig)
        if b is not None:
            f = fdir / f"c{idx}_bc.bin"
            f.write_bytes(b)
            bp = str(f)
        if p is not None:
            f = fdir / f"c{idx}_pub.bin"
            f.write_bytes(p)
            pp = str(f)
        if pr is not None:
            f = fdir / f"c{idx}_proof.bin"
            f.write_bytes(pr)
            prp = str(f)
        cases.append((f"{fixture_name}:{label}", bp, pp, prp))

    # 1. Honest proof
    add_case("honest")

    # 2. Proof truncations & appends
    n = len(proof)
    for cut in [0, 1, 7, 8, 16, 32, 64, 128, n // 4, n // 2, (3 * n) // 4, max(0, n - 32), max(0, n - 16), max(0, n - 1)]:
        if cut < n:
            add_case(f"proof_trunc_{cut}", pr=proof[:cut])
    for extra in [b"\x00", b"\xff", b"\x00" * 8, b"\xaa" * 32]:
        add_case(f"proof_append_{len(extra)}", pr=proof + extra)

    # 3. Header / announced-size / rate / initial-scalar mutations (first 256 bytes)
    for off in [0, 1, 7, 8, 15, 16, 24, 32, 48, 64, 80, 96, 112, 128, 144, 160, 192, 224]:
        if off < n:
            buf = bytearray(proof)
            buf[off] ^= 0x01
            add_case(f"proof_hdr_bit0_{off}", pr=bytes(buf))
            buf2 = bytearray(proof)
            buf2[off] ^= 0x80
            add_case(f"proof_hdr_bit7_{off}", pr=bytes(buf2))

    # 4. Uniformly spaced single-bit flips across entire proof (20 points)
    for k in range(20):
        pos = (k * (n - 1)) // 19 if n > 1 else 0
        buf = bytearray(proof)
        buf[pos] ^= 1 << (k % 8)
        add_case(f"proof_span_{k}_at_{pos}", pr=bytes(buf))

    # 5. Zeroed / 0xFF header & tail slices
    if n >= 32:
        add_case("proof_zero_head32", pr=b"\x00" * 32 + proof[32:])
        add_case("proof_ff_head32", pr=b"\xff" * 32 + proof[32:])
        add_case("proof_zero_tail32", pr=proof[:-32] + b"\x00" * 32)
        add_case("proof_ff_tail32", pr=proof[:-32] + b"\xff" * 32)

    # 6. Public input mutations
    for off in [0, 15, 16, 31]:
        buf = bytearray(pub)
        buf[off] ^= 0x01
        add_case(f"pub_flip_{off}", p=bytes(buf))
    add_case("pub_short_31", p=pub[:31])
    add_case("pub_long_33", p=pub + b"\x00")

    # 7. Bytecode mutations
    for off in [0, 7, len(bc) // 2, len(bc) - 1]:
        if off < len(bc):
            buf = bytearray(bc)
            buf[off] ^= 0x01
            add_case(f"bc_flip_{off}", b=bytes(buf))
    add_case("bc_empty", b=b"")
    add_case("bc_unaligned", b=bc[:-1] if len(bc) > 1 else b"\x00")
    add_case("bc_ff_word0", b=b"\xff" * 8 + bc[8:])

    # 8. Deterministic random mutations (bit flips, word overwrites, cuts, splices)
    for r in range(random_count):
        kind = rng.randrange(4)
        if kind == 0:
            # Single random bit flip in proof
            pos = rng.randrange(n)
            bit = 1 << rng.randrange(8)
            buf = bytearray(proof)
            buf[pos] ^= bit
            add_case(f"rand_bit_{r}", pr=bytes(buf))
        elif kind == 1:
            # Multi-byte random overwrite in proof
            length = rng.choice([2, 8, 16, 32])
            pos = rng.randrange(max(1, n - length + 1))
            buf = bytearray(proof)
            for j in range(min(length, n - pos)):
                buf[pos + j] ^= rng.randrange(1, 256)
            add_case(f"rand_span_{r}", pr=bytes(buf))
        elif kind == 2:
            # Delete or insert a 16-byte scalar at random position
            pos = rng.randrange(n)
            if rng.randrange(2) == 0 and n > 16:
                end = min(n, pos + 16)
                add_case(f"rand_del16_{r}", pr=proof[:pos] + proof[end:])
            else:
                add_case(f"rand_ins16_{r}", pr=proof[:pos] + bytes(rng.randrange(256) for _ in range(16)) + proof[pos:])
        else:
            # Random truncation
            cut = rng.randrange(n)
            add_case(f"rand_trunc_{r}", pr=proof[:cut])

    return cases


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--verus-bin", required=True)
    ap.add_argument("--upstream-bin", required=True)
    ap.add_argument("--fixtures-dir", required=True)
    ap.add_argument("--random-per-fixture", type=int, default=40)
    ap.add_argument("--seed", type=int, default=20261211)
    args = ap.parse_args()

    fixtures = sorted(p for p in Path(args.fixtures_dir).iterdir() if p.is_dir())
    if not fixtures:
        print("No fixtures found!", file=sys.stderr)
        return 2

    rng = random.Random(args.seed)
    with tempfile.TemporaryDirectory(prefix="leanvm-verus-diff-") as td:
        tmpdir = Path(td)
        all_cases: list[tuple[str, str, str, str]] = []
        for fx in fixtures:
            bc = (fx / "bytecode.bin").read_bytes()
            pub = (fx / "public_input.bin").read_bytes()
            proof = (fx / "proof.bin").read_bytes()
            all_cases.extend(
                generate_mutations(fx.name, bc, pub, proof, tmpdir, rng, args.random_per_fixture)
            )

        path_triples = [(b, p, pr) for _, b, p, pr in all_cases]
        up_res, up_dt = run_batch(args.upstream_bin, path_triples)
        ve_res, ve_dt = run_batch(args.verus_bin, path_triples)

        verdict_mismatches = 0
        reason_mismatches = 0
        panics_up = 0
        panics_ve = 0
        accepts = 0
        rejects = 0
        reason_hist: dict[str, int] = {}

        for (label, _, _, _), u, v in zip(all_cases, up_res, ve_res):
            uk = u.split(" ", 1)[0]
            vk = v.split(" ", 1)[0]
            if uk == "panic":
                panics_up += 1
            if vk == "panic":
                panics_ve += 1
            if vk == "accept":
                accepts += 1
            elif vk == "reject":
                rejects += 1
                reason_hist[v] = reason_hist.get(v, 0) + 1

            if uk != vk:
                verdict_mismatches += 1
                print(f"[VERDICT MISMATCH] {label}\n  upstream: {u}\n  verus:    {v}")
            elif u != v:
                reason_mismatches += 1
                if reason_mismatches <= 15:
                    print(f"[REASON DIFF] {label}\n  upstream: {u}\n  verus:    {v}")

        print(f"=== Differential Verification Summary ===")
        print(f"Fixtures tested:      {len(fixtures)}")
        print(f"Total cases run:      {len(all_cases)} (accept={accepts}, reject={rejects})")
        print(f"Verdict mismatches:   {verdict_mismatches}")
        print(f"Exact-reason diffs:   {reason_mismatches}")
        print(f"Upstream panics:      {panics_up}")
        print(f"Verus panics:         {panics_ve}")
        print(f"Upstream wall time:   {up_dt:.3f}s")
        print(f"Verus wall time:      {ve_dt:.3f}s")
        print(f"Distinct rejection reasons triggered: {len(reason_hist)}")
        for reason, count in sorted(reason_hist.items(), key=lambda kv: -kv[1])[:12]:
            print(f"  {count:4d}x  {reason}")

        if verdict_mismatches != 0 or panics_ve != 0:
            return 1
        return 0


if __name__ == "__main__":
    sys.exit(main())
