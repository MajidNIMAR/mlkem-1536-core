"""Source-bound, finite control of the honest-key matrix coupling.

No sampled result is promoted to a population probability.  The theorem and
the remaining fixed-function premise are stated separately in PROOF.md.
"""

from __future__ import annotations

import argparse
import gzip
from hashlib import sha256, sha3_512, shake_128
import json
from math import comb
from pathlib import Path


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
SOURCE = ROOT / "crates/kem1536/src/dev_kem.rs"
POLY_SOURCE = ROOT / "crates/kem1536/src/engine_poly.rs"
CRATE_MANIFEST = ROOT / "crates/kem1536/Cargo.toml"
LOCK = ROOT / "Cargo.lock"
SPEC = ROOT / "docs/SPECIFICATION_DEV_Q7681_R1.md"
VECTORS = ROOT / "results/engine/r1-001/vectors.jsonl.gz"
RESULT = HERE / "RESULT.json"
SOURCE_SHA256 = "8c4a307103bb1338344986e2426c1ae5d8b04a5bcd614a2842b99dec495c0a28"
POLY_SHA256 = "3de875c98b9dfd2d511d3774d263da24fdcfe03e917a90bbb6bcadd540a175b0"
MANIFEST_SHA256 = "201a6e832bbc6cec754a6de609f0b503cc1c98c7458f676ad2077a2a73823e47"
LOCK_SHA256 = "ad9f28bdd7332407c054eed738e782a81e60f0c5180022e8b173fb2987f70cb3"
TAG = b"KEM1536-DEV-Q7681-R1\0"
Q = 7681
RANK = 6
DEGREE = 256
CAP = 512


def sha(path: Path) -> str:
    return sha256(path.read_bytes()).hexdigest()


def source_gate() -> None:
    if sha(SOURCE) != SOURCE_SHA256:
        raise ValueError("Rust source differs from the pinned image")
    if sha(POLY_SOURCE) != POLY_SHA256:
        raise ValueError("Polynomial source differs from the pinned image")
    if sha(CRATE_MANIFEST) != MANIFEST_SHA256 or sha(LOCK) != LOCK_SHA256:
        raise ValueError("SHA3/SHAKE dependency closure differs from the pinned image")
    source = SOURCE.read_text(encoding="utf-8")
    poly_source = POLY_SOURCE.read_text(encoding="utf-8")
    if 'for i in 0..N {\n            self.coefficients[i] = value(i);' not in poly_source:
        raise ValueError("Polynomial::fill_with source structure differs")
    manifest = CRATE_MANIFEST.read_text(encoding="utf-8")
    if 'sha3.workspace = true' not in manifest or 'shake = { workspace = true, features = ["zeroize"] }' not in manifest:
        raise ValueError("SHA3/SHAKE manifest contract differs")
    lock = LOCK.read_text(encoding="utf-8")
    for package in ('name = "sha3"\nversion = "0.12.0"', 'name = "shake"\nversion = "0.1.0"'):
        if package not in lock:
            raise ValueError("SHA3/SHAKE locked version differs")
    for anchor in (
        'const TAG: &[u8] = b"KEM1536-DEV-Q7681-R1\\0";',
        'derive_into(b"KG\\0", &[d, &[6]], &mut expanded);',
        'h.update(b"A\\0");',
        'h.update(rho);',
        'h.update(&[i, j]);',
        'reader.read(&mut pair);',
        'let value = u16::from_le_bytes(pair) & 8191;',
        'if value < Q {',
        'result.fill_with(|_| loop {',
        'uniform(rho, i as u8, j as u8)',
        'uniform(rho, j as u8, i as u8)',
    ):
        if anchor not in source:
            raise ValueError("Rust source structure differs: " + anchor)
    spec = SPEC.read_text(encoding="utf-8")
    for anchor in ("A[i,j]", "SHAKE128", "Z_7681", "8191"):
        if anchor not in spec:
            raise ValueError("R1 specification differs: " + anchor)


def accepted_prefix(data: bytes) -> tuple[list[int], int | None]:
    if len(data) != 2 * CAP:
        raise ValueError("a 512-candidate prefix is required")
    accepted: list[int] = []
    for position in range(CAP):
        value = (data[2 * position] | (data[2 * position + 1] << 8)) & 8191
        if value < Q:
            accepted.append(value)
            if len(accepted) == DEGREE:
                return accepted, position + 1
    return accepted, None


def first_row(rho: bytes, i: int, j: int) -> tuple[list[int], int | None]:
    address = TAG + b"A\0" + rho + bytes((i, j))
    return accepted_prefix(shake_128(address).digest(2 * CAP))


def boundary_controls() -> None:
    accepted = b"\x00\x00"
    rejected = b"\xff\xff"
    row, consumed = accepted_prefix(accepted * DEGREE + rejected * (CAP - DEGREE))
    assert len(row) == DEGREE and consumed == DEGREE
    row, consumed = accepted_prefix(rejected * (CAP - DEGREE) + accepted * DEGREE)
    assert len(row) == DEGREE and consumed == CAP
    row, consumed = accepted_prefix(rejected * (CAP - DEGREE + 1) + accepted * (DEGREE - 1))
    assert len(row) == DEGREE - 1 and consumed is None


def ideal_bound_interval() -> str:
    # Exact rational union bound for independent uniform 13-bit candidates.
    numerator = 36 * sum(
        comb(CAP, k) * Q**k * (8192 - Q) ** (CAP - k)
        for k in range(DEGREE)
    )
    denominator = 8192**CAP
    assert numerator * (1 << 539) < denominator
    assert numerator * (1 << 540) > denominator
    return "2^-540 < union_bound < 2^-539 (ideal independent streams only)"


def acquire() -> dict:
    source_gate()
    boundary_controls()
    vector_count = 0
    rows = 0
    bad_keys = 0
    bad_rows = 0
    max_candidates = 0
    a00_matches = 0
    rho_matches = 0
    with gzip.open(VECTORS, "rt", encoding="utf-8") as stream:
        for line in stream:
            vector = json.loads(line)
            vector_count += 1
            d = bytes(vector["d"])
            rho = bytes(vector["rho"])
            ek = bytes(vector["ek"])
            if len(d) != 32 or len(rho) != 32 or len(ek) != 2528:
                raise ValueError("vector length mismatch")
            expanded = sha3_512(TAG + b"KG\0" + d + bytes((6,))).digest()
            if rho != expanded[:32] or ek[-32:] != rho:
                raise ValueError("fixed KG / public-key rho mismatch")
            rho_matches += 1
            key_bad = False
            for i in range(RANK):
                for j in range(RANK):
                    row, consumed = first_row(rho, i, j)
                    rows += 1
                    if consumed is None:
                        bad_rows += 1
                        key_bad = True
                    else:
                        max_candidates = max(max_candidates, consumed)
                    if i == 0 and j == 0:
                        packed = sum(value << (13 * k) for k, value in enumerate(row))
                        encoded_row = packed.to_bytes(416, "little") if len(row) == DEGREE else b""
                        if encoded_row != bytes(vector["a00"]):
                            raise ValueError("archived Rust A[0,0] mismatch")
                        a00_matches += 1
            bad_keys += int(key_bad)
    if vector_count != 1000 or rows != 36000 or a00_matches != 1000:
        raise ValueError("archived corpus not complete")
    return {
        "schema": "c01-matrix-game-coupling-v1",
        "source_sha256": sha(SOURCE),
        "polynomial_source_sha256": sha(POLY_SOURCE),
        "crate_manifest_sha256": sha(CRATE_MANIFEST),
        "cargo_lock_sha256": sha(LOCK),
        "spec_sha256": sha(SPEC),
        "vectors_sha256": sha(VECTORS),
        "vectors_checked": vector_count,
        "rho_kg_and_ek_matches": rho_matches,
        "archived_rust_a00_matches": a00_matches,
        "matrix_streams_checked": rows,
        "cap_failures_in_fixed_fixture_keys": bad_keys,
        "cap_failures_in_fixed_fixture_streams": bad_rows,
        "max_candidates_in_successful_fixture_streams": max_candidates,
        "ideal_independent_stream_union_bound": ideal_bound_interval(),
        "fixed_sha3_shake_population_probability_claim": False,
        "universal_rust_equivalence_claim": False,
        "timing_or_resource_transcript_equality_claim": False,
    }


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("mode", choices=("capture", "verify"))
    mode = parser.parse_args().mode
    result = acquire()
    encoded = json.dumps(result, indent=2, sort_keys=True) + "\n"
    if mode == "capture":
        if RESULT.exists():
            raise FileExistsError(RESULT)
        RESULT.write_text(encoded, encoding="utf-8")
    elif RESULT.read_text(encoding="utf-8") != encoded:
        raise ValueError("retained result mismatch")
    print("PASS: pinned source, 1000 archived keys, 36000 matrix streams, three cap boundaries")


if __name__ == "__main__":
    main()
