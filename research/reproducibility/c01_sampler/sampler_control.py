"""Finite controls and exact ideal-stream arithmetic for the R1 sampler.

This verifies a source pin and elementary distribution arithmetic. It does
not assert that fixed SHAKE output is random or prove Rust/LLVM equivalence.
"""

from __future__ import annotations

import argparse
from collections import Counter
from hashlib import sha256, shake_128, shake_256
from itertools import product
from math import comb
from pathlib import Path
import json


ROOT = Path(__file__).resolve().parents[3]
SOURCE = ROOT / "crates/kem1536/src/dev_kem.rs"
SPEC = ROOT / "docs/SPECIFICATION_DEV_Q7681_R1.md"
EXPECTED_SOURCE = "8c4a307103bb1338344986e2426c1ae5d8b04a5bcd614a2842b99dec495c0a28"
TAG = b"KEM1536-DEV-Q7681-R1\0"
Q = 7681
N = 256
L = 512


def source_gate() -> dict[str, str]:
    raw = SOURCE.read_bytes()
    digest = sha256(raw).hexdigest()
    if digest != EXPECTED_SOURCE:
        raise ValueError("Rust sampler source differs from the pinned image")
    text = raw.decode("utf-8")
    for anchor in (
        'h.update(TAG);\n    h.update(b"A\\0");\n    h.update(rho);\n    h.update(&[i, j]);',
        'let value = u16::from_le_bytes(pair) & 8191;',
        'if value < Q {',
        'xof_into(b"N\\0", &[seed, &[nonce]], &mut bytes);',
        'let a = bit(6 * j) + bit(6 * j + 1) + bit(6 * j + 2);',
        'let b = bit(6 * j + 3) + bit(6 * j + 4) + bit(6 * j + 5);',
        'uniform(rho, i as u8, j as u8)',
        'uniform(rho, j as u8, i as u8)',
    ):
        if anchor not in text:
            raise ValueError(f"missing pinned Rust sampler anchor: {anchor}")
    spec_text = SPEC.read_text(encoding="utf-8")
    for anchor in ("nonces 0..5", "6..11", "12 pour e2", "8191", "192 octets"):
        if anchor not in spec_text:
            raise ValueError(f"missing specification anchor: {anchor}")
    return {"dev_kem_sha256": digest, "spec_sha256": sha256(SPEC.read_bytes()).hexdigest()}


def masked_pair(lo: int, hi: int) -> int:
    return (lo + 256 * hi) & 8191


def cbd3_from_six_bits(x: int) -> int:
    return sum((x >> k) & 1 for k in range(3)) - sum((x >> k) & 1 for k in range(3, 6))


def sample_row(data: bytes, cap: int | None = None) -> tuple[list[int], int]:
    row: list[int] = []
    limit = len(data) // 2 if cap is None else min(cap, len(data) // 2)
    for k in range(limit):
        value = masked_pair(data[2 * k], data[2 * k + 1])
        if value < Q:
            row.append(value)
            if len(row) == N:
                return row, k + 1
    return row, limit


def cbd3_by_bits(data: bytes) -> list[int]:
    return [
        sum((data[(6 * j + k) // 8] >> ((6 * j + k) % 8)) & 1 for k in range(3))
        - sum((data[(6 * j + k) // 8] >> ((6 * j + k) % 8)) & 1 for k in range(3, 6))
        for j in range(N)
    ]


def cbd3_by_integer(data: bytes) -> list[int]:
    bits = int.from_bytes(data, "little")
    return [cbd3_from_six_bits((bits >> (6 * j)) & 63) for j in range(N)]


def exact_ideal_arithmetic() -> dict[str, object]:
    multiplicities = Counter(masked_pair(lo, hi) for lo, hi in product(range(256), repeat=2))
    assert len(multiplicities) == 8192
    assert set(multiplicities.values()) == {8}
    assert sum(multiplicities[x] for x in range(Q)) == 8 * Q
    cbd_counts = Counter(cbd3_from_six_bits(x) for x in range(64))
    assert cbd_counts == {-3: 1, -2: 6, -1: 15, 0: 20, 1: 15, 2: 6, 3: 1}
    tail_num = sum(comb(L, k) * Q**k * (8192 - Q) ** (L - k) for k in range(N))
    tail_den = 8192**L
    union_num = 36 * tail_num
    assert union_num * (1 << 540) > tail_den
    assert union_num * (1 << 539) < tail_den
    return {
        "pair_mask_uniform_multiplicity": 8,
        "pair_acceptance": f"{Q}/8192",
        "cbd3_counts_over_64_six_bit_strings": {str(k): cbd_counts[k] for k in range(-3, 4)},
        "ideal_36_stream_union_bound_log2_interval": "(-540,-539)",
        "ideal_tail_parameters": {"streams": 36, "candidates_per_stream": L, "required_accepts": N},
    }


def finite_fixed_function_control() -> dict[str, object]:
    rho = sha256(b"R1 sampler control rho").digest()
    seed = sha256(b"R1 sampler control noise").digest()
    matrix_addresses = set()
    max_candidates = 0
    for i, j in product(range(6), repeat=2):
        address = TAG + b"A\0" + rho + bytes((i, j))
        matrix_addresses.add(address)
        data = shake_128(address).digest(2 * L)
        row, consumed = sample_row(data, cap=L)
        if len(row) != N:
            raise AssertionError("fixture row did not meet the cap")
        assert row == sample_row(data)[0]
        assert all(0 <= x < Q for x in row)
        max_candidates = max(max_candidates, consumed)
    assert len(matrix_addresses) == 36
    noise_addresses = set()
    for nonce in range(13):
        address = TAG + b"N\0" + seed + bytes((nonce,))
        noise_addresses.add(address)
        data = shake_256(address).digest(192)
        a = cbd3_by_bits(data)
        b = cbd3_by_integer(data)
        assert a == b and len(a) == N
        assert all(-3 <= x <= 3 for x in a)
        assert all(0 <= x % Q < Q for x in a)
    assert len(noise_addresses) == 13
    assert not matrix_addresses.intersection(noise_addresses)
    return {
        "matrix_fixture_addresses": 36,
        "noise_fixture_addresses": 13,
        "max_candidates_fixture": max_candidates,
        "noise_fixture_coefficients_checked": 13 * N,
        "note": "finite fixtures; no distribution or fixed-SHAKE bound",
    }


def make_result() -> dict[str, object]:
    return {
        "scope": "source-pinned finite sampler and ideal-stream arithmetic only; no fixed-SHAKE security claim",
        "source": source_gate(),
        "ideal_stream_arithmetic": exact_ideal_arithmetic(),
        "fixed_function_fixture_control": finite_fixed_function_control(),
        "nonce_schedule": {
            "keygen_s": list(range(6)),
            "keygen_e": list(range(6, 12)),
            "encryption_r": list(range(6)),
            "encryption_e1": list(range(6, 12)),
            "encryption_e2": 12,
            "same_seed_same_nonce_reuses_output": True,
        },
    }


def main() -> None:
    parser = argparse.ArgumentParser()
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--write", action="store_true")
    group.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    result = make_result()
    encoded = json.dumps(result, indent=2, ensure_ascii=False, sort_keys=True) + "\n"
    path = Path(__file__).with_name("RESULT.json")
    if args.write:
        if path.exists():
            raise FileExistsError(path)
        path.write_text(encoded, encoding="utf-8")
    if args.verify and path.read_text(encoding="utf-8") != encoded:
        raise ValueError("result mismatch")
    print("PASS sampler source gate, ideal arithmetic, nonce addresses and finite controls")


if __name__ == "__main__":
    main()
