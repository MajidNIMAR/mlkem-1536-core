"""Independent, finite transcription control for the 13-byte R1 validator.

This checks the manuscript's source transcription against a separate
integer-bitstream definition. It does not replace the author's universal Z3
proof or prove Rust/LLVM equivalence.
"""

from __future__ import annotations

import hashlib
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
RUST = ROOT / "crates/kem1536/src/dev_kem.rs"
EXPECTED = "8c4a307103bb1338344986e2426c1ae5d8b04a5bcd614a2842b99dec495c0a28"
assert hashlib.sha256(RUST.read_bytes()).hexdigest() == EXPECTED
Q = 7681


def source_group(data: bytes) -> tuple[int, ...]:
    assert len(data) == 13
    b = tuple(data)
    return (
        b[0] | ((b[1] & 31) << 8),
        (b[1] >> 5) | (b[2] << 3) | ((b[3] & 3) << 11),
        (b[3] >> 2) | ((b[4] & 127) << 6),
        (b[4] >> 7) | (b[5] << 1) | ((b[6] & 15) << 9),
        (b[6] >> 4) | (b[7] << 4) | ((b[8] & 1) << 12),
        (b[8] >> 1) | ((b[9] & 63) << 7),
        (b[9] >> 6) | (b[10] << 2) | ((b[11] & 7) << 10),
        (b[11] >> 3) | (b[12] << 5),
    )


def direct_group(data: bytes) -> tuple[int, ...]:
    stream = int.from_bytes(data, "little")
    return tuple((stream >> (13 * j)) & 8191 for j in range(8))


def flag(value: int) -> int:
    return ((((value - Q) & 0xFFFFFFFF) >> 31) ^ 1) & 1


cases = [bytes(13), bytes([255] * 13), bytes(range(13)), bytes(255 - i for i in range(13))]
cases += [((1 << bit).to_bytes(13, "little")) for bit in range(104)]
checked = 0
for data in cases:
    assert source_group(data) == direct_group(data)
    decoded = source_group(data)
    assert int(any(flag(x) for x in decoded)) == int(any(x >= Q for x in decoded))
    assert sum(x << (13 * j) for j, x in enumerate(decoded)).to_bytes(13, "little") == data
    checked += 1

single_field = 0
for j in range(8):
    for value in range(8192):
        data = (value << (13 * j)).to_bytes(13, "little")
        expected = [0] * 8
        expected[j] = value
        assert source_group(data) == tuple(expected)
        assert direct_group(data) == tuple(expected)
        assert flag(value) == int(value >= Q)
        single_field += 1

print(f"PASS independent validator transcription: {checked} group cases, {single_field} field cases")
