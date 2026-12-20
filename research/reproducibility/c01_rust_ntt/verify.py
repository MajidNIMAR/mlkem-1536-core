"""Exact linear-algebra check of the source-pinned R1 scalar NTT.

This is a manually transcribed model of the pinned Rust source, not a Rust
parser, compiler proof, binary qualification, or a cryptographic bound.
The scalar modular-operation contract is checked in this public package.
"""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
ENGINE = ROOT / "crates/kem1536/src/engine_poly.rs"
KEM = ROOT / "crates/kem1536/src/dev_kem.rs"
SPEC = ROOT / "docs/SPECIFICATION_DEV_Q7681_R1.md"
ENGINE_SHA = "3de875c98b9dfd2d511d3774d263da24fdcfe03e917a90bbb6bcadd540a175b0"
KEM_SHA = "8c4a307103bb1338344986e2426c1ae5d8b04a5bcd614a2842b99dec495c0a28"
SPEC_SHA = "f9174d6daa5fc8e06513579c366279970c775d79cf85d9d8ed2e6b16cb89d47a"

N = 256
Q = 7681
PSI = 4055
OMEGA = 5685
PSI_INVERSE = 2811
OMEGA_INVERSE = 5653
N_INVERSE = 7651
RECIP32 = (1 << 32) // Q


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def source_contract() -> dict[str, str]:
    assert sha(ENGINE) == ENGINE_SHA, "engine source pin"
    assert sha(KEM) == KEM_SHA, "KEM source pin"
    assert sha(SPEC) == SPEC_SHA, "specification pin"
    engine = ENGINE.read_text(encoding="utf-8")
    kem = KEM.read_text(encoding="utf-8")
    for name, value in (
        ("N", N), ("Q", Q), ("PSI", PSI), ("OMEGA", OMEGA),
        ("PSI_INVERSE", PSI_INVERSE), ("OMEGA_INVERSE", OMEGA_INVERSE),
        ("N_INVERSE", N_INVERSE),
    ):
        assert re.search(rf"const {name}: u(?:16|size) = {value};", engine), name
    for marker in (
        "let j = (i as u8).reverse_bits() as usize;",
        "let half = length >> 1;",
        "let high = product(values[start + offset + half], std::hint::black_box(twiddle));",
        "values[start + offset] = reduce_once(u32::from(low) + u32::from(high));",
        "reduce_once(u32::from(low) + u32::from(Q) - u32::from(high))",
        "const FORWARD_TWIDDLES: [u16; N - 1] = stage_twiddles(OMEGA);",
        "const INVERSE_TWIDDLES: [u16; N - 1] = stage_twiddles(OMEGA_INVERSE);",
        "const TWIST: [u16; N] = public_powers(PSI, 1);",
        "const UNTWIST_SCALED: [u16; N] = public_powers(PSI_INVERSE, N_INVERSE);",
        "const RECIP32: u64 = (1_u64 << 32) / (Q as u64);",
        "let t = x.wrapping_sub(u32::from(Q));",
        "t.wrapping_add((t >> 31) * u32::from(Q)) as u16",
        "let x = u32::from(a) * u32::from(b);",
        "let estimate = ((u64::from(x) * RECIP32) >> 32) as u32;",
        "reduce_once(x - estimate * u32::from(Q))",
        "transform(&mut out.values, &FORWARD_TWIDDLES);",
        "transform(&mut out.coefficients, &INVERSE_TWIDDLES);",
        "sum.multiply_add_assign(&matrix_entry, secret);",
        "sum.inverse_into(&mut product);",
    ):
        assert marker in (kem if marker.startswith("sum.") else engine), marker
    return {"engine": ENGINE_SHA, "kem": KEM_SHA, "spec": SPEC_SHA}


def scalar_contract() -> dict[str, int]:
    """Exhaustive quotient-interval proof for all u32 values, plus reduction.

    For x in [k*q,(k+1)*q-1], floor(x*A/2^32) is monotone. Checking its
    endpoints proves k-1 <= estimate <= k for every x in that interval.
    The intervals partition all 2^32 inputs without iterating each input.
    """
    width = 1 << 32
    assert RECIP32 == 559167
    assert width == RECIP32 * Q + 5569
    assert 0 < 5569 < Q
    assert (width - 1) * RECIP32 < 1 << 64
    intervals = (width - 1) // Q + 1
    for k in range(intervals):
        lower = k * Q
        upper = min((k + 1) * Q - 1, width - 1)
        estimate_lower = lower * RECIP32 // width
        estimate_upper = upper * RECIP32 // width
        assert estimate_lower >= k - 1, (k, "lower")
        assert estimate_upper <= k, (k, "upper")
    # Rust's wrapping subtraction and correction on its entire proved range.
    for value in range(2 * Q):
        t = (value - Q) % width
        got = (t + (t >> 31) * Q) % width
        assert got < 1 << 16, value
        got &= 0xffff  # Rust's `as u16` after the wrapping correction.
        assert got == value % Q, value
    product_max = (Q - 1) ** 2
    assert product_max == 58_982_400
    assert product_max < width
    assert 2 * Q - 1 < 1 << 16
    return {"quotient_intervals": intervals,
            "reduce_once_inputs": 2 * Q,
            "max_canonical_product": product_max}


def roots() -> None:
    assert pow(PSI, N, Q) == Q - 1
    assert pow(PSI, 2 * N, Q) == 1
    assert OMEGA == pow(PSI, 2, Q)
    assert pow(OMEGA, N, Q) == 1
    assert pow(OMEGA, N // 2, Q) == Q - 1
    assert PSI * PSI_INVERSE % Q == 1
    assert OMEGA * OMEGA_INVERSE % Q == 1
    assert N * N_INVERSE % Q == 1
    assert all(pow(OMEGA, k, Q) != 1 for k in range(1, N))


def public_powers(root: int, scale: int) -> list[int]:
    values = []
    value = scale
    for _ in range(N):
        values.append(value)
        value = value * root % Q
    return values


def stage_twiddles(root: int) -> list[int]:
    twiddles = [0] * (N - 1)
    for stage in range(8):
        half = 1 << stage
        stage_root = pow(root, N >> (stage + 1), Q)
        value = 1
        for offset in range(half):
            twiddles[half - 1 + offset] = value
            value = value * stage_root % Q
    return twiddles


def transform(values: list[int], twiddles: list[int]) -> list[int]:
    """The pinned bit reversal and eight modular butterfly stages."""
    values = values.copy()
    for i in range(N):
        j = int(f"{i:08b}"[::-1], 2)
        if i < j:
            values[i], values[j] = values[j], values[i]
    for stage in range(8):
        length = 2 << stage
        half = length >> 1
        stage_values = twiddles[half - 1 : length - 1]
        for start in range(0, N, length):
            for offset, twiddle in enumerate(stage_values):
                low = values[start + offset]
                high = values[start + offset + half] * twiddle % Q
                values[start + offset] = (low + high) % Q
                values[start + offset + half] = (low - high) % Q
    return values


def matrix_check() -> dict[str, int]:
    roots()
    twist = public_powers(PSI, 1)
    untwist_scaled = public_powers(PSI_INVERSE, N_INVERSE)
    forward_twiddles = stage_twiddles(OMEGA)
    inverse_twiddles = stage_twiddles(OMEGA_INVERSE)
    count_forward = 0
    count_inverse = 0
    for j in range(N):
        basis = [0] * N
        basis[j] = twist[j]
        actual = transform(basis, forward_twiddles)
        for k, value in enumerate(actual):
            expected = twist[j] * pow(OMEGA, j * k, Q) % Q
            assert value == expected, ("forward", j, k)
            count_forward += 1
    for k in range(N):
        basis = [0] * N
        basis[k] = 1
        actual = transform(basis, inverse_twiddles)
        for i, value in enumerate(actual):
            actual_value = value * untwist_scaled[i] % Q
            expected = N_INVERSE * pow(PSI_INVERSE, i, Q) * pow(OMEGA_INVERSE, i * k, Q) % Q
            assert actual_value == expected, ("inverse", k, i)
            count_inverse += 1
    # Orthogonality of the exact 256th root proves I F = identity.
    root_sums = []
    for d in range(N):
        ratio = pow(OMEGA, d, Q)
        term = 1
        total = 0
        for _ in range(N):
            total = (total + term) % Q
            term = term * ratio % Q
        assert total == (N if d == 0 else 0)
        root_sums.append(total)
    # Negacyclic wrap is exactly represented by the twist; the omega part
    # is periodic, so this check holds for every frequency k.
    wrap_checks = 0
    for i in range(N):
        for j in range(N):
            exponent = i + j
            wrapped = exponent % N
            sign = Q - 1 if exponent >= N else 1
            assert sign * twist[wrapped] % Q == pow(PSI, exponent, Q)
            assert pow(OMEGA, wrapped, Q) == pow(OMEGA, exponent, Q)
            wrap_checks += 1
    assert root_sums[0] == N
    return {"forward_matrix_entries": count_forward,
            "inverse_matrix_entries": count_inverse,
            "orthogonality_cases": len(root_sums),
            "negacyclic_basis_products": wrap_checks}


def verify() -> dict[str, object]:
    result: dict[str, object] = {
        "scope": "source-pinned transcribed scalar NTT, all canonical polynomial inputs",
        "sha256": source_contract(),
        "scalar_checks": scalar_contract(),
        "checks": matrix_check(),
        "assumptions": [
            "transcription of pinned Rust loop semantics into modular arithmetic",
            "no claim about compiler output, SHA3/SHAKE or KEM security",
        ],
    }
    expected = json.loads((HERE / "RESULT.json").read_text(encoding="utf-8"))
    assert result == expected, "frozen result changed"
    return result


if __name__ == "__main__":
    out = verify()
    print("PASS: pinned R1 scalar and NTT contracts", out["scalar_checks"], out["checks"])
