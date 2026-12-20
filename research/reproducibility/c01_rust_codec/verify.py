"""Source-pinned scalar and bit-layout checks for the R1 PKE refinement.

This checks finite scalar domains and position bijections. The all-vector
and PKE composition arguments are stated in PROOF.md; no Rust parser or
fixed-function security claim is made here.
"""

from __future__ import annotations

import hashlib
import importlib.util
import json
from pathlib import Path
import subprocess
import sys


ROOT = Path(__file__).resolve().parents[3]
HERE = Path(__file__).resolve().parent
Q = 7681
N = 256
B = 1 << 32
RECIP = B // Q
PINS = {
    "crates/kem1536/src/dev_kem.rs": "8c4a307103bb1338344986e2426c1ae5d8b04a5bcd614a2842b99dec495c0a28",
    "crates/kem1536/src/engine_poly.rs": "3de875c98b9dfd2d511d3774d263da24fdcfe03e917a90bbb6bcadd540a175b0",
    "research/reproducibility/c01_fo/R1_PKE_Codec_Semantics.ec": "ed110ea47fa118b0777cf5cc3073cc5bf42cf306761661d6df50c7fc08408918",
    "research/reproducibility/c01_fo/R1_ByteCodec.ec": "5623ec270534e2cc6c907655b922c8e5a6e49dd18ad02614fbd679d733d2f4ad",
    "research/reproducibility/c01_fo/R1_Quantize.ec": "529575e9769a3ba2a98520aecc8ffe4000379a448fbe1d89721598743726a652",
    "research/reproducibility/c01_fo/R1_Ring.ec": "81f79789c5cd38a2169553aeffb206c38a4b8cb384c3e7eb77804def5194f847",
    "research/reproducibility/c01_fo/R1_PKE_Algebra.ec": "2ee7358f54f46964bb31e0e5ae674c830d9c4244cddedaa6027fd2d555bbb433",
    "research/reproducibility/c01_fo/R1_RingCodec.ec": "3dc5634c38f63b502ddece0d4a77eeb7f376d7e82c285aeac364cfcc6cd2c543",
    "research/reproducibility/c01_fo/R1_VectorCodec.ec": "6bed4c647344e9225962e0c85289fd1674d4c6ee7a147bc5bd199f3b10d1d37d",
    "research/reproducibility/c01_fo/R1_PolyCompression.ec": "27162f4eaeb7766f22c352924fd96f2e9cdf756549d6ca945f08391b0bf82583",
    "research/reproducibility/c01_fo/R1_MessageCodec.ec": "dec91c15bf993c80f6f88f19529220eb18398e2d8457be56c51949834d4cdac3",
    "research/reproducibility/c01_rust_ntt/verify.py": "2712366abe2f63ef2546079678bc82517e142f6f30c6ec7843c79afdf9c222df",
    "research/reproducibility/c01_kem_control/R1_KEM_Control.ec": "ce14cc988818d631de9a683122dd05d37faa5c30a56b0960c5a150448373b4db",
    "research/reproducibility/c01_kem_control/verify.py": "d8b15faacd1c18469242fe7dc6e53df89b55a1f53bac51e3994497b5a0a80239",
}


def sha(path: Path) -> str:
    raw = path.read_bytes()
    # Git stores EasyCrypt text with LF; Windows worktrees may use CRLF.
    if path.suffix == ".ec":
        raw = raw.replace(b"\r\n", b"\n")
    return hashlib.sha256(raw).hexdigest()


def pin_and_source() -> None:
    for relative, expected in PINS.items():
        assert sha(ROOT / relative) == expected, relative
    source = (ROOT / "crates/kem1536/src/dev_kem.rs").read_text(encoding="utf-8")
    scalar = (ROOT / "crates/kem1536/src/engine_poly.rs").read_text(encoding="utf-8")
    model = (ROOT / "research/reproducibility/c01_fo/R1_PKE_Codec_Semantics.ec").read_text(encoding="utf-8")
    quant = (ROOT / "research/reproducibility/c01_fo/R1_Quantize.ec").read_text(encoding="utf-8")
    anchors = (
        "let bit = j * width + k;",
        "bytes[bit / 8] |= (((value >> k) & 1) as u8) << (bit % 8);",
        "u16::from((bytes[bit / 8] >> (bit % 8)) & 1) << k",
        "reduce_once(u32::from(v))",
        "quotient((u32::from(x) << width) + u32::from(Q / 2))",
        "((u32::from(x) * u32::from(Q) + (1 << (width - 1))) >> width)",
        "decompress(u16::from((message[i / 8] >> (i % 8)) & 1), 1)",
        "m[i / 8] |= (compress(x, 1) as u8) << (i % 8);",
        'derive_into(b"KG\\0", &[d, &[6]], &mut expanded)',
        "uniform(rho, i as u8, j as u8).forward_into(&mut matrix_entry)",
        "uniform(rho, j as u8, i as u8).forward_into(&mut matrix_entry)",
        "sum.multiply_add_assign(&matrix_entry, transformed)",
        "sum.multiply_add_assign(&left, &right)",
        "seed.scalar_error_into(&mut coefficient)",
        'const TAG: &[u8] = b"KEM1536-DEV-Q7681-R1\\0";',
        'Digest::update(&mut h, b"H\\0")',
        'derive_into(b"G\\0", &[m, &hash_public(ek.as_bytes())], &mut material)',
        'xof_into(b"J\\0", &[&dk.0[offset + 32..], c.as_bytes()], &mut key)',
        'xof_into(b"N\\0", &[seed, &[nonce]], &mut bytes)',
        'h.update(b"A\\0")',
    )
    for item in anchors:
        assert item in source, item
    assert "estimate + 1 - (remainder.wrapping_sub(u32::from(Q)) >> 31)" in scalar
    for item in (
        "op kg_total", "op enc_total", "op decrypt_total", "noise_vector sigma 0",
        "noise_vector sigma 6", "noise_vector coins 0", "noise_vector coins 6",
        "noise_poly coins 12", "uniform_poly rho i j", "compress_v5 v",
    ):
        assert item in model, item
    for item in ("op compress5", "op decompress5", "op compress1", "op decompress1"):
        assert item in quant, item
    # Existing public check pins wrapper order/import. Invoke its source
    # contract without importing Z3. This does not replay its SMT obligations.
    reader = ROOT / "research/reproducibility/c01_kem_control/verify.py"
    spec = importlib.util.spec_from_file_location("r1_kem_reader", reader)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    module.source_contract()
    ntt = ROOT / "research/reproducibility/c01_rust_ntt/verify.py"
    process = subprocess.run(
        [sys.executable, "-I", "-S", "-B", str(ntt)],
        cwd=ROOT, capture_output=True, text=True, check=True,
    )
    assert process.stdout.startswith("PASS: pinned R1 scalar and NTT contracts")
    # The invoked reader checks the scalar/NTT source transcription. This
    # capsule neither invokes EasyCrypt nor replays full Rust/PKE semantics.


def quotient_contract() -> int:
    """Endpoint and correction argument covers every u32, not samples."""
    assert RECIP == 559167
    assert B == RECIP * Q + 5569
    assert (B - 1) * RECIP < 1 << 64
    intervals = (B - 1) // Q + 1
    for k in range(intervals):
        lower = k * Q
        upper = min((k + 1) * Q - 1, B - 1)
        lo = lower * RECIP // B
        hi = upper * RECIP // B
        assert k - 1 <= lo <= hi <= k
        assert hi * Q <= upper
    # Source correction depends only on the remainder, which is in [0,2q).
    for remainder in range(2 * Q):
        flag = ((remainder - Q) % B) >> 31
        assert flag == (1 if remainder < Q else 0)
    return intervals


def source_quotient(x: int) -> int:
    assert 0 <= x < B
    estimate = x * RECIP // B
    remainder = x - estimate * Q
    return estimate + 1 - (((remainder - Q) % B) >> 31)


def codecs() -> dict[str, int]:
    # The source bit position b=j*w+k is a bijection from (j,k) to the
    # complete output bit interval. Each byte/bit pair is then unique.
    total_positions = 0
    scalar_values = 0
    for width in (13, 5, 1):
        bits = [j * width + k for j in range(N) for k in range(width)]
        assert bits == list(range(N * width))
        assert len({(b // 8, b % 8) for b in bits}) == N * width
        assert max(bits) // 8 + 1 == N * width // 8
        total_positions += len(bits)
        for value in range(1 << width):
            assert value == sum(((value >> k) & 1) << k for k in range(width))
            scalar_values += 1
    # For every canonical coefficient and all compressed symbols, the
    # source formulas agree with the defined EasyCrypt integer formulas.
    quantized = 0
    for width in (5, 1):
        for x in range(Q):
            numerator = (x << width) + Q // 2
            assert numerator < B
            source = source_quotient(numerator) & ((1 << width) - 1)
            model = (numerator // Q) % (1 << width)
            assert source == model
            quantized += 1
        for symbol in range(1 << width):
            numerator = symbol * Q + (1 << (width - 1))
            assert numerator < B
            assert numerator >> width == numerator // (1 << width)
    # decode_polynomial_into applies reduce_once to any unpacked 13-bit
    # symbol; the public scalar replay proves this entire input range.
    assert (1 << 13) - 1 < 2 * Q
    # Every message bit position i maps to its unique byte and bit.
    message_bits = {(i // 8, i % 8) for i in range(N)}
    assert len(message_bits) == N
    assert max(i // 8 for i in range(N)) == 31
    return {"bit_positions": total_positions,
            "scalar_values": scalar_values,
            "quantized_coefficients": quantized,
            "quotient_intervals": quotient_contract()}


def main() -> None:
    pin_and_source()
    result = {"scope": "conditional deterministic PKE and KEM wrapper source-model composition",
              "pins": PINS, "checks": codecs(),
              "open": ["manual source transcription",
                       "EasyCrypt and SMT replay not performed by this capsule",
                       "fixed SHA3/SHAKE security assumptions",
                       "full Rust and binary semantics", "IND-CCA resources"]}
    assert result == json.loads((HERE / "RESULT.json").read_text(encoding="utf-8"))
    print("PASS: pinned R1 PKE codec and quotient contracts", result["checks"])


if __name__ == "__main__":
    main()
