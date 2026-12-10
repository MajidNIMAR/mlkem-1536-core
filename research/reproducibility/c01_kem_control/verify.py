"""Source-pinned KEM control-flow and universal 13-bit validation checks.

This is a restricted source-level reader, not a Rust parser or binary proof.
It accepts only the pinned R1 source and checks explicit operation order.
Z3 discharges the bit-level equivalence of the direct 13-byte validator.
"""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
RUST = ROOT / "crates/kem1536/src/dev_kem.rs"
SPEC = ROOT / "docs/SPECIFICATION_DEV_Q7681_R1.md"
MODEL = HERE / "R1_KEM_Control.ec"
PINS = {
    "rust": "8c4a307103bb1338344986e2426c1ae5d8b04a5bcd614a2842b99dec495c0a28",
    "spec": "f9174d6daa5fc8e06513579c366279970c775d79cf85d9d8ed2e6b16cb89d47a",
}
Q = 7681


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def block(text: str, start: str) -> str:
    """Return a brace-delimited body at a unique source anchor."""
    assert text.count(start) == 1, start
    at = text.index(start)
    left = text.index("{", at)
    depth = 0
    for pos in range(left, len(text)):
        if text[pos] == "{":
            depth += 1
        elif text[pos] == "}":
            depth -= 1
            if depth == 0:
                return text[left + 1 : pos]
    raise AssertionError(f"unterminated block: {start}")


def ordered_unique(body: str, marks: tuple[str, ...]) -> None:
    positions = []
    for mark in marks:
        assert body.count(mark) == 1, f"anchor count: {mark}"
        positions.append(body.index(mark))
    assert positions == sorted(positions), "operation order changed"


def source_contract() -> dict[str, object]:
    assert sha(RUST) == PINS["rust"]
    assert sha(SPEC) == PINS["spec"]
    source = RUST.read_text(encoding="utf-8")
    for name, value in (
        ("Q", 7681),
        ("RANK", 6),
        ("PUBLIC_KEY_BYTES", 2528),
        ("PRIVATE_KEY_BYTES", 5088),
        ("CIPHERTEXT_BYTES", 2656),
        ("SHARED_SECRET_BYTES", 32),
    ):
        assert re.search(rf"pub const {name}: [^=]+ = {value};", source), name
    assert 6 * 416 == 2496
    assert 2496 + 32 == 2528
    assert 2496 + 2528 + 32 + 32 == 5088
    assert 2496 + 160 == 2656

    keygen = block(source, "fn keygen_internal(")
    ordered_unique(
        keygen,
        (
            "pke_keygen_into(d, &mut sk[..VECTOR_BYTES])",
            "copy_from_slice(ek.as_bytes())",
            "copy_from_slice(&hash_public(ek.as_bytes()))",
            "copy_from_slice(z)",
            "(ek, DecapsulationKey(sk))",
        ),
    )
    assert "sk[VECTOR_BYTES..VECTOR_BYTES + PUBLIC_KEY_BYTES]" in keygen
    assert "sk[VECTOR_BYTES + PUBLIC_KEY_BYTES..PRIVATE_KEY_BYTES - 32]" in keygen
    assert "sk[PRIVATE_KEY_BYTES - 32..]" in keygen

    enc = block(source, "fn encaps_internal(")
    ordered_unique(
        enc,
        (
            'derive_into(b"G\\0", &[m, &hash_public(ek.as_bytes())], &mut material)',
            "pke_encrypt(ek, m, &EncryptionCoins(seed_tail(&material)))",
            "key.copy_from_slice(&material[..32])",
            "(c, SharedSecret(key))",
        ),
    )
    assert "material[32..]" in block(source, "fn seed_tail(")

    dec = block(source, "pub fn decapsulate(")
    ordered_unique(
        dec,
        (
            "pke_decrypt_into(&dk.0[..VECTOR_BYTES], c, &mut m)",
            'derive_into(b"G\\0", &[&m[..], &dk.0[offset..offset + 32]], &mut material)',
            "pke_encrypt_into(ek, &m, &EncryptionCoins(seed_tail(&material)), &mut cp)",
            'xof_into(b"J\\0", &[&dk.0[offset + 32..], c.as_bytes()], &mut key)',
            "assign_shared_secret_into(",
            "c.as_bytes().ct_eq(&cp[..])",
            "SharedSecret(Zeroizing::new(*key))",
        ),
    )
    assert "let offset = VECTOR_BYTES + PUBLIC_KEY_BYTES" in dec
    assert "let ek = &dk.0[VECTOR_BYTES..VECTOR_BYTES + PUBLIC_KEY_BYTES]" in dec
    assert "key.copy_from_slice" not in dec
    assign = block(source, "fn assign_shared_secret_into(")
    assert "out.ct_assign(good, valid)" in assign

    ek_import = block(block(source, "impl EncapsulationKey {"), "pub fn from_bytes(")
    assert "if bytes.len() != PUBLIC_KEY_BYTES" in ek_import
    assert "validate_vector_encoding(&bytes[..VECTOR_BYTES])?" in ek_import
    dk_import = block(block(source, "impl DecapsulationKey {"), "pub fn from_bytes(")
    ordered_unique(
        dk_import,
        (
            "if bytes.len() != PRIVATE_KEY_BYTES",
            "validate_vector_encoding(&bytes[..VECTOR_BYTES])?",
            "validate_vector_encoding(&ek[..VECTOR_BYTES])?",
            "hash_public(ek)",
            "key.copy_from_slice(bytes)",
        ),
    )
    assert "ct_eq(&bytes[offset..offset + 32])" in dk_import
    ct_import = block(block(source, "impl Ciphertext {"), "pub fn from_bytes(")
    assert "if bytes.len() != CIPHERTEXT_BYTES" in ct_import
    assert "validate_vector_encoding" not in ct_import

    validator = block(source, "fn validate_vector_encoding(")
    assert "for group in bytes.chunks_exact(13)" in validator
    assert validator.count("noncanonical |= noncanonical_13(") == 8
    assert "if noncanonical != 0" in validator
    assert "((u32::from(value).wrapping_sub(u32::from(Q)) >> 31) ^ 1) as u16" in block(
        source, "fn noncanonical_13("
    )
    assert "c.as_bytes().ct_eq(&cp[..])" in dec
    return {
        "sha256": {"rust": sha(RUST), "spec": sha(SPEC), "model": sha(MODEL)},
        "object_bytes": {"ek": 2528, "dk": 5088, "ct": 2656, "u": 2496, "v": 160},
        "checked_routines": [
            "keygen_internal", "encaps_internal", "decapsulate", "seed_tail",
            "assign_shared_secret_into", "EncapsulationKey::from_bytes",
            "DecapsulationKey::from_bytes", "Ciphertext::from_bytes",
            "validate_vector_encoding", "noncanonical_13",
        ],
    }


def prove_validator(z3) -> list[dict[str, str]]:
    bytes8 = [z3.BitVec(f"b{i}", 8) for i in range(13)]
    b = [z3.ZeroExt(8, x) for x in bytes8]
    decoded = [
        b[0] | ((b[1] & 31) << 8),
        (b[1] >> 5) | (b[2] << 3) | ((b[3] & 3) << 11),
        (b[3] >> 2) | ((b[4] & 127) << 6),
        (b[4] >> 7) | (b[5] << 1) | ((b[6] & 15) << 9),
        (b[6] >> 4) | (b[7] << 4) | ((b[8] & 1) << 12),
        (b[8] >> 1) | ((b[9] & 63) << 7),
        (b[9] >> 6) | (b[10] << 2) | ((b[11] & 7) << 10),
        (b[11] >> 3) | (b[12] << 5),
    ]
    results = []

    def unsat(name: str, proposition) -> None:
        solver = z3.Solver()
        solver.set("timeout", 120000)
        solver.add(proposition)
        value = solver.check()
        assert value == z3.unsat, f"{name}: {value}"
        results.append({"claim": name, "result": "unsat"})

    for j in range(8):
        independent = z3.BitVecVal(0, 16)
        for k in range(13):
            index = 13 * j + k
            bit = z3.ZeroExt(15, z3.Extract(index % 8, index % 8, bytes8[index // 8]))
            independent = independent | (bit << k)
        unsat(f"validator_coefficient_{j}_equals_bitdecode13", decoded[j] != independent)
        unsigned_ge = z3.UGE(decoded[j], z3.BitVecVal(Q, 16))
        source_flag = (z3.LShR(z3.ZeroExt(16, decoded[j]) - z3.BitVecVal(Q, 32), 31)
                       ^ z3.BitVecVal(1, 32))
        unsat(f"validator_flag_{j}_iff_noncanonical", (source_flag != 0) != unsigned_ge)

    # Repack the source-decoded coefficients into the original 13 bytes.
    # This proves the 104-bit block map is bijective, with no uncovered bits.
    for byte_index in range(13):
        reconstructed = z3.BitVecVal(0, 8)
        for byte_bit in range(8):
            global_bit = 8 * byte_index + byte_bit
            coefficient = global_bit // 13
            coefficient_bit = global_bit % 13
            bit = z3.ZeroExt(7, z3.Extract(coefficient_bit, coefficient_bit,
                                          decoded[coefficient]))
            reconstructed = reconstructed | (bit << byte_bit)
        unsat(f"repack_decoded_group_byte_{byte_index}",
              reconstructed != bytes8[byte_index])

    whole_or = z3.BitVecVal(0, 32)
    any_bad = []
    for value in decoded:
        whole_or = whole_or | (
            z3.LShR(z3.ZeroExt(16, value) - z3.BitVecVal(Q, 32), 31)
            ^ z3.BitVecVal(1, 32)
        )
        any_bad.append(z3.UGE(value, z3.BitVecVal(Q, 16)))
    unsat("validator_group_or_iff_any_bad_coefficient", (whole_or != 0) != z3.Or(*any_bad))
    return results


def result(z3) -> dict[str, object]:
    source = source_contract()
    return {
        "scope": "source-level control-flow and 13-byte validator; no Rust/MIR/binary equivalence",
        "source_contract": source,
        "solver": z3.get_version_string(),
        "checks": prove_validator(z3),
    }


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--z3-path", required=True, type=Path)
    parser.add_argument("action", choices=("write", "verify"))
    args = parser.parse_args()
    sys.path.insert(0, str(args.z3_path))
    import z3  # noqa: PLC0415

    record = result(z3)
    encoded = json.dumps(record, sort_keys=True, indent=2) + "\n"
    target = HERE / "RESULT.json"
    if args.action == "write":
        assert not target.exists(), "record already exists"
        target.write_text(encoded, encoding="utf-8")
    else:
        assert target.read_text(encoding="utf-8") == encoded
    print(f"PASS source contract; {len(record['checks'])} universal validator obligations")


if __name__ == "__main__":
    main()
