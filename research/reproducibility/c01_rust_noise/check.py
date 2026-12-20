"""Source-pinned all-byte CBD(3) conversion check for the R1 noise role.

This verifies the functional conversion for every possible 192-byte XOF
output. It makes no claim about the distribution or secrecy of that output.
"""

from __future__ import annotations

from hashlib import sha256
from pathlib import Path
import re


ROOT = Path(__file__).resolve().parents[3]
PINS = {
    "crates/kem1536/src/dev_kem.rs":
        "8c4a307103bb1338344986e2426c1ae5d8b04a5bcd614a2842b99dec495c0a28",
    "crates/kem1536/src/engine_poly.rs":
        "3de875c98b9dfd2d511d3774d263da24fdcfe03e917a90bbb6bcadd540a175b0",
    "research/reproducibility/c01_sampler/R1_Sampler_Core.ec":
        "e6cd56eefc372de34a65ae4818e59a209c5478e4af6ea9ef5454a5ee01cd1618",
    "research/reproducibility/c01_fo/R1_Seeded_Correction.ec":
        "f1ca3225f9e78f60b2d459c4eb4c111efff50eb8b01308b2d25dbf95c7163d62",
    "research/reproducibility/c01_fo/R1_PKE_Codec_Semantics.ec":
        "ed110ea47fa118b0777cf5cc3073cc5bf42cf306761661d6df50c7fc08408918",
    "research/reproducibility/c01_fo/R1_RingCodec.ec":
        "3dc5634c38f63b502ddece0d4a77eeb7f376d7e82c285aeac364cfcc6cd2c543",
}


def need(condition: bool, message: str) -> None:
    if not condition:
        raise AssertionError(message)


def pinned(relative: str) -> str:
    data = (ROOT / relative).read_bytes()
    need(sha256(data).hexdigest() == PINS[relative],
         f"source changed: {relative}")
    return data.decode("utf-8")


def has(source: str, pattern: str, message: str) -> None:
    need(re.search(pattern, source, flags=re.MULTILINE | re.DOTALL) is not None,
         message)


def rust_reduce_once(x: int, q: int) -> int:
    """The pinned wrapping-u32 expression, restricted to noise inputs."""
    t = (x - q) & 0xFFFFFFFF
    return (t + ((t >> 31) * q)) & 0xFFFF


def main() -> None:
    sources = {relative: pinned(relative) for relative in PINS}
    rust = sources["crates/kem1536/src/dev_kem.rs"]
    poly = sources["crates/kem1536/src/engine_poly.rs"]
    sampler = sources["research/reproducibility/c01_sampler/R1_Sampler_Core.ec"]
    seeded = sources["research/reproducibility/c01_fo/R1_Seeded_Correction.ec"]
    pke = sources["research/reproducibility/c01_fo/R1_PKE_Codec_Semantics.ec"]
    ring = sources["research/reproducibility/c01_fo/R1_RingCodec.ec"]

    has(rust, r'pub const Q: u16 = 7681;.*?pub const RANK: usize = 6;',
        "Rust R1 constants changed")
    has(rust, r'const TAG: &\[u8\] = b"KEM1536-DEV-Q7681-R1\\0";',
        "Rust R1 tag changed")
    has(rust, r'fn xof_into<const L: usize>.*?let mut h = Shake256::default\(\);'
              r'.*?h\.update\(TAG\);.*?h\.update\(label\);'
              r'.*?for p in parts \{\s*h\.update\(p\);\s*\}'
              r'.*?h\.finalize_xof_reset\(\)\.read\(&mut out\[\.\.\]\);',
        "Rust SHAKE256 role framing changed")
    noise = rust.split("fn noise_into(", 1)[1].split("fn pack_into(", 1)[0]
    for fragment in (
        "let mut bytes = Zeroizing::new([0; 192]);",
        'xof_into(b"N\\0", &[seed, &[nonce]], &mut bytes);',
        "out.fill_with(|j| {",
        "let bit = |k: usize| i32::from((bytes[k / 8] >> (k % 8)) & 1);",
        "let a = bit(6 * j) + bit(6 * j + 1) + bit(6 * j + 2);",
        "let b = bit(6 * j + 3) + bit(6 * j + 4) + bit(6 * j + 5);",
        "reduce_once((i32::from(Q) + a - b) as u32)",
    ):
        need(fragment in noise, f"Rust CBD conversion changed: {fragment}")
    has(poly, r'pub\(crate\) fn reduce_once\(x: u32\) -> u16 \{\s*'
              r'let t = x\.wrapping_sub\(u32::from\(Q\)\);\s*'
              r't\.wrapping_add\(\(t >> 31\) \* u32::from\(Q\)\) as u16',
        "Rust one-subtraction reduction changed")
    has(poly, r'pub\(crate\) const N: usize = 256;',
        "Rust polynomial degree changed")
    has(poly, r'pub\(crate\) fn fill_with\(&mut self, mut value: impl FnMut\(usize\) -> u16\)'
              r' \{\s*for i in 0\.\.N \{\s*self\.coefficients\[i\] = value\(i\);',
        "Rust polynomial fill changed")
    has(sampler, r'op q : int = 7681\.', "EasyCrypt modulus changed")
    has(sampler, r'op bit_at .*?=\s*\(W8\.to_uint bytes\.\[k %/ 8\]'
                 r' %/ \(2 \^ \(k %% 8\)\)\) %% 2\.',
        "EasyCrypt byte bit order changed")
    has(sampler, r'op cbd3_coeff .*?=\s*bit_at bytes \(6\*j\)'
                 r' \+ bit_at bytes \(6\*j\+1\) \+ bit_at bytes \(6\*j\+2\)'
                 r'\s*- bit_at bytes \(6\*j\+3\) - bit_at bytes \(6\*j\+4\)'
                 r' - bit_at bytes \(6\*j\+5\)\.',
        "EasyCrypt CBD(3) grouping changed")
    has(sampler, r'op cbd3_canonical .*?=\s*\(q \+ cbd3_coeff bytes j\) %% q\.',
        "EasyCrypt canonical representative changed")
    has(seeded, r'op poly_of_noise_bytes .*?=\s*R1_RingCodec\.of_coefficients'
                r'\s*\(Array256\.init \(fun j =>'
                r' R1_Sampler_Core\.cbd3_canonical b j\)\)\.',
        "EasyCrypt byte-to-ring embedding changed")
    has(ring, r'lemma of_coefficientsE .*?\(of_coefficients a\) i =\s*'
              r'R1_Ring\.R1\.Zp\.inzmod a\.\[i\]\.',
        "EasyCrypt coefficient embedding contract changed")

    # At coefficient j the six bits begin at bit position 6j. Their offset
    # modulo eight is one of 0, 2, 4, 6, so only two local bytes can matter.
    offsets = {6 * j % 8 for j in range(256)}
    need(offsets == {0, 2, 4, 6}, "unexpected CBD bit offsets")
    used = [6 * j + k for j in range(256) for k in range(6)]
    need(sorted(used) == list(range(1536)),
         "CBD coefficients do not partition 192 bytes")
    checked = 0
    for offset in sorted(offsets):
        for low in range(256):
            for high in range(256):
                pair = (low, high)
                bits = [((pair[(offset + k) // 8] >> ((offset + k) % 8)) & 1)
                        for k in range(6)]
                a = bits[0] + bits[1] + bits[2]
                b = bits[3] + bits[4] + bits[5]
                rust_value = rust_reduce_once(7681 + a - b, 7681)
                six_bit_word = ((low | (high << 8)) >> offset) & 63
                ec_signed = ((six_bit_word & 7).bit_count()
                             - ((six_bit_word >> 3) & 7).bit_count())
                ec_value = (7681 + ec_signed) % 7681
                need(rust_value == ec_value,
                     f"CBD conversion mismatch at offset={offset}")
                checked += 1
    need(checked == 4 * 256 * 256, "incomplete local enumeration")

    # The source and formal schedules use the same nonce within a role.
    has(rust, r'fn row_nonce\(row: usize, offset: u8\) -> u8 \{.*?'
              r'offset \+ row as u8', "Rust row nonce changed")
    for fragment in (
        "noise_into(self.0, row_nonce(row, 0), out);",
        "noise_into(self.0, row_nonce(row, RANK as u8), out);",
        "noise_into(self.0, (2 * RANK) as u8, out);",
        "sigma.secret_row_into(i, &mut coefficient);",
        "sigma.error_row_into(i, &mut coefficient);",
        "seed.random_row_into(i, &mut coefficient);",
        "seed.error_row_into(i, &mut coefficient);",
        "seed.scalar_error_into(&mut coefficient);",
    ):
        need(fragment in rust, f"Rust noise schedule changed: {fragment}")
    need(rust.count("noise_into(self.0, row_nonce(row, 0), out);") == 2,
         "Rust zero-offset role call count changed")
    need(rust.count("noise_into(self.0, row_nonce(row, RANK as u8), out);") == 2,
         "Rust rank-offset role call count changed")
    for fragment in (
        "let mut transformed_s: [NttPoly; RANK]",
        "let mut transformed_r: [NttPoly; RANK]",
        "for (i, transformed) in transformed_s.iter_mut().enumerate() {",
        "for (i, transformed) in transformed_r.iter_mut().enumerate() {",
        "for i in 0..RANK {",
    ):
        need(fragment in rust, f"Rust rank-six loop structure changed: {fragment}")
    has(pke, r'op noise_vector .*?=\s*'
             r'R1_PKE_Algebra\.M6\.Vector\.offunv '
             r'\(fun i => noise_poly seed \(base \+ i\)\)\.',
        "EasyCrypt vector nonce schedule changed")
    for fragment in ("noise_vector sigma 0", "noise_vector sigma 6",
                     "noise_vector coins 0", "noise_vector coins 6",
                     "noise_poly coins 12"):
        need(fragment in pke, f"EasyCrypt noise role changed: {fragment}")
    key_nonces = list(range(6)) + list(range(6, 12))
    enc_nonces = list(range(6)) + list(range(6, 12)) + [12]
    need(len(set(key_nonces)) == 12 and len(set(enc_nonces)) == 13,
         "R1 nonce reuse within one seed")

    print("PASS pinned R1 Rust/EasyCrypt noise sources and fixed framing")
    print("PASS all 262,144 local byte cases; universal 192-byte CBD conversion")
    print("PASS exact 12+13 role/nonce schedule for arbitrary seed values")
    print("OPEN SHAKE output law, formal Rust semantics, binary and C01 security")


if __name__ == "__main__":
    main()
