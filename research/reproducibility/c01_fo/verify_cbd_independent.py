"""Exact finite control of the independent ideal CBD law used by R1.

This verifies the distributional input contract and the rational run-004
calculation.  It does not prove a probability bound for an EasyCrypt PKE
execution or for the fixed SHAKE implementation.
"""

from collections import Counter
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import re


ROOT = Path(__file__).resolve().parents[3]
PINS = {
    "research/reproducibility/c01_fo/R1_Seeded_Correction.ec":
        "f1ca3225f9e78f60b2d459c4eb4c111efff50eb8b01308b2d25dbf95c7163d62",
    "research/reproducibility/c01_sampler/R1_Sampler_Core.ec":
        "e6cd56eefc372de34a65ae4818e59a209c5478e4af6ea9ef5454a5ee01cd1618",
    "research/reproducibility/c01_fo/R1_PKE_Codec_Semantics.ec":
        "ed110ea47fa118b0777cf5cc3073cc5bf42cf306761661d6df50c7fc08408918",
    "research/reproducibility/c01_fo/R1_PKE_Algebra.ec":
        "2ee7358f54f46964bb31e0e5ae674c830d9c4244cddedaa6027fd2d555bbb433",
    "research/reproducibility/c01_fo/R1_Noise_Only_Deterministic.ec":
        "ad7732457d84bf7f8d46b0e8ac04721d4de425fb57898df6557cfe4375dd06cd",
    "research/reproducibility/c01_fo/R1_Ring.ec":
        "81f79789c5cd38a2169553aeffb206c38a4b8cb384c3e7eb77804def5194f847",
    "research/reproducibility/c01_fo/R1_RingCodec.ec":
        "3dc5634c38f63b502ddece0d4a77eeb7f376d7e82c285aeac364cfcc6cd2c543",
    "research/reproducibility/c01_fo/R1_VectorCodec.ec":
        "6bed4c647344e9225962e0c85289fd1674d4c6ee7a147bc5bd199f3b10d1d37d",
    "research/reproducibility/c01_fo/R1_PolyCompression.ec":
        "27162f4eaeb7766f22c352924fd96f2e9cdf756549d6ca945f08391b0bf82583",
    "research/reproducibility/c01_fo/R1_MessageCodec.ec":
        "dec91c15bf993c80f6f88f19529220eb18398e2d8457be56c51949834d4cdac3",
    "results/j2/run-004/correctness-certificate.json":
        "52b005bd7575b56326730f44ccaeae689e5552c1068f4df201d97e0d16969e06",
}


def require(ok: bool, message: str) -> None:
    if not ok:
        raise AssertionError(message)


def has(pattern: str, source: str) -> bool:
    return re.search(pattern, source, flags=re.MULTILINE | re.DOTALL) is not None


def cbd3(word: int) -> int:
    return sum((word >> i) & 1 for i in range(3)) - sum(
        (word >> i) & 1 for i in range(3, 6)
    )


def main() -> None:
    for relative, expected in PINS.items():
        actual = hashlib.sha256((ROOT / relative).read_bytes()).hexdigest()
        require(actual == expected, f"pinned input changed: {relative}")

    model = (ROOT / next(iter(PINS))).read_text(encoding="utf-8")
    sampler = (ROOT / "research/reproducibility/c01_sampler/"
               "R1_Sampler_Core.ec").read_text(
                   encoding="utf-8"
               )
    pke = (ROOT / "research/reproducibility/c01_fo/"
           "R1_PKE_Codec_Semantics.ec").read_text(encoding="utf-8")
    ring_codec = (ROOT / "research/reproducibility/c01_fo/"
                  "R1_RingCodec.ec").read_text(encoding="utf-8")

    require(has(r"op dbytes192 .*?=\s*dmap \(dlist W8\.dword 192\) "
                r"\(Array192\.of_list witness\)", model),
            "ideal 192-byte source changed")
    require(has(r"op poly_of_noise_bytes .*?=\s*R1_RingCodec\.of_coefficients"
                r"\s*\(Array256\.init \(fun j => "
                r"R1_Sampler_Core\.cbd3_canonical b j\)\)", model),
            "CBD conversion changed")
    require(has(r"op dnoise_poly .*?=\s*dmap dbytes192 poly_of_noise_bytes", model),
            "polynomial law changed")
    require(has(r"op dnoise_vector .*?=\s*dmap \(dlist dnoise_poly 6\)", model),
            "six-polynomial product changed")
    require(has(r"op bit_at .*?=\s*\(W8\.to_uint bytes\.\[k %/ 8\] "
                r"%/ \(2 \^ \(k %% 8\)\)\) %% 2", sampler),
            "bit order changed")
    require(has(r"op cbd3_coeff .*?=\s*bit_at bytes \(6\*j\) "
                r"\+ bit_at bytes \(6\*j\+1\) \+ bit_at bytes \(6\*j\+2\)"
                r"\s*- bit_at bytes \(6\*j\+3\) - bit_at bytes \(6\*j\+4\)"
                r" - bit_at bytes \(6\*j\+5\)", sampler),
            "CBD bit grouping changed")
    require(has(r"op cbd3_canonical .*?=\s*\(q \+ cbd3_coeff bytes j\) %% q", sampler),
            "canonical CBD conversion changed")
    require(has(r"lemma of_coefficientsE .*?\"_\.\[_\]\" "
                r"\(of_coefficients a\) i =\s*R1_Ring\.R1\.Zp\.inzmod a\.\[i\]",
                ring_codec), "ring coefficient embedding changed")

    independent = model.split("module IndependentCorr = {", 1)[1].split("module SeededCorr = {", 1)[0]
    for name in ("s", "e", "r", "e1"):
        require(len(re.findall(rf"\b{name} <\$ dnoise_vector;", independent)) == 1,
                f"independent vector draw changed: {name}")
    require(len(re.findall(r"\be2 <\$ dnoise_poly;", independent)) == 1,
            "independent e2 draw changed")
    require("if " not in independent, "conditional draw in independent game")
    for name in ("rho", "sigma", "coins", "m"):
        require(len(re.findall(rf"\b{name} <\$ d32;", independent)) == 1,
                f"uniform seed/message draw changed: {name}")
    for expression in ("noise_vector sigma 0", "noise_vector sigma 6",
                       "noise_vector coins 0", "noise_vector coins 6",
                       "noise_poly coins 12"):
        require(expression in pke, f"R1 nonce schedule changed: {expression}")

    # 256 disjoint six-bit blocks are a bijective partition of 192 x 8 bits.
    blocks = [tuple(6 * j + b for b in range(6)) for j in range(256)]
    flat = [index for block in blocks for index in block]
    require(len(flat) == 1536 and sorted(flat) == list(range(1536)),
            "CBD six-bit blocks do not partition 192 bytes")
    require(all((k // 8, k % 8) != (j // 8, j % 8)
                for k, j in zip(flat[:-1], flat[1:])),
            "bit address collision")

    # Every byte is uniform on all 256 bit patterns.  Check every subset of
    # positions, including the subsets that straddle adjacent CBD blocks.
    for mask in range(256):
        positions = [bit for bit in range(8) if mask & (1 << bit)]
        patterns = Counter(tuple((byte >> bit) & 1 for bit in positions)
                           for byte in range(256))
        require(len(patterns) == 1 << len(positions) and
                set(patterns.values()) == {1 << (8 - len(positions))},
                "uniform-byte bit independence failed")

    counts = Counter(cbd3(word) for word in range(64))
    require([counts[i] for i in range(-3, 4)] == [1, 6, 15, 20, 15, 6, 1],
            "CBD(3) distribution changed")
    require(sum(counts.values()) == 64, "CBD(3) mass mismatch")
    product_counts = Counter(a * b for a in range(-3, 4)
                             for b in range(-3, 4)
                             for _ in range(counts[a] * counts[b]))
    require(all(product_counts[value] == product_counts[-value]
                for value in product_counts),
            "CBD product is not sign-symmetric")
    require(all(counts[value] == counts[-value] for value in counts),
            "CBD marginal is not sign-symmetric")
    ring = (ROOT / "research/reproducibility/c01_fo/R1_Ring.ec").read_text(
        encoding="utf-8"
    )
    pke_algebra = (ROOT / "research/reproducibility/c01_fo/"
                   "R1_PKE_Algebra.ec").read_text(encoding="utf-8")
    noise_identity = (ROOT / "research/reproducibility/c01_fo/"
                      "R1_Noise_Only_Deterministic.ec").read_text(
                          encoding="utf-8"
                      )
    require(has(r"op Zp\.p <- 7681,\s*op PolyReduce\.n <- 256", ring),
            "quotient-ring parameters changed")
    require(has(r"op dot \(x y : vector\) : poly = M6\.Vector\.dotp x y",
                pke_algebra), "PKE dot product changed")
    require(has(r"op encrypt_v .*?\(dot t r\) e2\) m", pke_algebra),
            "PKE ciphertext expression changed")
    require(has(r"op noise_eta .*?dot e r\) e2\)\s*"
                r"\(R1_Ring\.neg \(R1_PKE_Algebra\.dot s e1\)\)",
                noise_identity), "proved noise identity changed")

    # For each output coefficient j in the negacyclic ring, every one of
    # the 3,072 product terms has its own pair of independent CBD inputs.
    # Signs introduced by X^256=-1 and by subtraction preserve the law
    # because the CBD product distribution is symmetric.
    for j in range(256):
        used = set()
        terms = 0
        for row in range(6):
            for k in range(256):
                partner = (j - k) % 256
                for left, right in (("e", "r"), ("s", "e1")):
                    a = (left, row, k)
                    b = (right, row, partner)
                    require(a not in used and b not in used,
                            f"reused CBD input in coefficient {j}")
                    used.add(a)
                    used.add(b)
                    terms += 1
                require(k + partner in (j, j + 256),
                        "unexpected negacyclic wrap")
        require(terms == 3072 and len(used) == 6144,
                f"wrong product population for coefficient {j}")
        require(("e2", 0, j) not in used, "scalar noise overlaps product")
    require(all((7681 + cbd3(word)) % 7681 in
                ({0, 1, 2, 3} | {7681 - i for i in range(1, 4)})
                for word in range(64)), "canonical CBD support changed")
    require(all(((7681 + cbd3(word)) % 7681 if cbd3(word) >= 0
                 else (7681 + cbd3(word)) % 7681 - 7681) == cbd3(word)
                for word in range(64)), "signed CBD recovery changed")

    cert = json.loads((ROOT / "results/j2/run-004/correctness-certificate.json")
                      .read_text(encoding="utf-8"))
    require(cert["parameters"] == {"q": 7681, "n": 256, "k": 6,
                                   "eta1": 3, "eta2": 3, "dv": 5},
            "certificate parameters changed")
    z = Fraction(13, 10)
    mgf_e2 = sum((count * z**value for value, count in counts.items()), Fraction(0)) / 64
    mgf_product = sum((ca * cb * z**(a * b)
                       for a, ca in counts.items() for b, cb in counts.items()),
                      Fraction(0)) / 4096
    mgf_product_negative = sum((ca * cb * z**(-a * b)
                                for a, ca in counts.items()
                                for b, cb in counts.items()),
                               Fraction(0)) / 4096
    require(mgf_product_negative == mgf_product,
            "signed negacyclic product changes the MGF")
    for key, actual in (("mgf_e2", mgf_e2), ("mgf_product", mgf_product)):
        recorded = cert[key]
        require(actual == Fraction(int(recorded["numerator_hex"], 16),
                                   int(recorded["denominator_hex"], 16)),
                f"{key} does not match exact enumeration")
    delta = 2 * 256 * mgf_product**3072 * mgf_e2 / z**1800
    recorded = cert["message_upper"]
    require(delta == Fraction(int(recorded["numerator_hex"], 16),
                              int(recorded["denominator_hex"], 16)),
            "run-004 rational envelope differs")
    require(delta < Fraction(1, 1 << 310), "run-004 upper bound failed")

    print("PASS ideal CBD law: 192 bytes -> 256 disjoint CBD(3) coefficients")
    print("PASS independent R1 noise schedule: 24 vector rows + one e2 polynomial")
    print("PASS negacyclic pairing: 3,072 disjoint products per output coefficient")
    print("PASS exact run-004 MGF and rational certificate comparison")


if __name__ == "__main__":
    main()
