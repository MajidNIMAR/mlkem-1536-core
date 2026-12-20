"""Independent exact-arithmetic replay for the abstract CBD(3) tail.

This checks finite atomic moment evaluations and the run-004 rational
certificate. It does not establish that the R1 game has this abstract law.
"""

from collections import Counter
from fractions import Fraction
import json
from pathlib import Path


PROJECT = Path(__file__).resolve().parents[3]
CERT = PROJECT / "results/j2/run-004/correctness-certificate.json"
Z = Fraction(13, 10)
NPRODUCTS = 2 * 256 * 6
THRESHOLD = 1800
NCOEFF = 256


def fail_if(condition: bool, message: str) -> None:
    if condition:
        raise AssertionError(message)


def exact_fraction(field: dict[str, str]) -> Fraction:
    return Fraction(int(field["numerator_hex"], 16),
                    int(field["denominator_hex"], 16))


def cbd_from_bits(word: int) -> int:
    return sum((word >> bit) & 1 for bit in range(3)) - sum(
        (word >> bit) & 1 for bit in range(3, 6)
    )


def moment_from_counts(counts: Counter[int], denominator: int,
                       z: Fraction) -> Fraction:
    return sum((Fraction(count, denominator) * z**value
                for value, count in counts.items()), Fraction(0))


def main() -> None:
    cert = json.loads(CERT.read_text(encoding="utf-8"))
    fail_if(cert["parameters"] != {"q": 7681, "n": 256, "k": 6,
                                   "eta1": 3, "eta2": 3, "dv": 5},
            "parameter contract changed")
    fail_if(cert["tilt_z"] != "13/10", "tilt changed")
    fail_if(cert["one_sided_tail_threshold"] != THRESHOLD,
            "tail threshold changed")
    fail_if(cert["common_safe_radius"] != THRESHOLD - 1,
            "safe radius changed")

    marginal = Counter(cbd_from_bits(word) for word in range(64))
    fail_if([marginal[value] for value in range(-3, 4)] !=
            [1, 6, 15, 20, 15, 6, 1], "CBD marginal differs")
    fail_if(sum(marginal.values()) != 64, "CBD total differs")
    product = Counter()
    for left, left_count in marginal.items():
        for right, right_count in marginal.items():
            product[left * right] += left_count * right_count
    fail_if(sum(product.values()) != 64**2, "product total differs")

    m_cbd = moment_from_counts(marginal, 64, Z)
    m_cbd_inverse = moment_from_counts(marginal, 64, 1 / Z)
    m_product = moment_from_counts(product, 64**2, Z)
    m_product_inverse = moment_from_counts(product, 64**2, 1 / Z)
    fail_if(m_cbd != m_cbd_inverse, "CBD inverse moment differs")
    fail_if(m_product != m_product_inverse, "product inverse moment differs")
    fail_if(m_cbd != exact_fraction(cert["mgf_e2"]),
            "CBD moment disagrees with run-004")
    fail_if(m_product != exact_fraction(cert["mgf_product"]),
            "product moment disagrees with run-004")

    cap = m_product**NPRODUCTS * m_cbd
    delta = 2 * NCOEFF * cap / Z**THRESHOLD
    fail_if(delta != exact_fraction(cert["message_upper"]),
            "rational tail differs from run-004")
    fail_if(not delta < Fraction(1, 2**310),
            "tail is not strictly below 2^-310")
    # This is the exact numerical premise of abstract_tail_from_atom_moments.
    fail_if(2 * NCOEFF * cap != delta * Z**THRESHOLD,
            "formal theorem numeric premise does not match")

    # Mutating a single mass must break at least one pinned atomic moment.
    changed = marginal.copy()
    changed[0] += 1
    fail_if(moment_from_counts(changed, 64, Z) == m_cbd,
            "negative control did not detect a CBD mass mutation")

    print("PASS independent finite CBD and product moments at z and 1/z")
    print("PASS exact run-004 rational equality and delta < 2^-310")
    print("PASS numeric premise of formal abstract-tail theorem")


if __name__ == "__main__":
    main()
