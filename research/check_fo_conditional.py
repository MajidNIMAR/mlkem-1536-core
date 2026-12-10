"""Check only the arithmetic of the conditional classical FO bound for R1.

This program does not validate any cryptographic premise or the Rust engine.
"""

from fractions import Fraction


def main() -> None:
    q_g = 1 << 16
    q_d_pre = 1 << 16
    q = 6 * q_g + 10
    assert q == 393226

    # delta_004 is strictly below 2^-310 in its independent-noise game.
    known_residual = (
        Fraction(2 * (q + 1), 1 << 310)
        + Fraction(4 * (2 * q_g + 2) + 2 * q_d_pre, 1 << 256)
    )
    assert known_residual < Fraction(1, 1 << 130)

    # The three stated, still unproved advantage gates each contribute
    # strictly less than 2^-130, leaving the known residual as the fourth.
    assert 3 * Fraction(1, 1 << 130) + known_residual < Fraction(1, 1 << 128)
    print("PASS: conditional FO arithmetic; no R1 security level established")


if __name__ == "__main__":
    main()
