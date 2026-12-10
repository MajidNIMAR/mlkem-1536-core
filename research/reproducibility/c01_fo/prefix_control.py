"""Deterministic control of the first qHC+1 base-256 indices.

This checks a concrete Python generator against itertools.product. The
EasyCrypt theorem, not this script, connects index_run to explicit32.
"""

from itertools import product

CAP_QHC = 131_074
PREFIX = CAP_QHC + 1
WIDTH = 32


def direct_index(i: int) -> bytes:
    assert 0 <= i < 1 << (8 * WIDTH)
    return i.to_bytes(WIDTH, "big")


def recurrence(i: int) -> bytes:
    acc = bytearray()
    for remaining in range(WIDTH, 0, -1):
        power = 256 ** (remaining - 1)
        digit, i = divmod(i, power)
        assert 0 <= digit < 256
        acc.append(digit)
    assert i == 0
    return bytes(acc)


def first_free_bitset(queried: set[int]) -> int:
    assert len(queried) <= CAP_QHC
    bits = bytearray((PREFIX + 7) // 8)
    for i in queried:
        if 0 <= i < PREFIX:
            bits[i >> 3] |= 1 << (i & 7)
    for i in range(PREFIX):
        if not (bits[i >> 3] >> (i & 7)) & 1:
            return i
    raise AssertionError("pigeonhole bound violated")


for i, item in zip(range(PREFIX), product(range(256), repeat=WIDTH)):
    expected = bytes(item)
    assert direct_index(i) == expected
    assert recurrence(i) == expected

cases = (
    set(),
    set(range(1, PREFIX)),
    set(range(CAP_QHC)),
    set(range(0, PREFIX, 2)),
    {0, 1, 2, PREFIX + 10, 1 << 200},
)
for queried in cases:
    assert len(queried) <= CAP_QHC
    i = first_free_bitset(queried)
    assert i == next(j for j in range(PREFIX) if j not in queried)
    assert direct_index(i) == recurrence(i)

print(f"PASS {PREFIX} ordered indices, {len(cases)} first-free controls")
print(f"prefix bytes={PREFIX * WIDTH}; bitset bytes={(PREFIX + 7) // 8}")
