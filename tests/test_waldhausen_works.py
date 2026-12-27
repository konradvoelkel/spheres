"""The homotopy of the smooth Whitehead spectrum of a point, as the essay `matrices-over-the-sphere` tabulates it."""

import re
from pathlib import Path

ESSAY = (
    Path(__file__).parents[1] / "web/content/essays/matrices-over-the-sphere.md"
)


def odd_order(p: int, degree: int) -> int:
    """Rognes 2003, Theorem 4.7: the p-adic valuation of the torsion for the regular primes 3 and 5."""
    q = 2 * p - 2
    v = [p * q - 1, (p + 1) * q - 2, 2 * p * q - 3, (2 * p + 1) * q - 4].count(
        degree
    )
    n, odd = divmod(degree, 2)
    if odd:
        hits = [p * p - p - 1 + m for m in range(1, p - 2)] + [
            2 * p * p - 2 * p - 2 + m for m in range(1, p - 2)
        ]
        return v + (n in hits)
    if n < 1:
        return v
    v += (n - 1) // (p - 1) + (n - 1) // (p * (p - 1)) - n // p - n // (p * p)
    v += n in [p * p - 2 + m * p for m in range(1, p - 2)]
    v -= n >= p - 1 + (p - 2) * p and (n - p + 1) % p == 0
    return v


def test_formula_gives_the_printed_example_at_3() -> None:
    """Rognes 2003, Example 4.8 (a), p. 174."""
    printed = {**dict.fromkeys((11, 16, 18, 20, 21, 22), 1), 24: 2, 14: 3}
    assert {d: odd_order(3, d) for d in range(25) if odd_order(3, d)} == printed


def test_formula_at_5_in_the_range_of_the_table() -> None:
    assert [d for d in range(27) if odd_order(5, d)] == [18, 26]


def table() -> dict[int, tuple[str, str]]:
    rows = re.findall(
        r"^\| (\d+) \| \$(.*?)\$ \| (.*?) \|$",
        ESSAY.read_text(encoding="utf-8"),
        re.M,
    )
    return {int(n): (stem, extra.strip("$")) for n, stem, extra in rows}


def valuation(group: str, p: int) -> int:
    total = 0
    for base, power in re.findall(r"\\mathbb\{Z\}/(\d+)(?:\)\^(\d))?", group):
        k, v = int(base), 0
        while k % p == 0:
            k, v = k // p, v + 1
        total += v * int(power or 1)
    return total


def test_odd_parts_of_the_table() -> None:
    rows = table()
    assert sorted(rows) == list(range(19))
    for n, (_, extra) in rows.items():
        for p in (3, 5):
            assert valuation(extra, p) == odd_order(p, n), (n, p)
        for p in (7, 11):
            assert valuation(extra, p) == 0


def test_rank() -> None:
    """Rank 1 in the degrees 5, 9, 13, 17, as for K(Z)."""
    free = [
        n
        for n, (_, extra) in table().items()
        if re.search(r"\\mathbb\{Z\}(?!/)", extra)
    ]
    assert free == [5, 9, 13, 17]


def test_two_parts_of_the_table() -> None:
    """Rognes 2002, Theorem 5.8, p. 915: orders of the 2-primary torsion."""
    printed = {
        3: 1,
        7: 1,
        9: 1,
        10: 5,
        11: 1,
        12: 2,
        14: 2,
        15: 2,
        16: 4,
        17: 2,
        18: 8,
    }
    assert {
        n: valuation(e, 2) for n, (_, e) in table().items() if valuation(e, 2)
    } == printed
