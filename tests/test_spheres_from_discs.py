"""The essay on exotic spheres from families of discs: its two tables against our stems, and the bounds of Mathew."""

import re
from collections import Counter

import pytest
from conftest import real_table
from test_sullivan_tables import ESSAYS, bp, image_of_j, prime_powers

TEXT = (ESSAYS / "spheres-from-discs.md").read_text(encoding="utf-8")


def stems() -> dict[int, str]:
    out = {}
    for (atlas, key, _), slot in real_table().items():
        if atlas == "classical_stable" and "integral" in slot["pick"]:
            k = dict(key[key.index("|") + 1 :])["k"]
            out[k] = str(slot["cands"][slot["pick"]["integral"]].plain)
    return out


STEMS = stems()


def stem(i: int) -> Counter[int]:
    """The finite part of the i-th stable stem as cyclic groups of prime power order."""
    out: Counter[int] = Counter()
    for m, k in re.findall(r"Z/(\d+)\)?(?:\^(\d+))?", STEMS[i]):
        for q, c in prime_powers(int(m)).items():
            out[q] += c * int(k or 1)
    return out


def row(label: str, table: str) -> list[str]:
    line = next(x for x in table.splitlines() if x.startswith(f"| {label} |"))
    return [x.strip() for x in line.strip("|").split("|")][1:]


def latex(cell: str) -> Counter[int]:
    out: Counter[int] = Counter()
    for q, k in re.findall(r"\\mathbb\{Z\}/(\d+)\)?(?:\^(\d+))?", cell):
        out[int(q)] += int(k or 1)
    return out


def order(c: Counter[int]) -> int:
    n = 1
    for q, k in c.items():
        n *= int(q) ** int(k)
    return n


def test_what_two_points_distinguish() -> None:
    dims = [int(x) for x in row("dimension", TEXT)]
    spheres = [int(x) for x in row("spheres", TEXT)]
    kinds = [int(x) for x in row("kinds that two points distinguish", TEXT)]
    for d, all_, seen in zip(dims, spheres, kinds, strict=True):
        assert d % 4 != 1
        kervaire = 2 if d in (6, 14) else 1
        assert seen * kervaire == order(stem(d)) // order(image_of_j(d))
        assert all_ == seen * bp(d)


def test_abelian_quotients() -> None:
    ns = [int(x.strip("$")) for x in row("$n$", TEXT)]
    coker = [latex(x) for x in row(r"$\pi^s_{2n+1}/\operatorname{im}J$", TEXT)]
    small = [latex(x) for x in row("the small group", TEXT)]
    total = [latex(x) for x in row("abelian quotient", TEXT)]
    assert ns == [3, 4, 5, 6, 7, 9]
    for n, c, s, t in zip(ns, coker, small, total, strict=True):
        assert c == stem(2 * n + 1) - image_of_j(2 * n + 1)
        assert s == Counter(
            {2: 2} if n % 2 == 0 else {} if n in (3, 7) else {4: 1}
        )
        assert t == c + s


@pytest.mark.parametrize("p", [2, 3, 5])
def test_bounds_of_mathew(p: int) -> None:
    for i in range(1, max(STEMS) + 1):
        if i not in STEMS:
            continue
        exponent = (
            (i + 1) // 2 + 3 if p == 2 else -(-(i + 3) // (2 * p - 2)) + 1
        )
        for q in stem(i):
            if q % p == 0:
                assert p**exponent % q == 0
