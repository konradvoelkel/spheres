"""The atlas's integral groups against splittings away from 2: Harris 1961, (1) to (3), and Harris 1962, Theorem 1 for Spin(2m)."""

from __future__ import annotations

import re
from collections import Counter
from functools import cache

from conftest import real_table

type Group = Counter[tuple[int, int]]  # (0, 0): a summand Z; (p, k): Z/p^k

ATLASES = {"classical_so", "classical_sp", "classical_su", "classical_unstable"}


def odd(plain: str) -> Group | None:
    """The odd part of a group written in plain text, None if it is not a sum of cyclic groups."""
    out: Group = Counter()
    for term in [] if plain == "0" else plain.split(" + "):
        m = re.fullmatch(r"\(?Z(?:/(\d+))?\)?(?:\^(\d+))?", term)
        if m is None:
            return None
        n, times = int(m[1] or 0), int(m[2] or 1)
        if n == 0:
            out[0, 0] += times
        p = 2
        while n > 1:
            k = 0
            while n % p == 0:
                n, k = n // p, k + 1
            if k and p > 2:
                out[p, k] += times
            p += 1
    return out


@cache
def groups() -> dict[tuple[str, int, int], Group]:
    """The odd parts of the integral groups shown, keyed (atlas, n, i)."""
    out = {}
    for (atlas, key, _), slot in real_table().items():
        if atlas not in ATLASES or "integral" not in slot["pick"]:
            continue
        c = slot["cands"][slot["pick"]["integral"]]
        g = odd(c.plain) if c.status == "proved" else None
        if g is not None:
            (_, n), _, (_, i) = key
            out[atlas, n, i] = g
    return out


def compare(
    pairs: list[tuple[tuple[str, int, int], list[tuple[str, int, int]]]],
) -> int:
    """Compare a group with a sum of groups wherever the atlas has all of them; the number of comparisons."""
    g, wrong, seen = groups(), {}, 0
    for whole, parts in pairs:
        if whole in g and all(x in g for x in parts):
            seen += 1
            total: Group = sum((g[x] for x in parts), Counter())
            if g[whole] != total:
                wrong[whole] = (dict(g[whole]), dict(total))
    assert not wrong
    return seen


DEGREES = range(2, 40)


def test_so_odd_is_sp() -> None:
    n = compare(
        [
            (("classical_so", 2 * m + 1, i), [("classical_sp", m, i)])
            for m in range(1, 14)
            for i in DEGREES
        ]
    )
    assert n > 100


def test_so_even_is_so_odd_and_a_sphere() -> None:
    n = compare(
        [
            (
                ("classical_so", 2 * m, i),
                [
                    ("classical_so", 2 * m - 1, i),
                    ("classical_unstable", 2 * m - 1, i),
                ],
            )
            for m in range(2, 14)
            for i in DEGREES
        ]
    )
    assert n > 100


def test_su3_is_two_spheres() -> None:
    """SU(3)/SO(3) is S^5 up to 2-primary groups; this found the Z/3 missing in Furukawa's degree 27."""
    n = compare(
        [
            (
                ("classical_su", 3, i),
                [("classical_unstable", 3, i), ("classical_unstable", 5, i)],
            )
            for i in DEGREES
        ]
    )
    assert n >= 20


def test_su4_is_sp2_and_a_sphere() -> None:
    """SU(4)/Sp(2) is S^5."""
    n = compare(
        [
            (
                ("classical_su", 4, i),
                [("classical_sp", 2, i), ("classical_unstable", 5, i)],
            )
            for i in DEGREES
        ]
    )
    assert n >= 20
