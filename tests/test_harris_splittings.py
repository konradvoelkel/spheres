"""The atlas's integral groups against splittings away from 2: Harris 1961, (1) to (3), and Harris 1962, Theorem 1 for Spin(2m)."""

from __future__ import annotations

import re
from collections import Counter
from collections.abc import Callable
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


AWAY_FROM_2 = {"kind": "inversion", "at": [2]}


@cache
def groups() -> dict[tuple[str, int, int], Group]:
    """The odd parts of the groups shown that are integral or tensored with Z[1/2], keyed (atlas, n, i)."""
    out = {}
    for (atlas, key, _), slot in real_table().items():
        if atlas not in ATLASES or "integral" not in slot["pick"]:
            continue
        c = slot["cands"][slot["pick"]["integral"]]
        loc = c.localization
        if loc and {k: loc[k] for k in AWAY_FROM_2 if k in loc} != AWAY_FROM_2:
            continue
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


def test_su_odd_and_su_even_differ_as_sp() -> None:
    """SU(2m+1)/Sp(m) = SU(2m+2)/Sp(m+1), and both sequences split away from 2 (Harris 1961, (1) and p. 413)."""
    g, seen = groups(), 0
    for m in range(1, 6):
        for i in DEGREES:
            small, big = (
                ("classical_su", 2 * m + 1, i),
                ("classical_su", 2 * m + 2, i),
            )
            sub, sup = ("classical_sp", m, i), ("classical_sp", m + 1, i)
            if all(x in g for x in (small, big, sub, sup)):
                seen += 1
                assert g[small] + g[sup] == g[big] + g[sub], (m, i)
    assert seen >= 124


# (atlas, the sphere S^d under the group with index n, the largest n)
BUNDLES: list[tuple[str, Callable[[int], int], int]] = [
    ("classical_su", lambda n: 2 * n - 1, 12),
    ("classical_so", lambda n: n - 1, 27),
    ("classical_sp", lambda n: 4 * n - 1, 6),
]


def length(g: Group | None, p: int) -> int | None:
    """The exponent of p in the order of a finite group; None for a group not known or not finite."""
    if g is None or (0, 0) in g:
        return None
    return sum(k * m for (q, k), m in g.items() if q == p)


def test_orders_fit_the_exact_sequences_at_odd_primes() -> None:
    """G(n-1) -> G(n) -> S^d, from the top degree down: the possible orders of the images. A group that is not known or not
    finite starts a new run."""
    g, inside = groups(), set()
    for atlas, sphere, top in BUNDLES:
        for n in range(3 if atlas != "classical_sp" else 2, top + 1):
            for p in (3, 5, 7, 11, 13, 17, 19):
                room: set[int] | None = None
                for i in range(36, 1, -1):
                    for key in (
                        (atlas, n - 1, i),
                        (atlas, n, i),
                        ("classical_unstable", sphere(n), i),
                    ):
                        size = length(g.get(key), p)
                        if size is None:
                            room = None
                            continue
                        before = set(range(size + 1)) if room is None else room
                        if room is not None:
                            inside.add(key)
                        room = {size - r for r in before if r <= size}
                        assert room, (atlas, n, i, p)
    concluded = {("classical_su", 5, i) for i in (20, 21, 22)}
    concluded |= {("classical_su", 6, 22), ("classical_sp", 3, 29)}
    for n in (7, 9, 11):
        concluded |= {
            ("classical_su", n, 2 * n + 10),
            ("classical_su", n, 2 * n + 11),
        }
    concluded |= {("classical_so", n, 29) for n in range(7, 15)}
    concluded.add(("classical_so", 11, 28))
    assert concluded <= inside


def test_the_odd_part_of_pi_29_sp3() -> None:
    """A quotient of pi_29(Sp(2)) and onto pi_29(Sp(4)), both Z/9 at odd primes."""
    g = groups()
    nine = Counter({(3, 2): 1})
    assert (
        g["classical_unstable", 11, 29] == g["classical_unstable", 15, 29] == {}
    )
    for n in (2, 3, 4):
        assert g["classical_sp", n, 29] == nine
