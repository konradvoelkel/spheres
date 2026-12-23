"""The Adams-Novikov E_2 terms at the odd primes (`data/ext/adams-novikov-P.json`, SPEC §13.47) against closed formulas, themselves and the
stable stems of the atlas. Nothing here uses the program that computed them."""

from __future__ import annotations

import json
import re
from collections import Counter, defaultdict
from functools import cache
from pathlib import Path
from typing import Any

import pytest
from conftest import real_bundle

EXT = Path(__file__).resolve().parent.parent / "data" / "ext"
PRIMES = (3, 5, 7, 11, 13, 17, 19, 23)
every = pytest.mark.parametrize("p", PRIMES)
P, ALPHA, BETA = 4, 5, 6


@cache
def data(p: int) -> dict[str, Any]:
    table: dict[str, Any] = json.loads(
        (EXT / f"adams-novikov-{p}.json").read_text()
    )
    return table


def times(p: int, column: int, x: dict[int, int]) -> dict[int, int]:
    out: Counter[int] = Counter()
    for i, c in x.items():
        for k, d in data(p)["rows"][i][column]:
            out[k] += c * d
    return dict(out)


def order(p: int, i: int) -> int:
    """The exponent of the order of the element of row i: how often p can be applied."""
    n, x = 0, {i: 1}
    while x := {k: c for k, c in x.items() if c % p**3}:
        n, x = n + 1, times(p, P, x)
    return n


def zero(p: int, x: dict[int, int]) -> bool:
    """Whether x is 0; right where every row's element is a multiple of a generator of its own summand."""
    return all(c % p ** order(p, k) == 0 for k, c in x.items())


@every
def test_degrees(p: int) -> None:
    d = data(p)
    q, top, rows = d["q"], d["tmax"], d["rows"]
    assert q == 2 * p - 2 and rows == sorted(rows, key=lambda r: r[:3])
    for s, t, f, _, *products in rows:
        assert s >= 2 and t <= top and f >= s
        for (ds, dt), terms in zip(
            ((0, 0), (1, 1), (2, p)), products, strict=True
        ):
            for k, c in terms:
                assert rows[k][:2] == [s + ds, t + dt] and rows[k][2] >= f + (
                    ds or 1
                )
                assert c % p ** order(p, k)
    # a class outside the table, t > tmax, has s <= largest s + 2
    assert d["complete_to_stem"] == q * (top + 1) - max(r[0] for r in rows) - 3


@every
def test_groups_have_as_many_classes_as_their_length(p: int) -> None:
    length = Counter((r[0], r[1]) for r in data(p)["rows"])
    groups = {(s, t): e for s, t, e in data(p)["groups"]}
    assert length == {k: sum(e) for k, e in groups.items()}
    # the kernel of p has one dimension for each cyclic summand
    generators: dict[tuple[int, int], set[int]] = defaultdict(set)
    for i, r in enumerate(data(p)["rows"]):
        generators[r[0], r[1]].add(i)
    for r in data(p)["rows"]:
        if len(r[P]) == 1 and r[P][0][1] % p:
            generators[r[0], r[1]].discard(r[P][0][0])
    assert {k: len(v) for k, v in generators.items()} == {
        k: len(e) for k, e in groups.items()
    }


@every
def test_line_2(p: int) -> None:
    """Miller-Ravenel-Wilson, Theorem 2.6: beta_{s p^n / j, i+1} of order p^(i+1) under the three conditions."""
    top = data(p)["tmax"]

    def a(n: int) -> int:
        return 1 if n == 0 else p**n + p ** (n - 1) - 1

    want: dict[int, list[int]] = defaultdict(list)
    for m in range(1, 2 * top // p + 1):
        n, s = 0, m
        while s % p == 0:
            n, s = n + 1, s // p
        for i in range(n + 1):
            for j in range(p**i, a(n - i) + 1, p**i):
                if (s == 1 and j > p**n) or (
                    i < n and j % p ** (i + 1) == 0 and j <= a(n - i - 1)
                ):
                    continue
                if m * (p + 1) - j <= top:
                    want[m * (p + 1) - j].append(i + 1)
    have = {t: sorted(e) for s, t, e in data(p)["groups"] if s == 2}
    assert have == {t: sorted(e) for t, e in want.items()}


@every
def test_products(p: int) -> None:
    """alpha_1^2 = 0, and alpha_1 beta_1 = beta_1 alpha_1 on every class."""
    rows = data(p)["rows"]
    top = data(p)["tmax"]
    for i, r in enumerate(rows):
        if r[1] + 2 <= top:
            assert zero(p, times(p, ALPHA, times(p, ALPHA, {i: 1})))
        if r[1] + p + 1 <= top:
            one, two = (
                times(p, ALPHA, times(p, BETA, {i: 1})),
                times(p, BETA, times(p, ALPHA, {i: 1})),
            )
            assert zero(
                p,
                {
                    k: one.get(k, 0) - two.get(k, 0)
                    for k in one.keys() | two.keys()
                },
            )


@every
def test_names(p: int) -> None:
    """A name says the degree, and no two classes share one."""
    named = [r for r in data(p)["rows"] if r[3]]
    assert len({r[3] for r in named}) == len(named)
    for s, t, _, name, *_ in named:
        m = re.fullmatch(r"(a1 )?(?:b1\^(\d+) )?b (\d+) (\d+) (\d+)", name)
        assert m
        a, n = bool(m[1]), int(m[2] or 0)
        assert (s, t) == (
            2 + a + 2 * n,
            int(m[3]) * (p + 1) - int(m[4]) + a + n * p,
        )


@every
def test_stems(p: int) -> None:
    """The lengths per stem are those of the rows, and the differentials take away as much from a stem as they hit below."""
    d = data(p)
    length = Counter(d["q"] * r[1] - r[0] for r in d["rows"])
    assert d["stems_to"] <= d["complete_to_stem"]
    assert {n: e2 for n, e2, _ in d["stems"]} == {
        n: k for n, k in length.items() if n <= d["stems_to"]
    }
    assert all(0 <= left <= e2 for _, e2, left in d["stems"])
    for r, source, target, _ in d["differentials"]:
        assert r % d["q"] == 1 and source == target + 1


def length_at(p: int, latex: str) -> int:
    n = 0
    for o, power in re.findall(r"\\mathbb\{Z\}/(\d+)(?:\)\^\{?(\d+))?", latex):
        x = int(o)
        while x % p == 0:
            x, n = x // p, n + int(power or 1)
    return n


@pytest.mark.parametrize(("p", "most"), [(3, 1), (5, 0)])
def test_atlas_values(p: int, most: int) -> None:
    """The p-part of every integral stable stem of the atlas: the image of J and what is left here. At 3 stem 107 differs."""
    d = data(p)
    left = {n: x for n, _, x in d["stems"]}
    compared, different = 0, []
    for page in next(
        a for a in real_bundle()["atlases"] if a["id"] == "classical_stable"
    )["pages"]:
        for cell in page["cells"]:
            k = cell["source"].get("k")
            if not isinstance(k, int) or not 0 < k <= d["stems_to"]:
                continue
            # a value for the whole group or for its p-primary part
            texts = {
                c["latex"]
                for c in cell["cands"]
                if (c["localization"] or {"at": p}).get("at") == p
                and "?" not in c["latex"]
            }
            if not texts:
                continue
            lengths = {length_at(p, x) for x in texts}
            assert len(lengths) == 1, (k, texts)
            n = lengths.pop()
            mine = left.get(k, 0)
            if (k + 1) % d["q"] == 0:
                t = (k + 1) // d["q"]
                mine += 1
                while t % p == 0:
                    t, mine = t // p, mine + 1
            compared += 1
            if mine != n:
                different.append(k)
    assert compared >= 100
    assert len(different) <= most and set(different) <= {107}
