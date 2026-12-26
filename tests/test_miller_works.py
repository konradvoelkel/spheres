"""What the essays take from the works of Haynes Miller, against our own tables (research/miller-ideas.md)."""

from __future__ import annotations

import collections
import csv
import gzip
import json
import re
from math import prod
from pathlib import Path

ROOT = Path(__file__).parents[1]
ESSAYS = ROOT / "web/content/essays"
PRIMES = (3, 5, 7, 11, 13, 17, 19, 23)


def test_ext_over_c_after_inverting_h1() -> None:
    """Andrews-Miller 2017, Corollary 9.2.2: in filtration >= s/2 + 1 the table has the monomials of the ring, stems 1 to 134."""
    last = 134  # the table is complete to stem + filtration 269, so every class with f <= s is there
    table: collections.Counter[tuple[int, int, int]] = collections.Counter()
    with gzip.open(ROOT / "data/ext/motivic-c-large.csv.gz", "rt") as lines:
        for r in csv.DictReader(lines):
            table[int(r["stem"]), int(r["filtration"]), int(r["weight"])] += 1
    gens = [(8, 4, 4)] + [(2 ** (n + 1) - 2, 1, 2**n - 1) for n in range(2, 8)]
    mono = collections.Counter({(0, 0, 0): 1})
    for a, b, w in gens:
        for (s, f, x), c in sorted(mono.items()):
            for k in range(1, (last - s) // a + 1):
                mono[s + k * a, f + k * b, x + k * w] += c
    ring: collections.Counter[tuple[int, int, int]] = collections.Counter()
    for (s, f, w), c in mono.items():
        for k in range(last - s + 1):
            ring[s + k, f + k, w + k] += c

    def differ(offset: int) -> list[tuple[int, int, int]]:
        return sorted(
            k
            for k in set(table) | set(ring)
            if 1 <= k[0] <= last
            and k[1] <= k[0]
            and 2 * k[1] >= k[0] + offset
            and table[k] != ring[k]
        )

    assert differ(2) == []
    assert differ(1)[0] == (3, 2, 2)  # h0 h2


def edge(p: int, s: int) -> int:
    """T(s) / q of Miller 1981, Theorem 8.10."""
    return p * (s // 2) + s % 2


def test_the_odd_vanishing_line() -> None:
    for p in PRIMES:
        d = json.loads((ROOT / f"data/ext/adams-novikov-{p}.json").read_text())
        first: dict[int, int] = {}
        for s, t, _ in d["groups"]:
            first[s] = min(t, first.get(s, t))
        assert min(first) == 2
        # attained on every line on which the table reaches the edge, and never passed
        for s in range(2, max(first) + 1):
            if edge(p, s) <= d["tmax"]:
                assert first[s] == edge(p, s), (p, s)
        assert all(t >= edge(p, s) for s, t in first.items())


def test_the_edge_in_the_essay() -> None:
    text = (ESSAYS / "odd-primes.md").read_text()
    for p in (3, 5, 7):
        row = re.search(rf"\| first stem, \$p={p}\$ \|(.*)\|", text)
        assert row is not None
        assert [int(x) for x in row[1].split("|")] == [
            edge(p, s) * (2 * p - 2) - s for s in range(1, 8)
        ]


def test_the_root_invariant_at_least_doubles_the_stem() -> None:
    text = (ESSAYS / "the-root-invariant.md").read_text()
    rows = re.findall(
        r"^\| \$[^|]*\$ \| (\d+) \| \$[^|]*\$ \| (\d+) \|", text, re.M
    )
    assert len(rows) >= 16
    assert all(int(b) >= 2 * int(a) for a, b in rows)


def rho(n: int) -> int:
    v = (n & -n).bit_length() - 1
    b, c = divmod(v, 4)
    return 8 * b + (1 << c)


def test_vector_fields_in_the_essay() -> None:
    text = (ESSAYS / "from-unstable-to-stable.md").read_text()
    rows = re.findall(
        r"^\| (\d+) \| (\d+) on \$S\^\{?(\d+)\}?\$ \|.* on \$S\^\{?(\d+)\}?\$ \| \$(.*?)\$ \|$",
        text,
        re.M,
    )
    assert [int(r[0]) for r in rows] == [6, 10, 12, 14]
    for n, fields, sphere, low, hopf in rows:
        assert int(sphere) == int(n) - 1
        assert int(fields) == rho(int(n)) - 1
        assert int(low) == int(n) - rho(int(n))
        assert hopf == {1: r"\eta", 3: r"\nu"}[rho(int(n)) - 1]
    assert [rho(n) for n in (1, 2, 4, 8, 16, 32)] == [1, 2, 4, 8, 9, 10]
    # Ravenel 2003, p. 31, writes the same number by cases
    for j in range(12):
        assert rho(2**j) == 2 * j + {0: 1, 1: 0, 2: 0, 3: 2}[j % 4]


def test_groups_with_degrees_12_and_24() -> None:
    """Dwyer-Miller-Wilkerson 1992, Theorem 1.8: G(m,q,2) has the degrees m and 2m/q; those with 12 and 24."""
    found = [
        (m, q)
        for m in range(1, 100)
        for q in range(1, m + 1)
        if m % q == 0 and sorted((m, 2 * m // q)) == [12, 24]
    ]
    assert found == [(12, 1), (24, 4)]
    assert all(2 * m * m // q == prod((12, 24)) for m, q in found)
    assert 37 % 12 == 1 and 37 % 48 not in (
        1,
        25,
        13,
        17,
    )  # the printed count is zero at 37
