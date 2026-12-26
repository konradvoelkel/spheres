"""Generators of the unstable groups at the odd primes 3 to 19 (`unstable_elements_*_primary_*`), against the atlas's values,
Toda's splitting on even spheres and the stable stems (SPEC §13.53)."""

from __future__ import annotations

import math
import re
from collections import defaultdict
from pathlib import Path
from typing import Any

import pytest
from atlas.checks_elements import combination
from atlas.loader import load_plain

ROOT = Path(__file__).resolve().parent.parent
LAST = {3: 92, 5: 42, 7: 42, 11: 42, 13: 42, 17: 42, 19: 42}
# read in Ravenel's Table A3.4, as the table of the stable stems 62 to 92 leaves these two out
STABLE_85_86 = {
    85: [("\\alpha_1\\beta_{6/3}", 3), ("\\beta_1x_{75}", 3)],
    86: [("\\beta_{6/2}", 3)],
}
Groups = dict[tuple[int, int, int], dict[str, dict[str, Any]]]
# the stems of the stable classes in Toda's names P(Q^m(x)) and P(\\bar Q^m(x))
STEMS = {
    "\\alpha_1": 3,
    "\\beta_1": 10,
    "\\alpha_1\\beta_1": 13,
    "\\beta_1^2": 20,
    "\\beta_2": 26,
    "\\alpha_1\\beta_1^2": 23,
    "\\alpha_1\\beta_2": 29,
    "\\beta_1^3": 30,
    "\\beta_1\\beta_2": 36,
    "\\varepsilon'": 37,
    "\\varepsilon_1": 38,
    "\\alpha_2": 7,
    "\\alpha_1\\beta_1\\beta_2": 39,
    "\\beta_1^4": 40,
    "\\varepsilon_2": 42,
    "\\varphi": 45,
    "\\alpha_1\\varepsilon_2": 45,
    "\\beta_1^2\\beta_2": 46,
    "\\beta_1\\varepsilon'": 47,
    "\\alpha_1\\beta_1^2\\beta_2": 49,
    "\\beta_1^5": 50,
    "\\beta_2^2": 52,
    "\\alpha_1\\beta_2^2": 55,
    "\\beta_1^3\\beta_2": 56,
    "\\beta_1^2\\varepsilon'": 57,
    "\\alpha_1\\beta_1^3\\beta_2": 59,
    "\\beta_1\\beta_2^2": 62,
    "\\alpha_1\\beta_1\\beta_2^2": 65,
    "\\lambda": 68,
    "\\beta_1^2\\beta_2^2": 72,
    "\\mu": 75,
    "\\alpha_1\\beta_1^2\\beta_2^2": 75,
}
CLASS = r"(\\bar )?Q\^\{(\d+)\}\(((?:[^()])+)\)"


@pytest.fixture(scope="module")
def data() -> dict[str, Any]:
    d: dict[str, Any] = load_plain(ROOT / "data" / "atlas.yaml")
    return d


@pytest.fixture(scope="module")
def groups(data: dict[str, Any]) -> Groups:
    out: Groups = defaultdict(dict)
    for t in data["element_tables"]:
        if t["atlas"] != "classical_unstable" or not t.get("localization"):
            continue
        for e in t["elements"]:
            n = e["target"]["n"]
            g = out[t["localization"]["at"], n, e["source"]["i"] - n]
            assert e["name"] not in g, e
            g[e["name"]] = e
    assert {p for p, _, _ in out} == set(LAST)
    return out


@pytest.fixture(scope="module")
def left_out(data: dict[str, Any]) -> set[tuple[int, int, int]]:
    """The groups that the tables of generators say they do not list, as (p, n, k)."""
    return {
        (t["localization"]["at"], n, row["k"])
        for t in data["element_tables"]
        for row in t.get("left_out") or []
        for n in row["n"]
    }


def orders(g: dict[str, dict[str, Any]]) -> list[int]:
    return sorted(
        0 if e["order"] == "infinite" else e["order"] for e in g.values()
    )


def at(p: int, plain: str) -> list[int]:
    """The p-primary part of a value; 0 stands for the integers."""
    out: list[int] = []
    for part in plain.replace("⊕", "+").split("+"):
        if part.strip() == "0":
            continue
        m = re.fullmatch(r"\(?Z(?:/(\d+))?\)?(?:\^(\d+))?", part.strip())
        assert m, plain
        o, q = int(m[1] or 0), 1
        while o and o % (q * p) == 0:
            q *= p
        if o == 0 or q > 1:
            out += [q if o else 0] * int(m[2] or 1)
    return sorted(out)


@pytest.mark.parametrize(
    ("p", "cells"),
    [(3, 1461), (5, 300), (7, 300), (11, 300), (13, 300), (17, 300), (19, 300)],
)
def test_orders_are_the_values(
    data: dict[str, Any],
    groups: Groups,
    left_out: set[tuple[int, int, int]],
    p: int,
    cells: int,
) -> None:
    """Every concrete value of the atlas, integral or completed at p; an infinite summand alone is not listed from 5 on."""
    seen = set()
    for t in data["tables"]:
        loc = t.get("localization")
        if t["atlas"] != "classical_unstable" or (
            loc != {"kind": "completion", "at": p}
            if loc
            else (t.get("base") or {}).get("id") != "integral"
        ):
            continue
        for c in t.get("cells") or []:
            if (
                not c.get("value")
                or "n" not in c["target"]
                or "i" not in c["source"]
            ):
                continue
            n = c["target"]["n"]
            k = c["source"]["i"] - n
            if not (1 <= k <= LAST[p] and 2 <= n <= k + 2):
                continue
            if (p, n, k) in left_out or c["value"]["plain"] == "?":
                assert (p, n, k) in left_out and (p, n, k) not in groups
                continue
            want = at(p, c["value"]["plain"])
            got = orders(groups.get((p, n, k), {}))
            if p > 3 and want == [0]:
                want = []
            assert got == want, (p, n, k)
            seen.add((n, k))
    assert len(seen) >= cells, len(seen)


def test_suspensions(
    groups: Groups, left_out: set[tuple[int, int, int]]
) -> None:
    """On an even sphere the suspensions from the odd sphere below split off, and the Whitehead products die; a multiple
    respects the orders; the double suspension is onto the stable group from the first sphere on where the orders allow it."""
    for p in LAST:
        names = {
            x: e for q, g in groups.items() if q[0] == p for x, e in g.items()
        }
        for (q, n, k), g in groups.items():
            if q != p:
                continue
            for x, e in g.items():
                if "suspends_to" not in e:
                    assert n == k + 2 or (p, n + 1, k) in left_out, x
                    continue
                for c, up in combination(e["suspends_to"], names):
                    assert up in groups[p, n + 1, k], x
                    assert e["order"] * c % names[up]["order"] == 0, x
                    if n % 2:
                        assert (c, names[up]["order"]) == (1, e["order"]), x
                if n % 2:
                    assert e["suspends_to"] != "0", x  # E is injective there
                if "[" in x:
                    assert e["suspends_to"] == "0", x


def test_even_spheres(
    groups: Groups, left_out: set[tuple[int, int, int]]
) -> None:
    """pi_i(S^2m) is pi_{i-1}(S^{2m-1}) plus pi_i(S^{4m-1}), the second by the Whitehead product."""
    for p, last in LAST.items():
        for k in range(1, last + 1):
            for m in range(1, k // 2 + 2):
                if (p, 2 * m, k) in left_out:
                    continue
                here = groups.get((p, 2 * m, k), {})
                below = groups.get((p, 2 * m - 1, k), {}) if m > 1 else {}
                k1 = k - 2 * m + 1
                n1 = min(4 * m - 1, k1 + 2 if k1 % 2 else k1 + 1)
                other = orders(groups.get((p, n1, k1), {})) if k1 > 0 else []
                if k1 == 0 and here:
                    other = [0]
                assert orders(here) == sorted(orders(below) + other), (p, m, k)


def test_names_with_p_have_their_degree(
    groups: Groups, left_out: set[tuple[int, int, int]]
) -> None:
    """P is defined on Q_2^{2m-1}, where Q^m(x) has degree 6m-3+|x| and its partner one more, and E^2 P = 0."""
    seen = 0
    for (_, n, k), g in groups.items():
        for x, e in g.items():
            if m := re.fullmatch(rf"P\({CLASS}\)", x):
                bar, i, xi = m[1], int(m[2]), m[3]
                assert n == 2 * i - 1, x
                assert n + k == 6 * i - (2 if bar else 3) + STEMS[xi], x
                if (3, n + 1, k) not in left_out:
                    up = groups[3, n + 1, k][e["suspends_to"]]
                    assert up["suspends_to"] == "0", x
                seen += 1
    assert seen >= 130


def test_classes_in_the_notes_have_their_degree(groups: Groups) -> None:
    """Where a note gives the Hopf invariant of an element, or the class it comes from under P, the degrees fit; and
    every generator of the stems 46 to 79 that is not of the unstable alpha family starts and ends as in Toda's diagrams."""
    hopf = images = 0
    for (p, n, k), g in groups.items():
        for x, e in g.items():
            note = e.get("note") or ""
            for m in re.finditer(rf"\$H\((.+?)\)={CLASS}\$", note):
                assert (p, m[1]) == (3, x), x
                i, bar = int(m[3]), bool(m[2])
                assert n == 2 * i + 1, x
                assert n + k - 3 == 6 * i - 3 + bar + STEMS[m[4]], x
                hopf += 1
            if "double suspension of" in note:
                continue
            for m in re.finditer(rf"P\({CLASS}\)", note):
                i, bar = int(m[2]), bool(m[1])
                assert n == 2 * i - 1, x
                assert n + k == 6 * i - 3 + bar + STEMS[m[3]], x
                images += 1
    assert hopf >= 55
    assert images >= 10


def test_stable_groups(data: dict[str, Any], groups: Groups) -> None:
    """What is left on the first stable sphere, against the stable stems, at the primes that have tables of unstable elements."""
    stable = defaultdict(list)
    for t in data["element_tables"]:
        if t["atlas"] == "classical_stable":
            for e in t["elements"]:
                if (
                    e.get("basis")
                    and e["order"] != "infinite"
                    and (p := next((q for q in LAST if e["order"] % q == 0), 0))
                ):
                    stable[p, e["source"]["k"]].append((e["name"], e["order"]))
    renamed = {(75, "\\mu"): "x_{75}"}  # Toda's name; our mu lies in stem 9
    for k, gens in STABLE_85_86.items():
        assert (3, k) not in stable
        stable[3, k] = gens
    top = max(k for _, k in stable)
    for p in LAST:
        for k in range(1, min(LAST[p], top) + 1):
            got = [
                (
                    renamed.get((k, y := re.sub(r"\(\d+\)", "", x)), y),
                    e["order"],
                )
                for x, e in groups.get((p, k + 2, k), {}).items()
                if "[" not in x
            ]
            assert sorted(got) == sorted(stable[p, k]), (p, k)


def test_stable_range_after_the_stem_79(
    groups: Groups, left_out: set[tuple[int, int, int]]
) -> None:
    """From stem 80 on the table has the groups that Toda's (2.1.7) makes stable, k < 2(p-1)m - 2 on S^{2m-1}, and those of
    the even spheres one above; it leaves out all the others. On odd spheres the generators are then the stable ones."""
    for k in range(80, LAST[3] + 1):
        for n in range(2, k + 3):
            m = (n + 1) // 2 if n % 2 else n // 2
            assert (k < 4 * m - 2) == ((3, n, k) not in left_out), (n, k)
            if n % 2 and (3, n, k) not in left_out:
                top = groups.get((3, k + 2, k), {})
                assert {
                    x.replace(f"({n})", ""): e["order"]
                    for x, e in groups.get((3, n, k), {}).items()
                } == {
                    x.replace(f"({k + 2})", ""): e["order"]
                    for x, e in top.items()
                    if "[" not in x
                }, (n, k)


def test_orders_in_the_sequences_of_toda(groups: Groups) -> None:
    """The counts behind the 3-primary groups of S^5 and S^7 in the stems 76, 77 and 79: the double suspension with the
    invariants Q_2^3 and Q_2^5, and Toda's Theorem 2.4, which goes from S^7 and S^5 to S^3 without them."""

    def size(n: int, k: int) -> int:
        out = 1
        for q in orders(groups.get((3, n, k), {})):
            out *= q
        return out

    def torsion(n: int, k: int) -> int:
        """The number of elements x with 3x = 0."""
        return int(3 ** len(groups.get((3, n, k), {})))

    names = {
        x: e for (p, *_), g in groups.items() if p == 3 for x, e in g.items()
    }

    def image(n: int, k: int) -> int:
        """The order of the image of E^2 from S^n; it sends basis elements to 0 or to multiples of different ones."""
        out, seen = 1, set()
        for e in groups.get((3, n, k), {}).values():
            c, up = combination(e["suspends_to"], names)[0]
            two = groups[3, n + 1, k][up]["suspends_to"]
            if two == "0":
                continue
            c2, top = combination(two, names)[0]
            assert top not in seen
            seen.add(top)
            order = groups[3, n + 2, k][top]["order"]
            out *= order // math.gcd(order, c * c2)
        return out

    def invariants(m: int, k: int) -> int:
        """The order of pi_{2m-1+k}(Q_2^{2m-1}) where Delta: S^{6m+1} -> S^{6m-1} is 0 on the first group and has the
        3-torsion as kernel on the second, as E^2 is an isomorphism there (Toda, Theorem 2.2 and Lemma 2.1)."""
        low, high = 6 * m - 1, 6 * m + 1
        a, b = k - 4 * m + 2, k - 4 * m + 1
        assert image(low, b) == size(low, b) == size(high, b)
        assert size(high, a) == torsion(high, a)  # so 3 = E^2 Delta is 0
        assert image(low, a) == size(low, a)
        return size(low, a) * torsion(high, b)

    # exactness on S^3, S^5 and S^7 in stem 79: the kernel of E^2 from below, the image of H from above
    for n, k in [(5, 79), (7, 79)]:
        hopf = size(n, k) // image(n - 2, k)
        assert hopf * size(n - 2, k - 1) // image(n - 2, k - 1) == invariants(
            (n - 1) // 2, k - 1
        )
    assert size(5, 79) // image(5, 79) == invariants(3, 79) == 3
    # S^5 and S^7 in stem 76: P is 0 on the invariants of stem 75, as E^2 is injective there
    assert image(3, 75) == size(3, 75) and image(5, 75) == size(5, 75)
    assert size(5, 76) // image(3, 76) == size(7, 76) // image(5, 76) == 9
    # Theorem 2.4: S^3 in stem 79 from the cokernel of Delta in stem 76 and its kernel in stem 75
    assert image(5, 75) == size(7, 75)
    cokernel = size(3, 79) // torsion(7, 75)
    assert cokernel == 3
    # the image of Delta is then the kernel of E^2, so 3 = E^2 Delta is 0 on S^7
    assert size(5, 76) // cokernel == size(5, 76) // image(5, 76)
    assert size(7, 76) == torsion(7, 76)
