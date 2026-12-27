"""Generators of pi_i of SU(3), SU(4) and Sp(n), n = 2 to 5, at the prime 2 (Mimura and Toda 1964, two papers) against the exact
sequence of the bundle over S^5, S^5 x S^7 or S^(4n-1), with the boundary maps of the papers, and against the groups of the atlas."""

from __future__ import annotations

import re
from itertools import product
from math import gcd, prod
from pathlib import Path
from typing import Any

import pytest
from atlas.loader import load_plain

ROOT = Path(__file__).resolve().parent.parent
Vector = dict[str, int]

# Proposition 3.2 (pp. 226-227): the elements whose boundary is not 0. "mod": known up to this element.
DELTA_5 = r"""
\eta_5 = \eta_3^2
\eta_5^2 = 2\nu'
\nu_5 = \nu'\eta_6
\nu_5\eta_8 = \nu'\eta_6^2
\varepsilon_5 = \eta_3\varepsilon_4
\mu_5 = \eta_3\mu_4
\eta_5\varepsilon_6 = 2\varepsilon'
\nu_5\sigma_8 = \varepsilon_3\nu_{11}+\nu'\varepsilon_6
\eta_5\mu_6 = 2\mu'
\zeta_5 = \nu'\mu_6 mod \nu'\eta_6\varepsilon_7
\nu_5\varepsilon_8 = \nu'\eta_6\varepsilon_7
\nu_5\mu_8 = \nu'\eta_6\mu_7
\nu_5\sigma_8\nu_{15} = \varepsilon_3\nu_{11}^2
\bar\varepsilon_5 = \eta_3\bar\varepsilon_4
\mu_5\sigma_{14} = \eta_3\mu_4\sigma_{13}
\eta_5\bar\varepsilon_6 = 2\bar\varepsilon'
\nu_5\kappa_8 = \nu'\bar\varepsilon_6
\bar\mu_5 = \eta_3\bar\mu_4
\eta_5\mu_6\sigma_{15} = 2\mu'\sigma_{14}
\zeta_5\sigma_{16} = \nu'\mu_6\sigma_{15}
\eta_5\bar\mu_6 = 2\bar\mu'
\bar\zeta_5 = \nu'\bar\mu_6 mod \nu'\eta_6\mu_7\sigma_{16}
\nu_5\mu_8\sigma_{17} = \nu'\eta_6\mu_7\sigma_{16}
"""
DELTA_7 = r"""
\eta_7 = \nu'\eta_6
\eta_7^2 = \nu'\eta_6^2
\sigma' = 2\varepsilon'
\bar\nu_7 = \varepsilon_3\nu_{11}
\varepsilon_7 = \nu'\varepsilon_6
\mu_7 = \nu'\mu_6
\eta_7\varepsilon_8 = \nu'\eta_6\varepsilon_7
\eta_7\mu_8 = \nu'\eta_6\mu_7
\bar\nu_7\nu_{15} = \varepsilon_3\nu_{11}^2
\kappa_7 = \bar\varepsilon'
\bar\varepsilon_7 = \nu'\bar\varepsilon_6
\mu_7\sigma_{16} = \nu'\mu_6\sigma_{15}
\bar\mu_7 = \nu'\bar\mu_6
\eta_7\mu_8\sigma_{17} = \nu'\eta_6\mu_7\sigma_{16}
"""
# The stable groups of S^7 that the table of the sphere does not repeat.
STABLE_7 = {8: {r"\eta_7": 2}, 9: {r"\eta_7^2": 2}, 10: {r"\nu_7": 8}}
# Composites that have another name in the basis: powers, and relations of Toda 1962 and of (6.2).
SAME = {
    r"\nu_5^2\nu_{11}": r"\nu_5^3",
    r"\nu_5^2\nu_{11}^2": r"\nu_5^4",
    r"\nu_7\nu_{10}": r"\nu_7^2",
    r"\nu_7\nu_{10}^2": r"\nu_7^3",
    r"\sigma'\eta_{14}\eta_{15}": r"\sigma'\eta_{14}^2",
    r"\sigma'''\sigma_{12}": r"\nu_5\zeta_8",
    r"\eta_7\eta_8": r"\eta_7^2",
    r"\eta_7\sigma_8": r"\sigma'\eta_{14}+\bar\nu_7+\varepsilon_7",
    r"\eta_7\sigma_8\nu_{15}": r"\bar\nu_7\nu_{15}",
}


# The boundary maps of Sp(n) -> Sp(n+1) -> S^(4n+3), n = 2, 3, 4, on the generators of the sphere: "degree: element (order) = value".
# Homotopy groups of symplectic groups, (4.1), (4.2), (4.4), (4.5), Lemmas 3.1 to 3.5 and 5.3 with their proofs. Marked *: from Oguchi 1964,
# Table III, or from the composite with a relation of Toda 1962.
# [\eta_7\bar\varepsilon_8] in degree 23 of Sp(2) is our name; the paper writes [\sigma'\bar\nu_{14}]\eta_{22}.
DELTA_SP = {
    2: r"""
11: \iota_{11} (0) = [\nu_7]
12: \eta_{11} (2) = i_*\varepsilon_3
13: \eta_{11}^2 (2) = i_*\eta_3\varepsilon_4
14: \nu_{11} (8) = [\nu_7]\nu_{10}
17: \nu_{11}^2 (2) = [\nu_7]\nu_{10}^2
18: \sigma_{11} (16) = [\nu_7]\sigma_{10}
19: \bar\nu_{11} (2) = i_*\bar\varepsilon_3 *
19: \varepsilon_{11} (2) = i_*\bar\varepsilon_3 *
20: \nu_{11}^3 (2) = i_*\eta_3\bar\varepsilon_4 *
20: \mu_{11} (2) = i_*\mu_3\sigma_{12} *
20: \eta_{11}\varepsilon_{12} (2) = i_*\eta_3\bar\varepsilon_4 *
21: \sigma_{11}\nu_{18} (2) = [\nu_7]\sigma_{10}\nu_{17}
21: \eta_{11}\mu_{12} (2) = i_*\eta_3\mu_4\sigma_{13}
22: \zeta_{11} (8) = 4[\sigma'\sigma_{14}]
23: \theta' (2) = [\sigma'\bar\nu_{14}]
24: \theta'\eta_{23} (2) = [\eta_7\bar\varepsilon_8]
24: \sigma_{11}\nu_{18}^2 (2) = [\eta_7\bar\varepsilon_8]
""",
    3: r"""
15: \iota_{15} (0) = [4\nu_{11}]
16: \eta_{15} (2) = i_*[\sigma'\eta_{14}]
17: \eta_{15}^2 (2) = i_*[\sigma'\eta_{14}]\eta_{15}
18: \nu_{15} (8) =
21: \nu_{15}^2 (2) =
22: \sigma_{15} (16) = i_*[\sigma'\sigma_{14}]
23: \bar\nu_{15} (2) =
23: \varepsilon_{15} (2) = i_*[\sigma'\varepsilon_{14}]
24: \nu_{15}^3 (2) =
24: \mu_{15} (2) = i_*[\sigma'\mu_{14}]
24: \eta_{15}\varepsilon_{16} (2) = i_*[\sigma'\eta_{14}]\varepsilon_{15}
""",
    4: r"""
19: \iota_{19} (0) = [\nu_{15}]
20: \eta_{19} (2) = i_*[\eta_{11}\sigma_{12}]
21: \eta_{19}^2 (2) = i_*[\eta_{11}\sigma_{12}]\eta_{19}
22: \nu_{19} (8) = [\nu_{15}]\nu_{18}
25: \nu_{19}^2 (2) = [\nu_{15}]\nu_{18}^2
""",
}
# Composites under these projections that have another name above.
SAME_SP = {
    r"\eta_{11}\sigma_{12}": r"\bar\nu_{11}+\varepsilon_{11}",
    r"\eta_{11}\sigma_{12}\eta_{19}": r"\nu_{11}^3+\eta_{11}\varepsilon_{12}",
    r"\nu_{15}\nu_{18}": r"\nu_{15}^2",
    r"\nu_{15}\nu_{18}^2": r"\nu_{15}^3",
    r"\bar\nu_{15}\eta_{23}": r"\nu_{15}^3",
}


def vector(text: str) -> Vector:
    out: Vector = {}
    for term in text.split("+"):
        if m := re.fullmatch(r"(\d*)(\D.*)", term):
            out[m[2]] = out.get(m[2], 0) + int(m[1] or 1)
    return out


def table(text: str) -> dict[str, tuple[Vector, str]]:
    out = {}
    for line in text.strip().splitlines():
        a, b = line.split(" = ")
        value, _, modulo = b.partition(" mod ")
        out[a] = (vector(value), modulo)
    return out


DELTA = {5: table(DELTA_5), 7: table(DELTA_7)}
BUNDLES = {
    ("classical_su", 3): (5,),
    ("classical_su", 4): (5, 7),
    ("classical_sp", 2): (7,),
}


@pytest.fixture(scope="module")
def data() -> dict[str, Any]:
    d: dict[str, Any] = load_plain(ROOT / "data" / "atlas.yaml")
    return d


@pytest.fixture(scope="module")
def spheres(data: dict[str, Any]) -> dict[tuple[int, int], dict[str, int]]:
    out: dict[tuple[int, int], dict[str, int]] = {}
    for t in data["element_tables"]:
        if t["id"].startswith("unstable_elements_stem"):
            for e in t["elements"]:
                if e["order"] != "infinite":
                    cell = (e["target"]["n"], e["source"]["i"])
                    out.setdefault(cell, {})[e["name"]] = e["order"]
    return out | {(7, i): g for i, g in STABLE_7.items()}


@pytest.fixture(scope="module")
def rows(data: dict[str, Any]) -> dict[tuple[str, int, int], dict[str, Any]]:
    out: dict[tuple[str, int, int], dict[str, Any]] = {}
    for t in data["element_tables"]:
        if t["atlas"] in ("classical_su", "classical_sp"):
            for e in t["elements"]:
                key = (t["atlas"], e["target"]["n"], e["source"]["i"])
                out.setdefault(key, {})[e["name"]] = e["order"]
    return out


def sp_boundary(n: int) -> dict[int, dict[str, tuple[int, Vector]]]:
    """By degree of the sphere S^(4n+3): element, order (0 for infinite), value of the boundary."""
    out: dict[int, dict[str, tuple[int, Vector]]] = {}
    for line in DELTA_SP[n].strip().splitlines():
        m = re.fullmatch(r"(\d+): (.*) \((\d+)\) =(.*)", line)
        assert m, line
        value = m[4].removesuffix("*").strip()
        out.setdefault(int(m[1]), {})[m[2]] = (
            int(m[3]),
            vector(value) if value else {},
        )
    return out


def span(
    gens: list[tuple[int, ...]], orders: list[int]
) -> set[tuple[int, ...]]:
    """The subgroup of a sum of cyclic groups that these elements generate."""
    seen = {(0,) * len(orders)}
    todo = list(seen)
    while todo:
        x = todo.pop()
        for g in gens:
            y = tuple((a + b) % o for a, b, o in zip(x, g, orders, strict=True))
            if y not in seen:
                seen.add(y)
                todo.append(y)
    return seen


def coordinates(v: Vector, group: dict[str, int]) -> tuple[int, ...]:
    assert set(v) <= set(group), (v, group)
    return tuple(v.get(name, 0) % o for name, o in group.items())


def base_group(
    spheres: dict[tuple[int, int], dict[str, int]],
    base: tuple[int, ...],
    i: int,
) -> dict[str, int]:
    return {x: o for n in base for x, o in spheres.get((n, i), {}).items()}


def boundary(
    base: tuple[int, ...], x: dict[str, int], y: dict[str, int], modulo: bool
) -> list[tuple[int, ...]]:
    """The images of the generators x of the base in the group y of S^3; with the undecided summand if `modulo`."""
    images = []
    for name in x:
        n = 5 if name in DELTA[5] or r"_5" in name else 7
        value, extra = DELTA[n].get(name, ({}, ""))
        if modulo and extra:
            value = {**value, extra: value.get(extra, 0) + 1}
        images.append(coordinates(value, y))
    return images


def projection(name: str) -> Vector:
    """What the bundle map does to a generator: 0 on i_*, and alpha beta on [alpha] beta."""
    if name.startswith("i_*"):
        return {}
    m = re.fullmatch(r"\[(.*)\](.*)", name)
    assert m, name
    out: Vector = {}
    for part in m[1].split(r"\oplus"):
        d = re.fullmatch(r"(\d*)(.*)", part)
        assert d
        word = d[2] + m[2]
        word = re.sub(r"\\iota_[57](?=.)", "", word)
        for x, c in vector(SAME.get(word, word)).items():
            out[x] = out.get(x, 0) + c * int(d[1] or 1)
    return out


@pytest.mark.parametrize("modulo", [False, True])
@pytest.mark.parametrize("group", BUNDLES)
def test_the_exact_sequence(
    group: tuple[str, int],
    modulo: bool,
    rows: dict[tuple[str, int, int], dict[str, Any]],
    spheres: dict[tuple[int, int], dict[str, int]],
) -> None:
    """Degrees 8 to 23: i_* of the listed elements generates the cokernel's part, the projections generate the kernel exactly, and
    the order is the product."""
    base = BUNDLES[group]
    for i in range(8, 24):
        gens = rows.get((*group, i), {})
        s3, above, here, below = (
            spheres.get((3, i), {}),
            base_group(spheres, base, i + 1),
            base_group(spheres, base, i),
            spheres.get((3, i - 1), {}),
        )
        image = span(boundary(base, above, s3, modulo), list(s3.values()))
        cokernel = prod(s3.values()) // len(image)
        d = boundary(base, here, below, modulo)
        kernel = {
            x
            for x in product(*(range(o) for o in here.values()))
            if all(
                sum(c * v[j] for c, v in zip(x, d, strict=True)) % o == 0
                for j, o in enumerate(below.values())
            )
        }
        projected = span(
            [coordinates(projection(g), here) for g in gens],
            list(here.values()),
        )
        if modulo:  # then the names with zeta_5 mean zeta_5 plus nu_5 eps_8
            assert len(projected) == len(kernel), (group, i)
        else:
            assert projected == kernel, (group, i)
        assert prod(gens.values()) == cokernel * len(kernel), (group, i)
        # the listed i_* are elements of S^3 that the boundary map does not hit
        for g in gens:
            if g.startswith("i_*"):
                assert coordinates(vector(g[3:]), s3) not in image, (
                    group,
                    i,
                    g,
                )


def test_the_boundary_uses_the_generators_of_the_spheres(
    spheres: dict[tuple[int, int], dict[str, int]],
) -> None:
    """Where a table of a sphere has the group, it has these elements with these orders."""
    seen = 0
    for n in DELTA_SP:
        for i, group in sp_boundary(n).items():
            if have := spheres.get((4 * n + 3, i)):
                assert have == {x: o for x, (o, _) in group.items()}, (n, i)
                seen += 1
    assert seen >= 4


@pytest.mark.parametrize("n", DELTA_SP)
def test_the_exact_sequence_of_sp(
    n: int, rows: dict[tuple[str, int, int], dict[str, Any]]
) -> None:
    """Sp(n) -> Sp(n+1) -> S^(4n+3), from the first unstable degree to 23, and 24 for Sp(5): the projections of the listed elements
    generate the kernel of the boundary, those that come from Sp(n) are not hit by it, and the order is the product."""
    delta, seen = sp_boundary(n), 0
    for i in range(4 * n + 4, 25 if n == 4 else 24):
        gens = rows.get(("classical_sp", n + 1, i), {})
        if "infinite" in gens.values():
            continue
        below, under = (
            rows.get(("classical_sp", n, j), {}) for j in (i, i - 1)
        )
        assert "infinite" not in below.values()
        above, here = delta.get(i + 1, {}), delta.get(i, {})
        image = span(
            [coordinates(v, below) for _, v in above.values()],
            list(below.values()),
        )
        d = [coordinates(v, under) for _, v in here.values()]
        kernel = {
            x
            for x in product(*(range(o) for o, _ in here.values()))
            if all(
                sum(c * v[j] for c, v in zip(x, d, strict=True)) % o == 0
                for j, o in enumerate(under.values())
            )
        }
        group = {x: o for x, (o, _) in here.items()}
        projected = set()
        for g in gens:
            if g.startswith("i_*"):
                inner = g if g in below else g.removeprefix("i_*")
                if inner == r"[\sigma'\eta_{14}]\varepsilon_{15}":
                    # another name in the table of Sp(2); (12.4) of Toda
                    inner = r"[E\zeta']"
                assert coordinates({inner: 1}, below) not in image, (n, i, g)
                continue
            m = re.fullmatch(r"\[(\d*)(.*)\](.*)", g)
            assert m, g
            word = SAME_SP.get(m[2] + m[3], m[2] + m[3])
            v = {x: c * int(m[1] or 1) for x, c in vector(word).items()}
            projected.add(coordinates(v, group))
        assert span(list(projected), list(group.values())) == kernel, (n, i)
        cokernel = prod(below.values()) // len(image)
        assert prod(gens.values()) == cokernel * len(kernel), (n + 1, i)
        seen += 1
    assert seen >= 5


def test_orders_are_the_values(
    data: dict[str, Any], rows: dict[tuple[str, int, int], dict[str, Any]]
) -> None:
    """The orders against the 2-part of each group of the tables on p. 217 and p. 252."""
    seen = 0
    for t in data["tables"]:
        if t["id"] not in (
            "mimura_toda_1964_su",
            "mimura_toda_1964_sp",
            "mimura_toda_1964_sp_3_4",
        ):
            continue
        for c in t["cells"]:
            key = (t["atlas"], c["target"]["n"], c["source"]["i"])
            want = []
            for term in c["value"]["plain"].split(" + "):
                m = re.fullmatch(r"\(?Z(?:/(\d+)\)?)?(?:\^(\d+))?|0", term)
                assert m, term
                if term != "0":
                    q = 0 if term == "Z" else gcd(int(m[1]), 2**10)
                    want += [q] * int(m[2] or 1)
            have = [
                0 if o == "infinite" else o for o in rows.get(key, {}).values()
            ]
            assert sorted(have) == sorted(x for x in want if x != 1), key
            seen += 1
    assert seen >= 71
