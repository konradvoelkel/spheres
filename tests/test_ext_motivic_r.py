"""Ext over R by a minimal resolution (scripts/tables/ext_motivic_r.py), and the printed tables of Belmont-Isaksen against it."""

from __future__ import annotations

import json
import re
import sys
from collections import Counter
from functools import cache
from itertools import product
from pathlib import Path
from typing import Any

import pytest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))

import ext_motivic_r as R  # noqa: E402

DATA = ROOT / "data" / "ext"
PRINTED = {
    t["table"]: t
    for t in json.loads((DATA / "motivic-r-belmont-isaksen.json").read_text())[
        "tables"
    ]
}

# H^*(B mu_2 ^3) = M[u_i, v_i]/(u_i^2 = tau v_i + rho u_i); a monomial is (exponent of tau, of rho, ((e, m), ...)) for the product of u^e v^m
Mono = tuple[int, int, tuple[tuple[int, int], ...]]
Poly = frozenset[Mono]
UNIT = ((0, 0),) * 3


def times(a: Poly, b: Poly) -> Poly:
    out: Poly = frozenset()
    for x in a:
        for y in b:
            terms: set[Mono] = {(x[0] + y[0], x[1] + y[1], ())}
            for (e, m), (f, n) in zip(x[2], y[2], strict=True):
                squares = [(1, 0, (0, m + n + 1)), (0, 1, (1, m + n))]
                some = squares if e + f == 2 else [(0, 0, (e + f, m + n))]
                terms = {
                    (t + p, r + q, (*z, last))
                    for t, r, z in terms
                    for p, q, last in some
                }
            out ^= frozenset(terms)
    return out


def factor(i: int, power: tuple[int, int]) -> Poly:
    return frozenset(
        {(0, 0, tuple(power if j == i else (0, 0) for j in range(3)))}
    )


TAU: Poly = frozenset({(1, 0, UNIT)})
RHO: Poly = frozenset({(0, 1, UNIT)})


@cache
def square_of(k: int, mono: Mono) -> Poly:
    """Sq^k of a monomial, by the motivic Cartan formula."""
    t, r, z = mono
    if k <= 0:
        return frozenset({mono}) if k == 0 else frozenset()
    if t:
        parts, rest = {0: TAU, 1: RHO}, (t - 1, r, z)
    else:
        i = next((i for i, p in enumerate(z) if p != (0, 0)), None)
        if i is None:
            return frozenset()
        e, m = z[i]
        if e:
            parts, less = {0: factor(i, (1, 0)), 1: factor(i, (0, 1))}, (0, m)
        else:
            parts, less = (
                {0: factor(i, (0, 1)), 2: factor(i, (0, 2))},
                (0, m - 1),
            )
        rest = (t, r, (*z[:i], less, *z[i + 1 :]))
    out: Poly = frozenset()
    for a, x in parts.items():
        term = times(x, square_of(k - a, rest))
        out ^= times(TAU, term) if k % 2 == 0 and a % 2 else term
        if k % 2 and a % 2 and (k - 1 - a) % 2 and k - 1 - a > 0:
            out ^= times(RHO, times(x, square_of(k - 1 - a, rest)))
    return out


def square(k: int, x: Poly) -> Poly:
    out: Poly = frozenset()
    for mono in x:
        out ^= square_of(k, mono)
    return out


def test_the_adem_relations_hold_on_classifying_spaces() -> None:
    some = [(0, 0), (1, 0), (0, 1), (1, 1), (0, 2), (0, 3)]
    monos: list[Mono] = [
        (t, 0, z)
        for t in range(4)
        for z in product(some, repeat=3)
        if sum(e + 2 * m for e, m in z) <= 8
    ]
    for a in range(1, 10):
        for b in range(a // 2 + 1, 13 - a):
            for mono in monos[::5]:
                x = frozenset({mono})
                right: Poly = frozenset()
                for i, j in R.adem(a, b):
                    rho = a + b - i - j
                    tau = a // 2 + b // 2 - i // 2 - j // 2 - rho
                    right ^= times(
                        frozenset({(tau, rho, UNIT)}), square(i, square(j, x))
                    )
                assert square(a, square(b, x)) == right, (a, b, mono)


@pytest.fixture(scope="module")
def stages() -> list[list[R.Generator]]:
    return R.resolution(R.TOP)


def test_modulo_rho_it_is_the_table_over_c(
    stages: list[list[R.Generator]],
) -> None:
    """A minimal resolution over R has the generators of one over C: one for a free class, two for a class killed by a power of tau."""
    table = json.loads((DATA / "motivic-c-2.json").read_text())
    expected: Counter[tuple[int, int, int]] = Counter()
    for s, f, w, kill, *_ in table["rows"]:
        expected[s, f, w] += 1
        if kill is not None:
            expected[s + 1, f - 1, w - kill] += 1
    found = Counter(
        (t - f, f, w) for f, st in enumerate(stages) for t, w, _ in st
    )
    assert found == {k: n for k, n in expected.items() if k[0] + k[1] <= R.TOP}


def test_the_stored_table() -> None:
    assert (DATA / "motivic-r-2.json").read_text() == R.dump(
        R.table(R.TOP, R.COWEIGHT)
    )


@pytest.mark.parametrize("n", [4, 5])
def test_the_printed_differentials(n: int) -> None:
    bars = {
        tuple(r[:4])
        for r in json.loads((DATA / "motivic-r-2.json").read_text())["rows"]
    }
    for s, f, w, source, page, _ in PRINTED[n]["rows"]:
        assert (s, f, w, page) in bars, source


def test_the_printed_hidden_extensions(
    stages: list[list[R.Generator]],
) -> None:
    """A lift of the source times h_0 or h_1 is divisible by rho^m and no higher power, m from the printed target. The lift is not unique; in one
    degree (that of tau^2 f_0, where Ext over C has a second class) other lifts give other powers."""
    groups = {c: R.Groups(stages, c) for c in range(R.COWEIGHT)}
    several = []
    for n, i in ((7, 0), (8, 1)):
        for s, f, w, source, target in PRINTED[n]["rows"]:
            m = re.match(r"\\rho(?:\^\{?(\d+)\}?)?", target)
            power = int(m[1] or 1) if m else 0
            found = set(groups[s - w].extensions(i, f, s))
            assert power in found, (n, source)
            if len(found) > 1:
                several.append(source)
    assert several == [r"\tau^2 f_0"]


@pytest.fixture(scope="module")
def printed_generators() -> list[list[Any]]:
    doc = json.loads((DATA / "motivic-r-generators-2.json").read_text())
    return [list(r) for r in doc["rows"]]


def test_the_stored_generators() -> None:
    assert (DATA / "motivic-r-generators-2.json").read_text() == R.dump(
        R.generators(R.TOP, R.COWEIGHT)
    )


def test_every_generator_has_the_name_of_a_class_over_c(
    printed_generators: list[list[Any]],
) -> None:
    """One name, or two where two classes over C have the degree. The generators that are free over F2[rho] are Ext over the classical Steenrod algebra
    in the degrees (s, f) -> stem 2s + f, coweight s (Dugger-Isaksen, Theorem 4.1)."""
    assert {len(r[5]) for r in printed_generators} == {1, 2}
    several = Counter(tuple(r[:3]) for r in printed_generators if len(r[5]) > 1)
    assert set(several.values()) <= {1, 2}
    large = json.loads((DATA / "classical-2.json").read_text())
    classical: Counter[tuple[int, int, int]] = Counter()
    for row in large["rows"]:
        s, f = row[:2]
        if (
            2 * s + f <= R.LAST_STEM
            and 2 * s + 2 * f < R.TOP - R.EDGE
            and s < R.COWEIGHT
        ):
            classical[s, 2 * s + f, f] += 1
    free = Counter(tuple(r[:3]) for r in printed_generators if r[4] is None)
    assert free == classical


BASES: dict[int, R.Basis] = {}


def basis_of(stages: list[list[R.Generator]], c: int) -> R.Basis:
    if c not in BASES:
        BASES[c] = R.Basis(stages, c, R.TOP)
    return BASES[c]


def test_ext_has_the_order_of_the_stable_groups(
    stages: list[list[R.Generator]],
) -> None:
    """The stable groups over R that the atlas carries over from C2 (r_stems_by_realization): Ext has their order in the coweights 4, 5 and 8 to 12, where
    no Adams differential meets these stems, and at least their order in the coweights 6 and 7."""
    text = (ROOT / "data" / "atlas.yaml").read_text()
    seen = 0
    for name in ("r_stems_by_realization", "r_stems_12_13_by_realization"):
        table = text.split(f"  - id: {name}\n")[1].split("\n  - id: ")[0]
        cells = re.findall(
            r"source: \{s: (-?\d+), w: (-?\d+)\}, value: \{latex: [^ ]+, plain: ([^}]*)\}",
            table.replace("\n        value:", ", value:"),
        )
        for a, b, plain in cells:
            s, c = int(a), int(a) - int(b)
            if "Z_2" in plain or not 4 <= c <= 12 or s < 0:
                continue
            exponent = 0
            for q, k in re.findall(r"Z/(\d+)(?:\)\^(\d+))?", plain):
                exponent += (int(q).bit_length() - 1) * int(k or 1)
            basis = basis_of(stages, c)
            size = sum(len(basis.multiples(f, s)) for f in range(13))
            assert size >= exponent, (s, c)
            if c not in (6, 7):
                assert size == exponent, (s, c)
            seen += 1
    assert seen > 100


def monomial(name: str) -> Counter[str]:
    """The letters of a name in TeX or as in the data of Isaksen, Wang and Xu, with their exponents: t^2 h1 g."""
    out: Counter[str] = Counter()
    for word in re.sub(r"[{}_]|\\cdot", "", name.replace("\\tau", "t")).split():
        letter, _, power = word.partition("^")
        out[letter] += int(power or 1)
    del out["1"]
    return out


def test_every_differential_follows_from_a_printed_one() -> None:
    """Tables 4 and 5 are complete to stem + filtration 45 and coweight 13: each differential of the program starts in a degree with a class that is a
    multiple of a printed source on the same page. The one name that differs is h_1^2 h_3 = h_2^3."""
    printed = [
        (r[4], monomial(r[3])) for n in (4, 5) for r in PRINTED[n]["rows"]
    ]
    over_c = R.names_over_c()
    bars = json.loads((DATA / "motivic-r-2.json").read_text())["rows"]
    left = []
    for s, f, w, page, _ in bars:
        names = [
            monomial(f"t^{v - w} {name}" if v > w else name)
            for v, kill, name in over_c[s, f]
            if v >= w and (not kill or v - w < kill)
        ]
        if not any(p == page and x <= n for p, x in printed for n in names):
            left.append((s, f, w, page))
    assert left == [(9, 3, -2, 14)]
    assert sum(r[4] for r in bars) == 621


def test_every_name_of_a_generator_is_a_class_over_c() -> None:
    """A generator over R reduces to a class over C in its degree. It has as many names as our table over C has classes tau^a x there that are not 0:
    a name with a tau that kills it, like tau^2 h_1^3 c_0, would be one too many."""
    over_c: dict[tuple[int, int], list[tuple[int, int | None]]] = {}
    for s, f, w, kill, *_ in json.loads(
        (DATA / "motivic-c-2.json").read_text()
    )["rows"]:
        over_c.setdefault((s, f), []).append((w, kill))
    rows = json.loads((DATA / "motivic-r-generators-2.json").read_text())[
        "rows"
    ]
    for c, s, f, _, _, names, *_ in rows:
        classes = [
            w
            for w, kill in over_c[s, f]
            if w >= s - c and (kill is None or w - (s - c) < kill)
        ]
        assert len(set(names)) == len(names) == len(classes) > 0, (c, s, f)


def test_the_row_that_table_8_leaves_out(
    stages: list[list[R.Generator]],
) -> None:
    """h_1 times tau^2 h_1 g is rho times a class, as the proof of Lemma 8.11 says (erratum belmont_isaksen_table_8_missing_row)."""
    assert set(R.Groups(stages, 10).extensions(1, 5, 21)) == {1}
    assert not any(r[:3] == [21, 5, 11] for r in PRINTED[8]["rows"])
