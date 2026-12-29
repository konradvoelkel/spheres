"""The Massey products under the Toda brackets of Isaksen, Wang and Xu (arXiv 2001.04511v3, Table 10), against what they print.

    uv run python scripts/stems/massey_brackets.py CMOT_SAVE_FILE --factors DIR/factors.csv

For each row: the Massey product <a, b, c> of the classes that detect the entries, on the page of their proof, with its indeterminacy, and whether the
printed detecting element lies in it. It says nothing about the Toda bracket: for that the hypotheses of Moss's theorem are needed (`moss.py`,
`moss_blind_test.py`), and that the bracket in homotopy is defined, which no program here sees.

On E_2 the product is computed from a resolution (`massey.py`), with nothing from outside. On E_r, r >= 3, it is u c + a v with d_(r-1) u = a b and
d_(r-1) v = b c: the differentials are those of `DIFFERENTIALS`, printed ones and an input. There the indeterminacy is taken in all of Ext, not only in the
cycles of E_r, so it is an upper bound.
"""

from __future__ import annotations

import argparse
import itertools
import json
import tempfile
from collections import Counter
from dataclasses import dataclass
from pathlib import Path

from massey import Class, Ext, Names
from moss import FAILS, HOLDS, OPEN, Moss, loaded, worst
from spectra_tables import Data, arguments

# page of the differential -> (source, value); all printed in the proof column of Table 10, or multiples of them
DIFFERENTIALS: dict[int, list[tuple[str, str]]] = {
    2: [
        ("h4", "h0 * h3 * h3"),
        ("h5", "h0 * h4 * h4"),
        ("h6", "h0 * h5 * h5"),
        ("e0", "h1 * h1 * d0"),
        ("f0", "h0 * h0 * e0"),
        ("h6 * e0", "h1 * h1 * h6 * d0"),
        ("i", "h0 * P d0"),
        ("P (A+A')", "t * t M g * h0 * h2"),
    ],
    3: [
        ("h0 * h4", "h0 * d0"),
        ("D h2^2", "t * h1 * d0 * d0"),
        ("Q2", "t * t g * T"),
        ("t D^2 h1 g", "t^4 * e0^4"),
        ("h0 * h4", "h0 * d0"),
    ],
    5: [("A'", "t * M h1 * d0"), ("t * P h5 e0", "t * D h0^2 e0 * d0")],
    6: [("h2^2 H1", "M c0 * d0")],
}
# multiples of a source by these, which are permanent cycles
MULTIPLIERS = ["1", "h0", "h1", "h2", "h3", "d0", "t", "t^2", "h5 * h5"]

# (stem, weight), a, b, c, (d), page, printed element, printed indeterminacy
type Row = tuple[
    tuple[int, int] | None, tuple[str, ...], int, str, tuple[str, ...]
]
ROWS: list[Row] = [
    ((2, 1), ("h0", "h1", "h0"), 2, "t * h1 * h1", ()),
    ((3, 2), ("h1", "h0", "h1"), 2, "h0 * h2", ("t * h1^3",)),
    ((6, 4), ("h1", "h2", "h1"), 2, "h2 * h2", ()),
    ((8, 5), ("h2", "h1", "h2"), 2, "h1 * h3", ()),
    ((8, 5), ("h1", "h2", "h0 * h2"), 2, "c0", ("h1 * h3",)),
    ((8, 5), ("h1 * h1", "h2", "h1", "h0"), 2, "c0", ()),
    ((9, 5), ("h1", "h0", "h0^3 * h3"), 2, "P h1", ("t * h1 * h1 * h3", "t * h1 * c0")),
    ((11, 6), ("h0", "h1", "t * h1 * c0"), 2, "P h2", ("h0 * P h2", "t * P h1 * h1 * h1")),
    ((15, 8), ("h0^3", "h0 * h3", "h3"), 3, "h0^3 * h4", ("h0^6 * h4", "h0^7 * h4")),
    ((16, 9), ("h1", "h3 * h3", "h0"), 3, "h1 * h4", ("P c0",)),
    ((16, 9), ("h1", "h0", "h3 * h3"), 3, "h1 * h4", ("P c0",)),
    ((17, 10), ("h0", "h1", "h1 * d0"), 3, "h2 * d0", ()),
    ((18, 10), ("h2", "h3", "h0 * h3"), 3, "h2 * h4", ()),
    ((20, 12), ("h2", "h1", "h1 * d0"), 3, "h2 e0", ("h0 * h2 e0",)),
    ((21, 12), ("h2", "h0 * h2", "d0"), 3, "h1 * t g", ("h2 * h2 * h4",)),
    ((23, 12), ("h3", "h0^4", "h0^4 * h4"), 2, "h0 * h0 * i + t * P h1 * d0", ("t * h4 * c0",)),
    ((32, 17), ("h1", "h0", "h4 * h4"), 3, "h1 * h5", ()),
    ((32, 18), ("h1", "h3 * h3", "h1", "h3 * h3"), 2, "d1", ()),
    ((20, 11), ("d0", "h0", "h1", "h2"), 4, "t g", ("t * h0 * h2 * e0",)),
    ((30, 16), ("h3 * h3", "h0", "h3 * h3", "h0"), 3, "h4 * h4", ()),
    ((62, 32), ("h0", "h4 * h4", "h4 * h4", "h0"), 3, "h5 * h5", ("h5 * n",)),
    ((66, 36), ("h1 * h1", "h4 * h4", "h1 * h1", "h4 * h4"), 2, "D1 h3^2", ()),
    ((33, 18), ("h1 * h4 * h4", "h1", "h0"), 2, "p", ()),
    ((39, 21), ("h1 * h5", "h2", "h0 * h2"), 2, "h5 * c0", ("h1 * h3 * h5",)),
    ((39, 21), ("c0", "h0", "h4 * h4"), 3, "h5 * c0", ()),
    ((45, 24), ("h0", "h4 * h4", "d0"), 3, "h5 * d0", ("h0 * h3 * h3 * h5", "h0 * h5 * d0", "h0 * h0 * h5 * d0")),
    ((57, 30), ("t", "D h0^2 e0 * d0", "h1"), 6, "h0 * h2 * h5 * i", ("P^6 h1 * c0",)),
    ((64, 33), ("h1", "h0", "h5 * h5"), 3, "h1 * h6", ("t * h1 * h1 * h5 * h5", "t^2 * h1 * X2", "t * h3 * Q2", "P^7 c0")),
    ((64, 34), ("h2", "h1", "t * M d0"), 6, "h2 * A'", ()),
    ((68, 36), ("h3", "d0", "M h1 * t"), 6, "h3 * A'", ()),
    ((69, 36), ("h2 * h2", "h0", "h5 * h5"), 3, "h2 * h2 * h6", ()),
    ((70, 36), ("h0^3 * h3", "h0", "h5 * h5"), 3, "h0^3 * h3 * h6", ("t * h1 * p'",)),
    ((71, 37), ("c0", "h0", "h5 * h5"), 3, "h6 * c0", ()),
    ((72, 37), ("P h1", "h0", "h5 * h5"), 3, "h6 * P h1", ()),
    ((77, 40), ("h3 * h3", "h0", "h5 * h5"), 3, "h3 * h3 * h6", ()),
    ((79, 41), ("h1 * h4", "h0", "h5 * h5"), 3, "h1 * h4 * h6", ()),
    ((79, 42), ("h1 * x76,6", "h0", "h1"), 2, "h0 * h2 * x76,6", ()),
    ((80, 41), ("P^2 h1", "h0", "h5 * h5"), 3, "h6 * P^2 h1", ()),
    ((82, 43), ("c1", "h0", "h5 * h5"), 3, "h6 * c1", ()),
    ((83, 44), ("h1 h6 * d0", "h1", "h2"), 3, "h2 * h6 * e0", ()),
    ((85, 44), ("P d0", "h0", "h5 * h5"), 3, "h6 * P d0", ()),
    ((88, 45), ("P^3 h1", "h0", "h5 * h5"), 3, "h6 * P^3 h1", ()),
    ((91, 49), ("h1 * h3 g", "h0", "h5 * h5"), 3, "h1 * h6 * h3 g", ()),
    ((93, 50), ("d1", "d0", "t * M h1"), 6, "h1 * h1 * x91,8", ()),
    ((94, 49), ("n", "h0", "h5 * h5"), 3, "h6 * n", ()),
    ((95, 49), ("D h1 h3", "h0", "h5 * h5"), 3, "h6 * D h1 h3", ()),
    ((95, 50), ("d1", "h0", "h5 * h5"), 3, "h6 * d1", ()),
    ((70, 37), ("h1", "t * d0 * d0", "t * t g * t g"), 4, "t D^2 h1^2 g + t * D h2^2 * t g * t g", ()),
    ((71, 39), ("h2", "c0", "M d0"), 7, "h2^3 * 62.5.0", ("t * M h2^2 g",)),
    ((72, 38), ("t * t M g", "h0 * h2", "h2"), 3, "h0 * d0 * D2", ("h1 * h1 * h3 * h6",)),
    ((75, 42), ("D h0^2 e0 * d0", "h1", "h1^3 * h4"), 2, "D h2^2 * d0 * d0 * e0", ()),
    ((82, 45), ("C0 + D e1", "h1^3", "h1 * h4"), 2, "(62.8.1 * t g) / t", ("h1^3 x1",)),
    ((83, 44), ("t h1 Q3", "h0", "h3 * h3"), 3, "t * h1 h4 Q3", ()),
    ((84, 44), ("h2 * h2 * h4", "h0", "h5 * h5"), 3, "h2 * h2 * h4 * h6", ()),
    ((87, 46), ("h4 * h4", "t * t g", "T"), 4, "t g * t Q3", ()),
    ((87, 47), ("h1 * 71.6.1", "h0", "h3 * h3"), 3, "h1 * h4 * 71.6.1", ()),
]  # fmt: skip


class Pages:
    """Which classes are in E_r and which vanish there, from the facts of the engine. Only what it has proved."""

    def __init__(self, ext: Ext, args: argparse.Namespace) -> None:
        args.complexes = args.groups = args.classical = None
        args.classical_d2, args.duality, args.product = None, None, 0
        self.ext, self.data = ext, Data(args)
        self.moss = loaded(self.data, args.facts)[0]

    def place(self, x: Class) -> tuple[tuple[int, int, int], int] | None:
        """x in the basis of the engine, in a weight that it studies."""
        n, f, w = x.degree
        vector = 0
        for row, power in x.terms:
            g = self.ext.of_row[row]
            vector ^= 1 << self.data.index((g, power), x.degree)
        v = self.moss.weight(n, w)
        if n > self.moss.last or v is None:
            return None
        return (n, f, v), self.moss.raised((n, f, w), vector, v)

    def cycle(self, x: Class, r: int) -> bool | None:
        """Is x in E_r? None: not known."""
        if not x:
            return True
        at = self.place(x)
        if at is None:
            return None
        if self.moss.s.life(*at) >= r:
            return True
        return False if self.moss.s.end(*at) < r else None

    def vanishes(self, x: Class, r: int) -> bool:
        """Is x proved to be in B_r?"""
        if not x:
            return True
        at = self.place(x)
        if at is None:
            return False
        n, f, w = at[0]
        u = self.moss.weight(n + 1, w)
        return u is not None and self.moss.zero((n, f, w), at[1], r) == HOLDS


def classical_zero(
    moss: Moss, deg: tuple[int, int, int], x: int, r: int
) -> str:
    """Is x zero in the classical E_r, that is after inverting tau? HOLDS, FAILS or OPEN; deg in the lowest weight studied."""
    if moss.s.end(deg, x) < r or moss.zero(deg, x, r) == HOLDS:
        return HOLDS
    if moss.s.life(deg, x) >= r and moss.zero(deg, x, r) == FAILS:
        return FAILS
    return OPEN


def kochman(
    moss: Moss, degrees: list[tuple[int, int]]
) -> tuple[str, list[str]]:
    """The hypotheses (i) and (ii) of Theorem 4.2.3(b) of Kochman, Stable homotopy groups of spheres, LNM 1423 (1990), p. 77, for a Massey product on E_2.

    It is about the classical Adams spectral sequence. `degrees`: (stem, filtration) of a, b, c, d. That <A, B, C, D> is defined in homotopy is not
    checked.
    """
    (a, b, c, d) = degrees
    w: int | None
    found: list[tuple[str, str]] = []
    for name, (x, y) in (("ab", (a, b)), ("bc", (b, c)), ("cd", (c, d))):
        n, f = x[0] + y[0], x[1] + y[1]
        w = min(moss.studied[n + 1], default=None)
        if n + 1 > moss.last or w is None:
            found.append((OPEN, f"stem {n + 1} is not studied"))
            continue
        found += [
            (v, f"(ii) {name}: {t}") for v, t in moss.crossing((n, f, w), 2)
        ]
    for name, three in (("abc", (a, b, c)), ("bcd", (b, c, d))):
        n = sum(x[0] for x in three) + 1
        f = sum(x[1] for x in three) - 1
        w = min(moss.studied.get(n, []), default=None)
        if n > moss.last or w is None:
            found.append((OPEN, f"stem {n} is not studied"))
            continue
        for g in range(f + 1, n + 3):
            deg = n, g, w
            size = moss.s.dim(deg)
            if size is None:
                found.append((OPEN, f"Ext is not known at {deg}"))
                continue
            for vector in range(1, 1 << size):
                got = classical_zero(moss, deg, vector, g - f + 2)
                if got != HOLDS:
                    what = (
                        f"(i) {name}: vector {vector} at {deg} on E_{g - f + 2}"
                    )
                    found.append((got, what))
    return worst(v for v, _ in found), [f"{v}: {t}" for v, t in found]


def combinations(ext: Ext, degree: tuple[int, int, int]) -> list[Class]:
    """All nonzero classes of one degree."""
    out: list[Class] = []
    for y in ext.spanning(degree):
        out += [y, *[ext.add(o, y) for o in out]]
    return out


# the 2-primary homotopy brackets of data/atlas.yaml whose entries are classes of Ext, with what the atlas says detects them (no stem or
# weight given: the program's own)
ATLAS: list[Row] = [
    # the two that the atlas concludes itself from Moss's theorem (notes of the stems 61 to 63 and 77 and 78)
    (None, ("h4 * h4", "h0", "n"), 3, "h5 * n", ()),  # <theta_4, 2, {n}>
    (
        None,
        ("h0^7 * h4", "h0", "h5 * h5"),
        3,
        "h0^7 * h4 * h6",
        (),
    ),  # <16 rho_15, 2, theta_5>
    (None, ("h2 * h2", "h0", "h1"), 2, "c0", ()),  # epsilon in <nu^2, 2, eta>
    (None, ("h1", "h2", "h1"), 2, "h2 * h2", ()),  # <eta, nu, eta> = nu^2
    (None, ("h0", "h1", "h0"), 2, "t * h1 * h1", ()),  # <2, eta, 2> = eta^2
    (
        None,
        ("h0", "h4 * h4", "h0"),
        3,
        "h1 * h4 * h4",
        (),
    ),  # <2, theta_4, 2> = eta theta_4
    (
        None,
        ("h1", "h0", "h1 * h5"),
        2,
        "h0 * h2 * h5",
        (),
    ),  # alpha_34 in <eta, 2, eta_5>
    (None, ("t g", "T", "h1"), 4, "h1 * Q2", ()),  # <kappabar, t, eta>
    (
        None,
        ("h0^3 * h3", "h0", "h4 * h4"),
        3,
        "h0^3 * h3 * h5",
        (),
    ),  # <8 sigma, 2, theta_4>
    (None, ("h4 * h4", "h0", "c0"), 3, "h5 * c0", ()),  # <theta_4, 2, epsilon>
    (None, ("h4 * h4", "h0", "P h1"), 3, "h5 * P h1", ()),  # <theta_4, 2, mu_9>
    (
        None,
        ("p", "h2", "h3"),
        2,
        "h0 * g2",
        (),
    ),  # <nu theta_4, nu, sigma>; nu theta_4 is detected by p
    (None, ("h0", "h4 * h4", "d0"), 3, "h5 * d0", ()),  # <2, theta_4, kappa>
    (
        None,
        ("h4 * h4", "h0", "d0"),
        4,
        "h0 * h4 * h4 * h4",
        (),
    ),  # <theta_4, 2, kappa>
    (
        None,
        ("h1", "h0", "t D h1 g"),
        2,
        "t * e0 * D h2^2",
        (),
    ),  # <eta, 2, {tau w}>
    (None, ("h1", "h0", "h3 * h3"), 3, "h1 * h4", ()),  # <eta, 2, sigma^2>
    (None, ("h0", "h1", "t * h1 * c0"), 2, "P h2", ()),  # <2, eta, eta epsilon>
    (None, ("h1", "h0", "h5 * h5"), 3, "h1 * h6", ()),  # <eta, 2, theta_5>
    (None, ("c0", "h0", "h5 * h5"), 3, "h6 * c0", ()),  # <epsilon, 2, theta_5>
    (None, ("h2", "h1", "h1 * h4 * h4"), 2, "T", ()),  # <nu, eta, eta theta_4>
    (None, ("h2", "h3", "t g"), 2, "n", ()),  # <nu, sigma, kappabar>
    (None, ("d1", "h0", "h5 * h5"), 3, "h6 * d1", ()),  # <kappa_1, 2, theta_5>
    (
        None,
        ("h0 * h2", "h2", "c0"),
        2,
        "h1 * d0",
        (),
    ),  # eta kappa in <2 nu, nu, epsilon>
    (
        None,
        ("h0", "h4 * h4", "h4 * h4", "h0"),
        3,
        "h5 * h5",
        (),
    ),  # theta_5 in <2, theta_4, theta_4, 2>
    (None, ("d0", "h0", "h1", "h2"), 4, "t g", ()),  # <kappa, 2, eta, nu>
]

# what the program cannot even start on
OUTSIDE = {
    "<theta_5, 2, {X_2 + C'}> (stem 126)": "beyond the classes that are read",
    "<h, eta, h> over a general field": "not a bracket of the sphere over C or R",
    "the brackets with alpha, beta, rho at odd primes": "the program is 2-primary",
}


def solve(
    ext: Ext, names: Names, page: int, ab: Class
) -> tuple[Class, str] | None:
    """u with d u = ab among the listed differentials of this page and their multiples; u = 0 if ab = 0."""
    n, f, w = ab.degree
    want = n + 1, f - page, w
    if not ab:
        return Class(*want, ()), ""
    found = []
    for source, image in DIFFERENTIALS.get(page, []):
        for text in MULTIPLIERS:
            try:
                s, v, m = (names.read(t) for t in (source, image, text))
                x, y = ext.times(s, m), ext.times(v, m)
            except (KeyError, ValueError):  # beyond the classes that were read
                continue
            if x.degree == want and y:
                label = source if text == "1" else f"{text} * {source}"
                found.append((x, y, f"d_{page}({label})"))
    for k in (1, 2):
        for some in itertools.combinations(found, k):
            if ext.add(*[y for _, y, _ in some]) == ab:
                u = ext.add(*[x for x, _, _ in some])
                return u, ", ".join(t for _, _, t in some)
    return None


@dataclass(frozen=True)
class Product:
    """The Massey product of a row: the sums of one of `values` and an element of the span of `linear`."""

    degree: tuple[int, int, int]
    values: tuple[Class, ...]
    linear: tuple[Class, ...]
    used: str = ""
    note: str = ""


class NotDecided(Exception):
    pass


def zero_before(
    ext: Ext, names: Names, page: int, ab: Class, pages: Pages | None
) -> tuple[Class, str] | None:
    """u with d_(page-1) u = ab on E_(page-1); u = 0 if ab is zero there already."""
    if pages is not None and ab and pages.vanishes(ab, page - 1):
        n, f, w = ab.degree
        return Class(n + 1, f - page + 1, w, ()), ""
    return solve(ext, names, page - 1, ab)


def higher(
    ext: Ext, names: Names, xs: list[Class], page: int, pages: Pages | None
) -> Product:
    """u c + a v on E_page, page >= 3."""
    a, b, c = xs
    u, v = (
        zero_before(ext, names, page, x, pages)
        for x in (ext.times(a, b), ext.times(b, c))
    )
    if u is None or v is None:
        what = "a b" if u is None else "b c"
        raise NotDecided(f"no listed d_{page - 1} hits {what}")
    value = ext.add(ext.times(u[0], c), ext.times(a, v[0]))
    n, f, w = where = value.degree
    span = []
    unknown = False
    for end in (a, c):
        rest = n - end.stem, f - end.filtration, w - end.weight
        if pages is None:
            span += [ext.times(end, y) for y in ext.spanning(rest)]
            continue
        for y in combinations(ext, rest):
            found = pages.cycle(y, page)
            unknown = unknown or found is None
            if found is not False:
                span.append(ext.times(end, y))
    note = ""
    if pages is None:
        note = " (indeterminacy: all of Ext, an upper bound)"
    else:
        span += [z for z in combinations(ext, where) if pages.vanishes(z, page)]
        if unknown:
            note = " (indeterminacy an upper bound: not every cycle is decided)"
    used = "; ".join(x for x in (u[1], v[1]) if x)
    return Product(where, (value,), ext.reduced(span), used, note)


def product(
    ext: Ext, names: Names, xs: list[Class], page: int, pages: Pages | None
) -> Product:
    if len(xs) == 4:
        if page != 2:
            raise NotDecided("a fourfold product on a later page is not built")
        four = ext.fourfold(*xs)
        if not four.values:
            raise NotDecided(four.reason)
        note = ""
        if pages is not None:
            degrees = [(x.stem, x.filtration) for x in xs]
            verdict, why = kochman(pages.moss, degrees)
            note = f" (Kochman 4.2.3(b), classically: {verdict}{''.join('; ' + t for t in why[:3])})"
        return Product(four.degree, four.values, four.linear, note=note)
    if page == 2:
        got = ext.massey(*xs)
        if got.value is None:
            raise NotDecided(f"not defined, {got.reason}")
        return Product(got.degree, (got.value,), got.indeterminacy)
    return higher(ext, names, xs, page, pages)


def judge(
    ext: Ext, names: Names, got: Product, said: Class, their: list[Class]
) -> str:
    """Is the printed element `said` one of the values?"""

    def among(more: list[Class]) -> bool:
        span = [*got.linear, *more]
        return any(ext.inside(ext.add(said, v), span) for v in got.values)

    if among([]):
        if said and ext.inside(said, got.linear):
            return "agrees, but only up to an indeterminacy that holds it"
        return "agrees"
    others = [x for x in their if x.degree == got.degree]
    if among(others):
        return "agrees modulo the printed indeterminacy"
    if among([*others, *names.ambiguity(said)]):
        return "agrees up to the choice of basis behind the printed name"
    return "differs"


def row(ext: Ext, names: Names, r: Row, pages: Pages | None) -> tuple[str, str]:
    """The verdict and a line about it."""
    where, entries, page, printed, more = r
    at = "" if where is None else f"({where[0]}, {where[1]}) "
    head = f"{at}<{', '.join(entries)}> on E_{page}"
    try:
        xs = [names.read(x) for x in entries]
        said = names.read(printed)
        their = [names.read(x) for x in more]
    except (KeyError, ValueError) as error:
        return "cannot decide", f"{head}: a name is not read: {error}"
    zero = [t for t, x in zip(entries, xs, strict=True) if not x]
    if zero:
        return "differs", f"{head}: {', '.join(zero)} is zero in Ext"
    try:
        got = product(ext, names, xs, page, pages)
    except NotDecided as why:
        return "cannot decide", f"{head}: {why}"
    text = f"{head} = {' or '.join(map(names.show, got.values))}"
    if got.linear:
        text += f" + {{{', '.join(map(names.show, got.linear))}}}"
    if got.used:
        text += f" [from {got.used}]"
    text += got.note
    n, f, w = got.degree
    vanishes = any(ext.inside(v, got.linear) for v in got.values)
    if vanishes and said.stem == n and said.filtration != f:
        reason = f"zero there, and {printed} is in filtration {said.filtration}, not {f}"
        return "cannot decide", f"{text}: {reason}"
    stem, weight = (n, w) if where is None else where
    if (n, w) != (stem, weight):
        return (
            "differs",
            f"{text}: lies in {got.degree}, not in stem {stem}, weight {weight}",
        )
    if said.degree != got.degree:
        return (
            "differs",
            f"{text}: printed {printed} lies in {said.degree}, not in {got.degree}",
        )
    verdict = judge(ext, names, got, said, their)
    if verdict not in (
        "agrees",
        "agrees, but only up to an indeterminacy that holds it",
    ):
        text += f": printed {printed}"
    return verdict, text


def main() -> None:
    ap = arguments()
    ap.description = __doc__
    ap.add_argument("save_file", type=Path)
    ap.add_argument("--factors", type=Path, required=True)
    ap.add_argument("--top", type=int, default=125)
    ap.add_argument(
        "--atlas", action="store_true", help="the brackets of data/atlas.yaml"
    )
    ap.add_argument("--facts", type=Path, help="facts of the engine, for E_r")
    args = ap.parse_args()
    count = Counter[str]()
    lines = []
    with tempfile.TemporaryDirectory() as folder:
        ext = Ext(args.save_file, args.top, Path(folder))
        names = Names(ext, args.factors)
        pages = Pages(ext, args) if args.facts else None
        for r in ATLAS if args.atlas else ROWS:
            try:
                verdict, text = row(ext, names, r, pages)
            except RuntimeError as error:
                verdict, text = "cannot decide", f"{r[1]}: {error}"
            count[verdict] += 1
            lines.append(f"{verdict}: {text}")
            print(lines[-1], flush=True)
        ext.close()
    if args.atlas:
        for what, why in OUTSIDE.items():
            count["cannot decide"] += 1
            print(f"cannot decide: {what}: {why}")
    print(json.dumps(count, indent=1))


if __name__ == "__main__":
    main()
