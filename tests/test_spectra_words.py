"""Products by classes that are sums of words in the factors (`Words` in `spectra_tables.py`), on the polynomials in a, b with a b^2 = 0."""

from __future__ import annotations

from typing import cast

from product_transport import Products
from spectra_engine import Deg, Engine
from spectra_tables import Words

A, B = (1, 1, 0), (3, 1, 0)


def monomials(deg: Deg) -> list[tuple[int, int]]:
    n, f, w = deg
    return [
        (i, f - i)
        for i in range(f + 1)
        if w == 0 and i + 3 * (f - i) == n and not (i and f - i > 1)
    ]


class Polynomials:
    """The products by one factor, unknown from stem + filtration `limit` on."""

    def __init__(self, names: dict[str, Deg], limit: int = 99) -> None:
        self.factors = {k: (((0, 0, 0), 0), d) for k, d in names.items()}
        self.limit = limit

    def times_vector(self, name: str, deg: Deg, v: int) -> int | None:
        _, (n, f, _) = self.factors[name]
        to = deg[0] + n, deg[1] + f, 0
        if to[0] + to[1] >= self.limit:
            return None
        out = 0
        for k, (i, j) in enumerate(monomials(deg)):
            m = (i + 1, j) if name == "a" else (i, j + 1)
            if v >> k & 1 and m in monomials(to):
                out ^= 1 << monomials(to).index(m)
        return out


def words(*tables: Polynomials, last: int = 12) -> Words:
    s = Engine().spectrum(
        "S", lambda d: len(monomials(d)) if min(d[:2]) >= 0 else 0
    )
    return Words([cast(Products, t) for t in tables], s, last)


def test_a_product_of_two_factors() -> None:
    w = words(Polynomials({"a": A, "b": B}))
    ab = w.multiple((4, 2, 0), 1)
    assert ab is not None
    assert ab.table(A) == [0, 1]
    assert ab.table(B) == [0, 0]  # a b^2 = 0
    assert ab.by is not None
    assert ab.by[1:] == ((4, 2, 0), 1)
    assert ab.name == "by 4.2.0.1"


def test_a_class_that_no_word_reaches() -> None:
    assert words(Polynomials({"a": A})).multiple(B, 1) is None


def test_a_class_beyond_the_range() -> None:
    assert words(Polynomials({"a": A}), last=3).multiple((2, 2, 0), 1) is None


def test_a_product_beyond_the_table_is_not_zero() -> None:
    w = words(Polynomials({"a": A, "b": B}, limit=8))
    aa = w.multiple((2, 2, 0), 1)
    assert aa is not None
    assert aa.table(A) == [0, 1]
    assert aa.table((2, 2, 0)) is None


def test_the_second_table_adds_a_factor() -> None:
    """a is taken from the first table, which reaches further; b is only in the second."""
    w = words(Polynomials({"a": A}), Polynomials({"a": A, "b": B}, limit=6))
    ab, aa = w.multiple((4, 2, 0), 1), w.multiple((2, 2, 0), 1)
    assert ab is not None
    assert aa is not None
    assert ab.table(A) is None
    assert aa.table((2, 2, 0)) == [0, 1]
