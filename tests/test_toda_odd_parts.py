"""Toda's p-primary parts of the odd spheres (1966, Theorem 11.1): the tables of the atlas are what the clauses give, and in the stems 43 to 50
the lambda algebra gives the same groups without Toda."""

from __future__ import annotations

from collections import Counter

import pytest
from odd_lambda import Lambda
from test_integral_assembly import ODD, group, part, values
from toda_odd_parts import limit, summands

# Toda's own later table differs here (erratum toda_1965_1966_three_primary_stem_30_32)
LATER_SOURCE = {(3, 5, 30), (3, 3, 32)}


def in_the_atlas(p: int, n: int, k: int) -> Counter[int]:
    if k < 20:
        return part(group(min(values()[n, k, None]))[1], p)
    found = values().get((n, k, p), {"0"})
    assert len(found) == 1
    return part(group(min(found))[1], p)


@pytest.mark.parametrize("p", ODD)
def test_the_tables_are_the_theorem(p: int) -> None:
    differ = {
        (p, n, k)
        for k in range(1, min(51, limit(p)))
        for n in range(3, min(k + 2, 35) + 1, 2)
        if Counter(q for _, q in summands(p, n, k)) != in_the_atlas(p, n, k)
    }
    assert differ == {x for x in LATER_SOURCE if x[0] == p}


def test_outside_the_theorem() -> None:
    for p, n, k in [(3, 5, 33), (5, 4, 20), (5, 5, 197)]:
        with pytest.raises(ValueError, match="outside"):
            summands(p, n, k)


@pytest.mark.parametrize("p", ODD[1:])
def test_the_lambda_algebra_agrees_in_the_stems_43_to_50(p: int) -> None:
    algebra = Lambda(p)
    for n in range(3, 36, 2):
        ext = {
            k: [
                s
                for s in range(k // algebra.q + 4)
                for _ in range(algebra.ext(n, k, s))
            ]
            for k in range(43, 51)
        }
        for k, filtrations in ext.items():
            # no differential d_r, r >= 2, from stem k + 1 to stem k
            assert not any(
                t - s >= 2 for s in ext.get(k + 1, ()) for t in filtrations
            )
            assert [p] * len(filtrations) == [q for _, q in summands(p, n, k)]
        # nor from stem 51 to stem 50, or from stem 43 to stem 42
        assert not ext[50]
        assert not any(
            algebra.ext(n, 42, t) for s in ext[43] for t in range(s + 2, 9)
        )


@pytest.mark.parametrize(("p", "last"), [(3, 16), (5, 51), (7, 51)])
def test_d_squared_is_zero(p: int, last: int) -> None:
    algebra = Lambda(p)
    for k in range(last + 1):
        for s in range(8):
            for w in algebra.words(4, k, s):
                twice = algebra.collect(
                    (u, c * e)
                    for v, c in algebra.d(w).items()
                    for u, e in algebra.d(v).items()
                )
                assert not twice, w
                assert all(v[0][1] <= max(w[0][1], 1) for v in algebra.d(w))


def test_the_first_stems_at_3() -> None:
    """The classes of α_1, α_2, β_1 and the 3-torsion of the image of J, with
    the pair of classes that d_2 cancels in the stems 11 and 10."""
    algebra = Lambda(3)
    got = {
        k: {s: d for s in range(6) if (d := algebra.ext(21, k, s))}
        for k in range(1, 12)
    }
    assert {k: v for k, v in got.items() if v} == {
        3: {1: 1},
        7: {2: 1},
        10: {2: 1, 3: 1},
        11: {1: 1, 2: 1, 3: 1},
    }
