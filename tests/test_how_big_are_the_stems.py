"""How big the stable stems are (the two tables of the essay), and the passages after Kramer, Stolz, Senger, Zhang and
Angeltveit: planes that close up, exotic spheres that swallow, invertible spheres for cyclic groups."""

import re
from math import gcd, log2

import pytest
from test_spheres_from_discs import row, stem
from test_sullivan_tables import ESSAYS

TEXT = (ESSAYS / "how-big-are-the-stems.md").read_text(encoding="utf-8")


def two(i: int) -> list[int]:
    """The 2-primary cyclic summands of the i-th stem."""
    return [q for q, m in stem(i).items() if q % 2 == 0 for _ in range(m)]


def test_height() -> None:
    top, records = 2, []
    for i in range(2, 91):
        for q in two(i):
            if q > top:
                top = q
                records.append((i, q))
    assert records == [((1 << t) - 1, 1 << (t + 1)) for t in range(2, 7)]


def test_width_and_size() -> None:
    ks = [int(x) for x in row("$k$", TEXT)]
    assert ks == list(range(10, 81, 10))
    width = [sum(len(two(i)) for i in range(1, k + 1)) for k in ks]
    size = [
        round(sum(log2(q) for i in range(1, k + 1) for q in two(i))) for k in ks
    ]
    label = "number of cyclic summands in the stems $1$ to $k$"
    assert [int(x) for x in row(label, TEXT)] == width
    assert row("per stem", TEXT) == [
        f"{w / k:.2f}" for w, k in zip(width, ks, strict=True)
    ]
    assert [int(x) for x in row(r"$\sum\log_2$ of the orders", TEXT)] == size
    shown = [float(x) for x in row("divided by $k^2$", TEXT)]
    assert shown == [
        (2000 * s + k**2) // (2 * k**2) / 1000
        for s, k in zip(size, ks, strict=True)
    ]  # rounded half up


def test_slope_of_the_bounds() -> None:
    p = 2
    assert (2 * p - 1) * 4 == (2 * p - 2) * (2 * p * p - 2)


@pytest.mark.parametrize(("m", "order"), [(56, 28), (16256, 8128)])
def test_planes_that_close_up(m: int, order: int) -> None:
    closed = [t for t in range(m) if t * (t + 1) % m == 0]
    first = {56: [0, 7, 48, 55], 16256: [0, 127, 16128, 16255]}[m]
    assert closed == first
    # the same condition for Milnor's spheres M_k, k = 1 + 2t, as triangular numbers
    assert closed == [
        t for t in range(m) if ((1 + 2 * t) ** 2 - 1) // 8 % order == 0
    ]


def test_spheres_without_positive_scalar_curvature() -> None:
    text = (ESSAYS / "spheres-from-discs.md").read_text(encoding="utf-8")
    assert "4 of the 8 spheres" in text
    exotic = (ESSAYS / "exotic-spheres.md").read_text(encoding="utf-8")
    orders = {
        int(m[1]): int(m[2])
        for m in re.finditer(
            r"^\| (\d+) \|.*\|.*\| \d+ \| (\d+) \|$", exotic, re.M
        )
    }
    assert [orders[d] for d in (9, 10, 17, 18)] == [8, 6, 16, 16]


def kinds(n: int) -> int:
    out = 1
    for d in range(3, n + 1):
        if n % d == 0:
            out *= sum(gcd(a, d) == 1 for a in range(d)) // 2
    return out


def test_invertible_spheres_of_cyclic_groups() -> None:
    assert [kinds(n) for n in (2, 5, 7, 8, 15)] == [1, 2, 3, 2, 8]


def test_the_exceptional_sphere_in_dimension_23() -> None:
    """The 3-part of the 23-stem is not the image of J alone: Burklund and Senger's quotient lacks Z/3."""
    assert {q: m for q, m in stem(23).items() if q % 3 == 0} == {9: 1, 3: 1}
    assert {q: m for q, m in stem(23).items() if q % 2 == 0} == {
        16: 1,
        8: 1,
        2: 1,
    }
