"""The map of Hopf's paper of 1931, in its own coordinates (pp. 654-655)."""

from fractions import Fraction
from itertools import product
from typing import cast

Point = tuple[int, int, int, int]


def hopf(x: Point) -> tuple[int, int, int]:
    a, b, c, d = x
    return (
        2 * (a * c + b * d),
        2 * (b * c - a * d),
        a * a + b * b - c * c - d * d,
    )


def test_sphere_goes_to_sphere() -> None:
    for y in product(range(-3, 4), repeat=4):
        x = cast(Point, y)
        assert sum(v * v for v in hopf(x)) == sum(v * v for v in x) ** 2


def test_the_map_is_a_quotient_of_complex_numbers() -> None:
    """The stereographic image (xi_1 + i xi_2)/(1 - xi_3) is (x_1 + i x_2)/(x_3 + i x_4)."""
    for a, b, c, d in product(range(-2, 3), repeat=4):
        x = (a, b, c, d)
        r, s = sum(v * v for v in x), c * c + d * d
        if s:
            p, q, h = hopf(x)
            assert (Fraction(p, r - h), Fraction(q, r - h)) == (
                Fraction(a * c + b * d, s),
                Fraction(b * c - a * d, s),
            )


def test_fibres_are_circles() -> None:
    """A common rotation of the planes (x_1, x_2) and (x_3, x_4), here by the angle of (3, 4, 5), changes nothing."""
    for a, b, c, d in product(range(-2, 3), repeat=4):
        turned = (3 * a - 4 * b, 4 * a + 3 * b, 3 * c - 4 * d, 4 * c + 3 * d)
        assert hopf(turned) == tuple(25 * v for v in hopf((a, b, c, d)))
