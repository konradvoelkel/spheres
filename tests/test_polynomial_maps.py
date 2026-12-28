"""The essay on polynomial maps between spheres: each printed map goes from quadric to quadric."""

import random
import re
from pathlib import Path

ESSAYS = Path(__file__).parents[1] / "web/content/essays"

TEXT = (ESSAYS / "polynomial-maps.md").read_text(encoding="utf-8")
P = 2**61 - 1
RNG = random.Random(4)


def rnd() -> int:
    return RNG.randrange(1, P)


def inv(a: int) -> int:
    return pow(a, P - 2, P)


def even_point(n: int) -> tuple[list[int], list[int], int]:
    """A random point of Q_2n modulo P."""
    x, y, z = [rnd() for _ in range(n)], [rnd() for _ in range(n)], rnd()
    rest = sum(a * b for a, b in zip(x[1:], y[1:], strict=True))
    y[0] = (z * (1 - z) - rest) * inv(x[0]) % P
    return x, y, z


def odd_point(n: int) -> tuple[list[int], list[int]]:
    x, y = [rnd() for _ in range(n)], [rnd() for _ in range(n)]
    rest = sum(a * b for a, b in zip(x[1:], y[1:], strict=True))
    y[0] = (1 - rest) * inv(x[0]) % P
    return x, y


def printed(name: str) -> str:
    """The entry of the matrix in the essay as a Python expression."""
    block = TEXT[TEXT.index(r"\begin{aligned}") : TEXT.index(r"\end{aligned}")]
    part = re.search(
        rf"(?:^|\n){name}=\{{\}}&(.*?)(?=\n[a-d]=|\Z)", block, re.S
    )
    assert part
    s = re.sub(r"\\\\|&|\s", "", part[1])
    s = re.sub(r"([xy])_(\d)", r"\1\2", s)
    s = re.sub(r"([xyz]\d?)\^(\d)", r"\1**\2", s)
    # a product sign between neighbours: 16x2**3y1 -> 16*x2**3*y1
    return re.sub(r"(?<=[0-9z])(?=[xyz])", "*", s)


def test_the_matrix_has_determinant_1() -> None:
    a, b, c, d = (compile(printed(n), n, "eval") for n in "abcd")
    for _ in range(20):
        x, y, z = even_point(2)
        at = {"x1": x[0], "x2": x[1], "y1": y[0], "y2": y[1], "z": z}
        va, vb, vc, vd = (eval(e, {}, at) for e in (a, b, c, d))
        assert (va * vd - vb * vc) % P == 1


def test_the_matrix_modulo_2() -> None:
    for bits in range(32):
        v = [bits >> i & 1 for i in range(5)]
        at = dict(zip(("x1", "x2", "y1", "y2", "z"), v, strict=True))
        got = [eval(printed(n), {}, at) % 2 for n in "abcd"]
        assert got == [1, 0, v[2], 1]


def test_eta() -> None:
    (x1, x2), (y1, y2) = odd_point(2)
    z = x1 * y1
    assert (x2 * y1 * x1 * y2 - z * (1 - z)) % P == 0
    (x1, x2, x3), (y1, y2, y3) = odd_point(3)
    z = x1 * y1
    assert (x2 * y1 * x1 * y2 + x3 * y3 * x1 * y1 - z * (1 - z)) % P == 0


def test_nu() -> None:
    (a, b, e, f), (d, c, h, g) = odd_point(4)
    b, f = -b, -f  # det A + det B = 1 with A = (a b; c d), B = (e f; g h)
    det_a, det_b = a * d - b * c, e * h - f * g
    assert (det_a + det_b) % P == 1
    p, q = a * h - b * g, -a * f + b * e
    r, s = c * h - d * g, -c * f + d * e
    assert (p * s - q * r - det_a * (1 - det_a)) % P == 0
