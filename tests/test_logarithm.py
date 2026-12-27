"""The logarithm of Rezk at height 2 and the prime 2 on modular forms g(a) u^k, for the essay on units."""

import re
from pathlib import Path

ESSAYS = Path(__file__).parents[1] / "web/content/essays"

Poly = tuple[int, ...]  # coefficients in a
Cubic = tuple[Poly, Poly, Poly]  # coefficients of 1, d, d^2


def add(p: Poly, q: Poly, c: int = 1) -> Poly:
    n = max(len(p), len(q))
    out = [
        (p[i] if i < len(p) else 0) + c * (q[i] if i < len(q) else 0)
        for i in range(n)
    ]
    while out and not out[-1]:
        out.pop()
    return tuple(out)


def mul(p: Poly, q: Poly) -> Poly:
    out = [0] * max(len(p) + len(q) - 1, 0)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            out[i + j] += x * y
    return add(tuple(out), ())


def times(x: Cubic, y: Cubic) -> Cubic:
    """The product modulo d^3 = a d + 2."""
    c: list[Poly] = [()] * 5
    for i in range(3):
        for j in range(3):
            c[i + j] = add(c[i + j], mul(x[i], y[j]))
    for k in (4, 3):
        c[k - 2] = add(c[k - 2], mul((0, 1), c[k]))
        c[k - 3] = add(c[k - 3], c[k], 2)
    return c[0], c[1], c[2]


def trace(x: Cubic) -> Poly:
    return add(mul((3,), x[0]), mul((0, 2), x[2]))


ONE: Cubic = ((1,), (), ())
OF_A: Cubic = ((0, 0, 1), (3,), (0, -1))
OF_U: Cubic = ((), (-1,), ())


def operation(g: Poly, k: int) -> Cubic:
    out: Cubic = ((), (), ())
    power = ONE
    for c in g:
        out = tuple(add(o, p, c) for o, p in zip(out, power, strict=True))  # type: ignore[assignment]
        power = times(power, OF_A)
    for _ in range(k):
        out = times(out, OF_U)
    return out


def twice_logarithm(g: Poly, k: int) -> Poly:
    return add(mul((2 + (-2) ** k,), g), trace(operation(g, k)), -1)


E4: Poly = (0, -24, 0, 0, 1)
E6: Poly = (216, 0, 0, -36, 0, 0, 1)
CUSP: Poly = (-27, 0, 0, 1)


def test_trace_is_the_trace() -> None:
    basis: list[Cubic] = [ONE, ((), (1,), ()), ((), (), (1,))]
    for x in basis:
        diagonal: Poly = ()
        for i, e in enumerate(basis):
            diagonal = add(diagonal, times(x, e)[i])
        assert diagonal == trace(x)


def test_eisenstein_series_die() -> None:
    assert times(OF_A, ((), (1,), ())) == ((0, -2), (), (3,))
    for g, k in (((1,), 1), ((0, 1), 1), ((0, 0, 1), 2), (E4, 4), (E6, 6)):
        assert twice_logarithm(g, k) == ()


def q_series(power: dict[int, int], n: int) -> list[int]:
    """The product of (1 - q^{jm})^{e} over m >= 1 and the pairs j: e."""
    out = [1] + [0] * n
    for j, e in power.items():
        for m in range(1, n // j + 1):
            for _ in range(e):
                for i in range(n, j * m - 1, -1):
                    out[i] -= out[i - j * m]
    return out


def test_cusp_forms_are_eigenvectors() -> None:
    a2 = q_series({1: 6, 3: 6}, 3)[1]
    tau2 = q_series({1: 24}, 3)[1]
    assert (a2, tau2) == (-6, -24)
    for k, e in ((6, a2), (12, tau2)):
        factor = 1 - e + (1 << (k - 1))
        assert twice_logarithm(CUSP, k) == mul((2 * factor,), CUSP)
    # the relation between them: E4^3 - E6^2 = 1728 Delta
    cube = mul(E4, mul(E4, E4))
    assert add(cube, mul(E6, E6), -1) == mul((1728,), CUSP)


def test_numbers_of_the_essay() -> None:
    text = (ESSAYS / "a-logarithm-for-units.md").read_text(encoding="utf-8")
    rows = re.findall(r"^\| (\d) \| (\S+) \| (\S+) \| (\S+) \|$", text, re.M)
    assert [int(r[0]) for r in rows] == [1, 2, 3, 4, 5]
    for k, *values in rows:
        want = [1 - p ** (int(k) - 1) for p in (2, 3, 5)]
        assert [int(v.strip("$")) for v in values] == want
    forms = re.findall(
        r"^\| .* \| (\d+) \| \$(.*)\$ \| \$?(-?\d+)\$? \| (\d+) \|$", text, re.M
    )
    by_name = {
        "a": (0, 1),
        "a^2": (0, 0, 1),
        "a^4-24a": E4,
        "a^6-36a^3+216": E6,
        "a^3-27": CUSP,
    }
    assert len(forms) == 6
    for weight, name, hecke, factor in forms:
        g, k = by_name[name], int(weight)
        assert trace(operation(g, k)) == mul((2 * int(hecke),), g)
        assert twice_logarithm(g, k) == mul((2 * int(factor),), g)
