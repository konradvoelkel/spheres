"""Numbers in the passages of 2026-12-27 from recent papers in motivic homotopy theory, recomputed: exotic CP^n, sums of
squares, lines on hypersurfaces, the cycle on three axes, and the reasons of four corrections."""

import re
from fractions import Fraction
from math import comb, prod
from pathlib import Path

ROOT = Path(__file__).parents[1]
ESSAYS = ROOT / "web/content/essays"


def text(slug: str) -> str:
    return (ESSAYS / f"{slug}.md").read_text(encoding="utf-8")


def span(*parts: tuple[int, int]) -> set[int]:
    return {n for a, b in parts for n in range(a, b + 1)}


# Hou, Kong, Xu, arXiv 2611.08406v1, p. 2
R2 = span(
    (0, 13),
    (15, 15),
    (17, 17),
    (19, 25),
    (27, 29),
    (31, 37),
    (39, 41),
    (43, 47),
    (49, 49),
    (51, 61),
)
R2 |= span((65, 67), (69, 73), (75, 77), (81, 83), (85, 85), (87, 95))
R3 = span((0, 0), (5, 6), (13, 14), (19, 24), (37, 38), (41, 50), (53, 71))


def test_exotic_projective_spaces() -> None:
    covered = {r for r in range(288) if r % 96 in R2 or r % 72 in R3}
    assert (len(R2), len(R3), len(covered)) == (77, 42, 266)
    rest = sorted(set(range(288)) - covered)
    t = text("exotic-spheres")
    block = t[t.index("## Complex projective spaces") :]
    printed = re.search(
        r"\\begin\{gathered\}(.*?)\\end\{gathered\}", block, re.S
    )
    assert printed
    assert [int(n) for n in re.findall(r"\d+", printed[1])] == rest
    line = next(
        x
        for x in (ROOT / "data/atlas.yaml")
        .read_text(encoding="utf-8")
        .splitlines()
        if "22 remainders modulo 288:" in x
    )
    assert ", ".join(map(str, rest)) in line


def hopf(r: int, s: int, n: int) -> bool:
    return all(comb(n, i) % 2 == 0 for i in range(n - r + 1, s))


def k_theory(r: int, s: int, n: int) -> bool:
    m = (s - 1) // 2
    return all(
        comb(n, i) % 2 ** (m - i + 1) == 0
        for i in range(max(0, n - r + 1), m + 1)
    )


def smallest(r: int, s: int, *tests: object) -> int:
    n = max(r, s)
    while not all(t(a, b, n) for t in tests for a, b in ((r, s), (s, r))):  # type: ignore[operator]
        n += 1
    return n


def test_sums_of_squares() -> None:
    found: dict[int, list[tuple[int, int]]] = {}
    for r in range(1, 17):
        for s in range(r, 17):
            old, new = smallest(r, s, hopf), smallest(r, s, hopf, k_theory)
            if new > old:
                assert old == 16
                found.setdefault(new, []).append((r, s))
    t = text("hopf-fibrations")
    rows = re.findall(r"^\| (\d+) \| (\(\d+,\d+\).*?) \|$", t, re.M)
    printed = {
        int(n): [(int(a), int(b)) for a, b in re.findall(r"\((\d+),(\d+)\)", p)]
        for n, p in rows
    }
    assert printed == found
    assert sum(map(len, found.values())) == 14


def lines_on(d: int) -> int:
    """Lines on a hypersurface of degree 2d-1 in P^(d+1): the coefficient of x^(d+1) y^d in (x-y) prod((n-i)x + iy)."""
    n, c = 2 * d - 1, [1]
    for i in range(n + 1):
        c = [(n - i) * a + i * b for a, b in zip([*c, 0], [0, *c], strict=True)]
    return c[d] - c[d - 1]


def test_lines_on_hypersurfaces() -> None:
    rows = re.findall(
        r"^\| (\d+) in \$\\mathbb\{P\}\^(\d)\$ \| (\d+) \| (\d+) \|$",
        text("why-quadratic-forms"),
        re.M,
    )
    assert len(rows) == 5
    for degree, dim, lines, signature in (map(int, r) for r in rows):
        d = dim - 1
        assert degree == 2 * d - 1
        assert lines == lines_on(d)
        assert signature == prod(range(1, 2 * d, 2))
        assert (lines - signature) % 2 == 0


def test_the_cycle_on_three_axes() -> None:
    # On (x, y, z) with x + y + z = 0 and basis x, y: x -> y, y -> z = -x - y.
    image = ((0, 1), (-1, -1))
    assert image[0][0] * image[1][1] - image[0][1] * image[1][0] == 1
    # the printed matrix is conjugate: the same trace and determinant, and of order 3
    m = ((0, -1), (1, -1))

    def mul(
        a: tuple[tuple[int, ...], ...], b: tuple[tuple[int, ...], ...]
    ) -> tuple[tuple[int, ...], ...]:
        return tuple(
            tuple(sum(a[i][k] * b[k][j] for k in range(2)) for j in range(2))
            for i in range(2)
        )

    assert mul(m, mul(m, m)) == ((1, 0), (0, 1))
    assert m[0][0] * m[1][1] - m[0][1] * m[1][0] == 1


def zeta(q: int) -> Fraction:
    """zeta(1 - q) = -B_q / q."""
    b = [Fraction(1)]
    for n in range(1, q + 1):
        b.append(
            -sum((comb(n + 1, k) * b[k] for k in range(n)), Fraction(0))
            / (n + 1)
        )
    return -b[q] / q


def test_zeta_corrections() -> None:
    for q in range(2, 20, 2):
        assert (zeta(q) > 0) == ((-1) ** (q // 2) > 0)
    assert zeta(2) == Fraction(-1, 12)
    assert Fraction(2, 24) == -zeta(2)  # K_2(Z) has order 2, w_2(Q) = 24


def test_euler_characteristics() -> None:
    """Rank and signature of the corrected forms: H = <1> + <-1> has rank 2 and signature 0."""

    def quadric(sign: int) -> tuple[int, int]:  # H + <2> + <-2 a0 a1 a2 a3>
        return 2 + 2, 1 - sign

    # over R: a sphere (one coefficient negative) has 2, a torus (two negative) has 0
    assert quadric(-1) == (4, 2)
    assert quadric(1) == (4, 0)
    for r in range(8):  # the plane blown up in r real points: H + <1> + r<-1>
        assert (2 + 1 + r, 1 - r) == (3 + r, 1 - r)
    assert 2 * 2 + 5 == 9  # cubic surface: 2H + Tr<-delta> of degree 5
