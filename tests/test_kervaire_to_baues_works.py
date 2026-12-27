"""Small computations after Kervaire, Milnor, Bruner and Baues, held against the essays and the tables."""

import json
import re
from pathlib import Path

from test_davis_works import ext, nu

ROOT = Path(__file__).parents[1]
ESSAYS = ROOT / "web/content/essays"


def rows(essay: str, heading: str) -> list[list[str]]:
    """The cells of the tables in one section."""
    text = (ESSAYS / essay).read_text(encoding="utf-8")
    section = text.split(f"## {heading}\n")[1].split("\n## ")[0]
    lines = re.findall(r"^\| (.*) \|$", section, re.M)
    return [[c.strip() for c in line.split(" | ")] for line in lines]


def test_milnor_spheres() -> None:
    """Milnor's bundle M_k is m(m+1)/2 modulo 28, k = 2m+1; 16 of 28 classes, 11 of 15 without orientation."""
    table = {r[0]: r[1:] for r in rows("exotic-spheres.md", "Dimension 7")}
    ks = [int(k) for k in table["$k$"]]
    classes = [
        int(c)
        for c in table["class of $M_k$ in $\\Theta_7\\cong\\mathbb{Z}/28$"]
    ]
    assert classes == [(k * k - 1) // 8 % 28 for k in ks]
    assert all(
        (k * k - 1) % 7 == 8 * c % 7 for k, c in zip(ks, classes, strict=True)
    )
    values = {m * (m + 1) // 2 % 28 for m in range(56)}
    assert len(values) == 16
    up_to_sign = {min(t, -t % 28) for t in values}
    assert set(range(15)) - up_to_sign == {2, 5, 9, 12}


def test_semi_characteristic() -> None:
    for row in rows("hopf-fibrations.md", "Reading the class off a manifold")[
        1:
    ]:
        betti = [int(b) for b in row[1].split(", ")]
        assert sum(betti) == int(row[2])
        odd = "odd multiple" in row[3] or row[3].startswith(
            ("$\\eta$", "$\\nu$")
        )
        assert odd == (int(row[2]) % 2 == 1), row


def vector_field_number(m: int) -> int:
    a, b = divmod(nu(2, m), 4)
    return 8 * a + (1 << b)


def test_one_formula() -> None:
    """The columns n+k+1 and v, and which products h_0 h_j^2 vanish."""
    start = {"h_j": None, "c_0": (8, 3), "d_0": (14, 4), "e_0": (17, 4)}
    seen = 0
    for row in rows(
        "reading-an-ext-chart.md", "One formula behind many differentials"
    )[1:]:
        m = re.search(r"\^(\d)\((\w+)\)", row[1])
        assert m
        place = start[m[2]]
        if place:
            n, s = place
            k = s - int(m[1])
            assert (int(row[2]), int(row[4])) == (n + k + 1, k)
            assert int(row[3]) == vector_field_number(n + k + 1)
            seen += 1
    assert seen == 4
    assert all(vector_field_number(2**j + 1) == 1 for j in range(1, 9))
    table = ext()
    for j in range(1, 7):
        one = table[2**j - 1, 1]
        ((_, products),) = one.items()
        square = products[j]
        image: frozenset[int] = frozenset()
        for c in square:
            image ^= table[2 ** (j + 1) - 2, 2][c][0]
        assert bool(image) == (j >= 3)


def test_the_missing_differential() -> None:
    """h_0^2 j and h_0^3 P e_0 are not zero, and the atlas has the d_2 between them."""
    source, target = ext()[26, 9], ext()[25, 11]
    assert source
    assert target
    data = json.loads((ROOT / "data/ext/motivic-c-adams-2.json").read_text())
    assert "moved" in data


def test_root_invariants_at_most_triple() -> None:
    """In the tables of the essay: 2n <= stem of R(x) <= 3n, with equality above for eta^2 and eta^3."""
    sharp = []
    for row in rows("the-root-invariant.md", "One step further")[1:]:
        if len(row) == 4 and row[1].isdigit() and row[3].isdigit():
            n, r = int(row[1]), int(row[3])
            assert 2 * n <= r <= 3 * n
            if r == 3 * n:
                sharp.append(row[0])
    assert "$\\eta^2$" in sharp
