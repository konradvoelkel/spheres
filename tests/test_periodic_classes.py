"""Checks for the passages after recent motivic and chromatic papers: periodic classes, negative K-groups."""

from __future__ import annotations

import gzip
from pathlib import Path

from test_spheres_from_discs import row
from test_sullivan_tables import ESSAYS

LARGE = Path(__file__).parents[1] / "data/ext/motivic-c-large.csv.gz"


def essay(name: str) -> str:
    return (ESSAYS / f"{name}.md").read_text(encoding="utf-8")


def top_weights() -> dict[tuple[int, int], int]:
    """The highest weight of a generator in each stem and filtration of Ext over C."""
    top: dict[tuple[int, int], int] = {}
    with gzip.open(LARGE, "rt") as f:
        next(f)
        for line in f:
            stem, filtration, _, weight = line.split(",", 4)[:4]
            key = (int(stem), int(filtration))
            top[key] = max(int(weight), top.get(key, -1))
    return top


def test_the_weights_of_e0_gk() -> None:
    top = top_weights()
    got = [top[20 * k + 17, 4 * k + 4] - 12 * k for k in range(11)]
    assert got == [10 if k in (0, 1, 3, 7) else 9 for k in range(11)]


def test_degrees_of_the_classes_over_v_n() -> None:
    text = essay("eta-is-not-nilpotent")
    cells = row("(stem, filtration, weight)", text)
    expected = ["(8,3,5)"]
    for n in range(3, 7):
        k = (1 << (n - 3)) - 1
        degree = (20 * k + 17, 4 * k + 4, 12 * k + 10)
        a = degree[1] - 1  # the power of h_1, of degree (1, 1, 1)
        assert degree == ((1 << (n + 1)) - 2 + a, 1 + a, (1 << n) - 1 + a)
        assert degree[0] == 5 * (1 << (n - 1)) - 3
        expected.append(f"({degree[0]},{degree[1]},{degree[2]})")
    assert [c.strip("$") for c in cells] == expected


def test_the_eta_periodic_stems_in_characteristic_2() -> None:
    text = essay("eta-is-not-nilpotent")
    stems = {2 * a + 3 * s for a in range(5) for s in (0, 1)}
    want = [r"$\mathbb{Z}/2$" if m in stems else "0" for m in range(9)]
    assert row(r"$k=\overline{\mathbb{F}}_2$", text) == want
    over_c = {4 * a + 3 * s for a in range(3) for s in (0, 1)}
    assert row(r"$k=\mathbb{C}$", text) == [
        r"$\mathbb{Z}/2$" if m in over_c else "0" for m in range(9)
    ]


def test_negative_groups_of_the_limit_for_k_of_the_sphere() -> None:
    text = essay("from-the-sphere-to-the-integers")
    k_of_z = [0, 2, 2, 48, 0]  # orders, 0 in degree 0 for the integers
    for label, p in (("$p=2$", 2), ("$p=3$", 3)):
        cells = ["0"]
        for i, order in enumerate(k_of_z):
            part = 1
            while order and order % (part * p) == 0:
                part *= p
            infinite = rf"$\mathbb{{Z}}/{p}^\infty$"
            cells.append(
                infinite
                if i == 0
                else (rf"$\mathbb{{Z}}/{part}$" if part > 1 else "0")
            )
        assert row(label, text) == cells
