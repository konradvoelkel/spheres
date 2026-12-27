"""Checks for the essay on physics: the groups of phases follow from the bordism groups."""

from __future__ import annotations

import re

from test_spheres_from_discs import row
from test_sullivan_tables import ESSAYS

TEXT = (ESSAYS / "stems-in-physics.md").read_text(encoding="utf-8")


def group(cell: str) -> tuple[int, int]:
    """(rank, order of the torsion) of a cyclic group."""
    if cell == "$0$":
        return (0, 1)
    if cell == r"$\mathbb{Z}$":
        return (1, 1)
    m = re.fullmatch(r"\$\\mathbb\{Z\}/(\d+)\$", cell)
    assert m, cell
    return (0, int(m[1]))


def test_phases_from_bordism() -> None:
    for name in ("Spin", "Pin$^+$", "Pin$^-$"):
        bordism = [group(c) for c in row(name, TEXT)]
        phases = [group(c) for c in row(f"phases, {name}", TEXT)]
        assert len(bordism) == 7 and len(phases) == 6
        for n, phase in enumerate(phases):
            assert phase == (bordism[n + 1][0], bordism[n][1])


def test_euler_number_of_the_k3_surface() -> None:
    """The flux of a K3 surface without a point is p_1/2 = 3 sign / 2 = -24."""
    signature = -16
    assert 3 * signature // 2 == -24
