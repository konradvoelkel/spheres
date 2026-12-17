"""Writes progress-charts.html from build/progress-counts.json (count.py) and lean-history.json: one self-contained page.

uv run python research/progress-charts/draw.py
"""

from __future__ import annotations

import json
from collections import defaultdict
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent

# id, name, theory, cell template, what the columns are, what the rows are, goal, why this goal
ATLASES: list[tuple[str, ...]] = [
    (
        "classical_stable",
        "Classical, stable",
        "classical",
        "π<sub>{x}</sub><sup>s</sup>",
        "stem",
        "",
        "stems 0 to 128",
        "Your choice. Known today: all stems to 84, and 87 to 90.",
    ),
    (
        "classical_unstable",
        "Classical, unstable",
        "classical",
        "π<sub>{x+y}</sub>(S<sup>{y}</sup>)",
        "stem",
        "spheres Sⁿ, n = 2 on top",
        "stems 0 to 64, n ≥ 2",
        "Twice as far as today (31). Beyond that most values are only at some primes.",
    ),
    (
        "etale",
        "Étale (ℓ-adic)",
        "etale",
        "π<sub>{x+y}</sub>((S<sup>{y}</sup>)<sup>∧</sup><sub>ℓ</sub>)",
        "stem",
        "spheres Sⁿ, n = 2 on top",
        "stems 0 to 64, n ≥ 2",
        "The same as the classical one: its values are the ℓ-completions of the classical ones.",
    ),
    (
        "motivic_stable",
        "Motivic, stable",
        "motivic",
        "π<sub>{x},{y}</sub>(𝟙)",
        "stem",
        "weights w, w = 0 at the bottom",
        "0 ≤ w ≤ s ≤ 32, over every perfect field",
        "For w > s the group is 0 (Morel). Over every field only the line w = s is known today.",
    ),
    (
        "motivic_unstable",
        "Motivic, unstable",
        "motivic",
        "π<sub>{p+x+b-q},{b}</sub>(S<sup>{p},{q}</sup>)",
        "stem",
        "",
        "S^{p,q} with p ≤ 8, q ≤ 4; stems m 0 to 8",
        "Small, because every stem has 195 groups. Morel's theorem gives most of stem 0.",
    ),
    (
        "eta_periodic",
        "Motivic, η inverted",
        "motivic",
        "π<sub>{x}</sub>(𝟙[η⁻¹])",
        "stem",
        "",
        "stems 0 to 128",
        "The same as classical stable: the formula is known for every stem, but it contains the classical stem.",
    ),
    (
        "c2_stable",
        "C₂-equivariant, stable",
        "c2",
        "π<sup>C₂</sup><sub>{x},{y}</sub>",
        "stem",
        "weights w, w = 0 at the bottom",
        "0 ≤ w ≤ s ≤ 32",
        "The same as the motivic one, so that the two can be compared.",
    ),
    (
        "c2_unstable",
        "C₂-equivariant, unstable",
        "c2",
        "π<sup>C₂</sup><sub>{p+x+b-q},{b}</sub>(S<sup>{p},{q}</sup>)",
        "stem",
        "",
        "S^{p,q} with p ≤ 8, q ≤ 4; stems m 0 to 8",
        "The same as the motivic one.",
    ),
    (
        "classical_su",
        "Special unitary groups",
        "classical",
        "π<sub>{x}</sub>(SU({y}))",
        "degree",
        "SU(n), n = 2 on top",
        "degrees 3 to 32",
        "The tables end at degree 23.",
    ),
    (
        "classical_so",
        "Rotation groups",
        "classical",
        "π<sub>{x}</sub>(SO({y}))",
        "degree",
        "SO(n), n = 3 on top",
        "degrees 1 to 32, n ≥ 3",
        "The same length as SU(n).",
    ),
    (
        "classical_sp",
        "Symplectic groups",
        "classical",
        "π<sub>{x}</sub>(Sp({y}))",
        "degree",
        "Sp(n), n = 1 on top",
        "degrees 3 to 32",
        "The same length as SU(n).",
    ),
]
KEYS = ["id", "name", "theory", "cell", "column", "rows_are", "goal", "why"]


def grid_rows(rec: dict[str, Any]) -> list[list[Any]]:
    """Cells as rows [y..., first x, letters], a compact form for the page."""
    four = len(rec["axes"]) == 4
    rows: dict[tuple[int, ...], list[tuple[int, str]]] = defaultdict(list)
    for *at, letter in rec["cells"]:
        if four:  # p, q, m, b: a row is a weight b on a sphere
            p, q, m, b = at
            rows[p, q, b].append((m, letter))
        else:
            rows[tuple(at[1:])].append((at[0], letter))
    out = []
    for y, cells in sorted(rows.items()):
        cells.sort()
        x0 = cells[0][0]
        assert [c[0] for c in cells] == list(range(x0, x0 + len(cells)))
        out.append([*y, x0, "".join(c[1] for c in cells)])
    return out


def main() -> None:
    build = HERE.parents[1] / "build"
    counts = json.loads((build / "progress-counts.json").read_text())
    history = json.loads((HERE / "lean-history.json").read_text())
    data = {
        "atlases": [
            {
                **dict(zip(KEYS, a, strict=True)),
                "counts": counts["atlases"][a[0]]["counts"],
                "lean": counts["atlases"][a[0]]["lean"],
                "rows": grid_rows(counts["atlases"][a[0]]),
            }
            for a in ATLASES
        ],
        "history": history,
    }
    page = (HERE / "template.html").read_text()
    blob = json.dumps(data, ensure_ascii=False, separators=(",", ":"))
    (HERE / "progress-charts.html").write_text(
        page.replace("/*DATA*/null", blob.replace("</", "<\\/"))
    )


if __name__ == "__main__":
    main()
