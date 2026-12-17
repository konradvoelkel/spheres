"""Writes progress-charts.html from build/progress-counts.json (count.py) and history.json: one self-contained page with every variant.

uv run python research/progress-charts/draw.py
"""

from __future__ import annotations

import json
from collections import defaultdict
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent

# id, name, theory, cell template, horizontal axis, vertical axis, far goal, nearer goal, why this goal
ATLASES: list[tuple[str, ...]] = [
    (
        "classical_stable",
        "Classical, stable",
        "classical",
        "π<sub>{x}</sub><sup>s</sup>",
        "stem k",
        "",
        "stems 0 to 300",
        "stems 0 to 126",
        "Your proposal. It is three times as far as today (stem 90). 126 is the last dimension of the Kervaire problem.",
    ),
    (
        "classical_unstable",
        "Classical, unstable",
        "classical",
        "π<sub>{x+y}</sub>(S<sup>{y}</sup>)",
        "stem k",
        "sphere Sⁿ",
        "stems 0 to 100, n ≥ 2",
        "stems 0 to 32, n ≥ 2",
        "The stable stems are known to 90, so 100 asks nearly the same of every sphere. The tables at the prime 2 end at 32.",
    ),
    (
        "etale",
        "Étale (ℓ-adic)",
        "etale",
        "π<sub>{x+y}</sub>((S<sup>{y}</sup>)<sup>∧</sup><sub>ℓ</sub>)",
        "stem k",
        "sphere Sⁿ",
        "stems 0 to 100, n ≥ 2",
        "stems 0 to 32, n ≥ 2",
        "The same window as the classical one, because its values are the ℓ-completions of the classical ones.",
    ),
    (
        "motivic_stable",
        "Motivic, stable",
        "motivic",
        "π<sub>{x},{y}</sub>(𝟙)",
        "stem s",
        "weight w",
        "0 ≤ w ≤ s ≤ 100, over every perfect field",
        "0 ≤ w ≤ s ≤ 30",
        "For w > s the group is 0 (Morel). Over ℂ at the prime 2 much is known in this range; over every field only the line w = s.",
    ),
    (
        "motivic_unstable",
        "Motivic, unstable",
        "motivic",
        "π<sub>{p+x+b-q},{b}</sub>(S<sup>{p},{q}</sup>)",
        "stem m",
        "weight b",
        "S^{p,q} with p ≤ 10, q ≤ 5; stems m 0 to 19",
        "p ≤ 8, q ≤ 4; stems m 0 to 4",
        "Toda's range of 1962 (stems up to 19), but over every perfect field.",
    ),
    (
        "eta_periodic",
        "Motivic, η inverted",
        "motivic",
        "π<sub>{x}</sub>(𝟙[η⁻¹])",
        "stem m",
        "",
        "stems 0 to 300",
        "stems 0 to 126",
        "As long as the classical stable goal: the formula is known for every m, but it contains the classical stem.",
    ),
    (
        "c2_stable",
        "C₂-equivariant, stable",
        "c2",
        "π<sup>C₂</sup><sub>{x},{y}</sub>",
        "stem s",
        "weight w",
        "0 ≤ w ≤ s ≤ 100",
        "0 ≤ w ≤ s ≤ 30",
        "The same window as the motivic one, so that the two can be compared.",
    ),
    (
        "c2_unstable",
        "C₂-equivariant, unstable",
        "c2",
        "π<sup>C₂</sup><sub>{p+x+b-q},{b}</sub>(S<sup>{p},{q}</sup>)",
        "stem m",
        "weight b",
        "S^{p,q} with p ≤ 10, q ≤ 5; stems m 0 to 19",
        "p ≤ 8, q ≤ 4; stems m 0 to 4",
        "The same window as the motivic one: Toda's range with a C₂-action.",
    ),
    (
        "classical_su",
        "Special unitary groups",
        "classical",
        "π<sub>{x}</sub>(SU({y}))",
        "degree i",
        "SU(n)",
        "degrees 3 to 50",
        "degrees 3 to 23",
        "The tables end at degree 23; 50 is about twice as far.",
    ),
    (
        "classical_so",
        "Rotation groups",
        "classical",
        "π<sub>{x}</sub>(SO({y}))",
        "degree i",
        "SO(n)",
        "degrees 1 to 50, n ≥ 3",
        "degrees 1 to 23, n ≥ 3",
        "The same length as SU(n).",
    ),
    (
        "classical_sp",
        "Symplectic groups",
        "classical",
        "π<sub>{x}</sub>(Sp({y}))",
        "degree i",
        "Sp(n)",
        "degrees 3 to 50",
        "degrees 3 to 23",
        "The same length as SU(n).",
    ),
]
KEYS = [
    "id",
    "name",
    "theory",
    "cell",
    "xlabel",
    "ylabel",
    "far",
    "near",
    "why",
]  # names of the fields above


def grid_rows(rec: dict[str, Any]) -> list[list[Any]]:
    """Cells as rows [y..., first x, letters, how many of them are in the nearer goal]."""
    axes = rec["axes"]
    four = len(axes) == 4
    rows: dict[tuple[int, ...], list[tuple[int, str, int]]] = defaultdict(list)
    for *at, letter, near in rec["cells"]:
        if four:  # p, q, m, b: a row is a weight b on a sphere
            p, q, m, b = at
            rows[p, q, b].append((m, letter, near))
        else:
            rows[tuple(at[1:])].append((at[0], letter, near))
    out = []
    for y, cells in sorted(rows.items()):
        cells.sort()
        x0 = cells[0][0]
        assert [c[0] for c in cells] == list(range(x0, x0 + len(cells)))
        n = sum(c[2] for c in cells)
        assert all(c[2] for c in cells[:n])
        out.append([*y, x0, "".join(c[1] for c in cells), n])
    return out


def main() -> None:
    counts = json.loads(
        (HERE.parents[1] / "build" / "progress-counts.json").read_text()
    )
    history = json.loads((HERE / "history.json").read_text())
    data = {
        "leanStatements": counts["lean_statements"],
        "atlases": [
            {
                **dict(zip(KEYS, a, strict=True)),
                "counts": {
                    g: counts["atlases"][a[0]][g] for g in ("far", "near")
                },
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
