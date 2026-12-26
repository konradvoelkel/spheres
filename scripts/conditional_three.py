"""The table behind the conditional theorem on the 3-primary stems 109 to 158, from the orders of the atlas and the list of differentials.

    uv run python scripts/conditional_three.py [--write]

Reads data/ext/adams-novikov-3.json (the Adams-Novikov E_2 term at 3 from filtration 2 on; line 1 is the image of J) and
research/conditional-three-primary.csv (the differentials with a reason and a source for each). Writes
lean/AtlasOfSpheres/Theory/Conditional/ThreePrimaryTable.lean, or without --write compares it.

In the CSV a, b, x, eta stand for alpha, beta and the classes of Ravenel's tables, b3/2 for beta_{3/2}. kind: print (the differential itself), multiple
(times permanent cycles), division (the differential of a multiple is known), product rule, rank rule; permanent (rank 0, the class is a permanent cycle); lift
(the classes left there are detected by elements of order 3)."""

import argparse
import csv
import json
import sys
import textwrap
from pathlib import Path
from typing import NamedTuple

ROOT = Path(__file__).resolve().parents[1]
TABLE = ROOT / "data/ext/adams-novikov-3.json"
REASONS = ROOT / "research/conditional-three-primary.csv"
OUT = ROOT / "lean/AtlasOfSpheres/Theory/Conditional/ThreePrimaryTable.lean"

FIRST, LAST = 109, 158
Place = tuple[int, int]


class Plan(NamedTuple):
    stem: int
    cyclic: int
    k: int
    m: int
    lifts: list[int]


def image_of_j(stem: int) -> int:
    """The length of the 3-primary image of J: 1 plus the exponent of 3 in k in the stem 4k - 1, else 0."""
    if stem % 4 != 3:
        return 0
    k, length = (stem + 1) // 4, 1
    while k % 3 == 0:
        k, length = k // 3, length + 1
    return length


def page_two() -> dict[Place, list[int]]:
    """The exponents of the group at each place of the stems FIRST - 1 to LAST + 1."""
    data = json.loads(TABLE.read_text(encoding="utf-8"))
    q = data["q"]
    assert data["complete_to_stem"] > LAST
    out = {
        (q * t - s, s): exponents
        for s, t, exponents in data["groups"]
        if FIRST - 1 <= q * t - s <= LAST + 1
    }
    for n in range(FIRST - 1, LAST + 2):
        if image_of_j(n):
            assert (n, 1) not in out
            out[n, 1] = [image_of_j(n)]
    return dict(sorted(out.items()))


class Table:
    def __init__(self) -> None:
        self.groups = page_two()
        self.ranks: dict[tuple[int, int, int], int] = {}
        self.zeros: list[tuple[int, int, int]] = []
        self.lifts: dict[int, list[int]] = {}
        with REASONS.open(encoding="utf-8") as f:
            for row in csv.DictReader(f):
                n, s = int(row["stem"]), int(row["s"])
                if row["kind"] == "lift":
                    self.lifts.setdefault(n, []).append(s)
                elif int(row["rank"]):
                    self.ranks[int(row["r"]), n, s] = int(row["rank"])
                else:
                    self.zeros.append((int(row["r"]), n, s))

    def left(self, place: Place) -> int:
        """What survives: the length on page 2 less the ranks of the differentials out of the place and into it."""
        gone = sum(
            k
            for (r, n, s), k in self.ranks.items()
            if place in ((n, s), (n - 1, s + r))
        )
        return sum(self.groups.get(place, [])) - gone

    def not_killed(self) -> list[Place]:
        """The places from filtration 2 on where 3 does not kill page 2."""
        return [
            x
            for x, e in self.groups.items()
            if x[1] > 1 and max(e, default=0) > 1
        ]

    def plan(self, stem: int) -> Plan:
        left = {s: self.left((stem, s)) for n, s in self.groups if n == stem}
        assert min(left.values(), default=0) >= 0
        # the only cyclic group of filtration 3 is that of the stem 141
        cyclic = 3 if stem == 141 else 1
        k = left.pop(cyclic, 0)
        return Plan(
            stem, cyclic, k, sum(left.values()), self.lifts.get(stem, [])
        )

    def plans(self) -> list[Plan]:
        return [self.plan(n) for n in range(FIRST, LAST + 1)]


def lean_list(name: str, kind: str, doc: str, entries: list[str]) -> str:
    body = textwrap.fill(
        ", ".join(e.replace(" ", "\0") for e in entries),
        width=97,
        initial_indent="  [",
        subsequent_indent="   ",
        break_long_words=False,
        break_on_hyphens=False,
    ).replace("\0", " ")
    return f"/-- {doc} -/\ndef {name} : {kind} :=\n{body}]\n"


def file(t: Table) -> str:
    plans = t.plans()
    parts = [
        lean_list(
            "lengths3",
            "List ((ℤ × ℤ) × ℕ)",
            "The lengths of the groups on the page $`2` in the stems 108 to 159: (stem, filtration) and\nthe exponent of $`3` in the order. Filtration 1 is the image of $`J`.",
            [f"(({n}, {s}), {sum(e)})" for (n, s), e in t.groups.items()],
        ),
        lean_list(
            "ranks3",
            "List ((ℤ × ℤ × ℤ) × ℕ)",
            "The differentials that are not zero, with sources in the stems 108 to 159: the page, the\nstem and the filtration of the source, and the rank.",
            [
                f"(({r}, {n}, {s}), {k})"
                for (r, n, s), k in sorted(
                    t.ranks.items(), key=lambda x: (x[0][1:], x[0][0])
                )
            ],
        ),
        lean_list(
            "zeros3",
            "List (ℤ × ℤ × ℤ)",
            "The differentials that are assumed to be zero, each on a group of permanent cycles.",
            [f"({r}, {n}, {s})" for r, n, s in t.zeros],
        ),
        lean_list(
            "notKilled3",
            "List (ℤ × ℤ)",
            "The places from filtration 2 on where the page $`2` is not killed by $`3`.",
            [f"({n}, {s})" for n, s in t.not_killed()],
        ),
        lean_list(
            "plans3",
            "List StemPlan",
            "How each stem is read: the stem, the filtration of the cyclic summand and its length, the\nnumber of summands $`\\mathbb{Z}/3` above it, and the filtrations with an input on extensions.",
            [f"⟨{p.stem}, {p.cyclic}, {p.k}, {p.m}, {p.lifts}⟩" for p in plans],
        ),
    ]
    return (
        """import AtlasOfSpheres.Theory.Conditional.RankTable

/-!
# The table for the 3-primary stems 109 to 158

*Generated by `scripts/conditional_three.py`; do not edit.* The orders are those of
`data/ext/adams-novikov-3.json`, with the image of $`J` in filtration 1; the differentials are those
of `research/conditional-three-primary.csv`, where each has its reason and its source. The theorem
and what it assumes are in `ThreePrimaryRange.lean`.

## Generality

Data only. The numbers in `plans3` are a computation from the other lists, and Lean checks it.
-/

namespace AtlasOfSpheres.Conditional

"""
        + "\n".join(parts)
        + "\nend AtlasOfSpheres.Conditional\n"
    )


def main() -> int:
    ap = argparse.ArgumentParser(description=(__doc__ or "").split("\n")[0])
    ap.add_argument("--write", action="store_true")
    args = ap.parse_args()
    text = file(Table())
    if args.write:
        OUT.write_text(text, encoding="utf-8")
        return 0
    same = OUT.exists() and OUT.read_text(encoding="utf-8") == text
    print("the file is up to date" if same else f"{OUT.name} is out of date")
    return 0 if same else 1


if __name__ == "__main__":
    sys.exit(main())
