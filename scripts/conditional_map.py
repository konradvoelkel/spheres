"""Compares the rows for S -> S/2 of Lin, Wang and Xu with the map on Ext, computed from their relations (Zenodo 14875701).

    uv run python scripts/conditional_map.py FOLDER

FOLDER holds the files of conditional_stems.py and S0_ and C2_AdamsE2_basis.csv and _relations.csv. In the conditional theorems a row of jump 0 says that
the target is the image of the class on page 2 (`MapRows.row` in lean/AtlasOfSpheres/Theory/Conditional/MapOfStems.lean). The data set has no table of this map.
It sends a class to its product with the bottom cell of S/2, and the relations (a Groebner basis) bring that into the basis. For the stems with complete rows:
a row of jump 0 has this image as its target, and for a row with a jump the image is zero or hit."""

import argparse
import sys
from collections import Counter, defaultdict
from pathlib import Path

from conditional_stems import LAST, Data, Stem, rank, read

Monomial = tuple[
    tuple[tuple[int, int], ...], int
]  # powers of generators; the cell of S/2
Relation = tuple[Monomial, list[Monomial]]
BOTTOM = 0


def monomial(text: str, *, module: bool) -> Monomial:
    numbers = [int(x) for x in text.split(",")] if text else []
    cell = numbers.pop() if module else BOTTOM
    return tuple(zip(numbers[::2], numbers[1::2], strict=True)), cell


def basis(
    path: Path, *, module: bool
) -> dict[tuple[int, int], dict[str, Monomial]]:
    out: dict[tuple[int, int], dict[str, Monomial]] = defaultdict(dict)
    for r in read(path):
        out[int(r["stem"]), int(r["s"])][r["index"]] = monomial(
            r["mon"], module=module
        )
    return out


def relations(path: Path, *, module: bool) -> dict[int, list[Relation]]:
    """The relations by the last generator of their leading term, -1 if it is a cell alone."""
    out: dict[int, list[Relation]] = defaultdict(list)
    for r in read(path):
        if int(r["stem"]) <= LAST:
            head, *tail = (
                monomial(t, module=module) for t in r["rel"].split(";")
            )
            out[max((g for g, _ in head[0]), default=-1)].append((head, tail))
    return out


class Reduction:
    def __init__(self, folder: Path) -> None:
        self.ring = relations(folder / "S0_AdamsE2_relations.csv", module=False)
        self.module = relations(
            folder / "C2_AdamsE2_relations.csv", module=True
        )

    def step(self, x: Monomial) -> list[Monomial] | None:
        """The other terms, if a leading term divides."""
        powers, cell = dict(x[0]), x[1]
        for key in [*powers, -1]:
            for table, module in ((self.ring, False), (self.module, True)):
                for (head, at), tail in table.get(key, []):
                    if module and at != cell:
                        continue
                    if any(powers.get(g, 0) < e for g, e in head):
                        continue
                    out = []
                    for term, to in tail:
                        m = Counter(powers)
                        m.subtract(dict(head))
                        m.update(dict(term))
                        left = tuple(sorted((g, e) for g, e in m.items() if e))
                        out.append((left, to if module else cell))
                    return out
        return None

    def normal_form(self, terms: list[Monomial]) -> set[Monomial]:
        todo, done = Counter(terms), set[Monomial]()
        while todo:
            x, times = todo.popitem()
            if times % 2 == 0:
                continue
            smaller = self.step(x)
            if smaller is None:
                done ^= {x}
            else:
                todo.update(smaller)
        return done


def compare(folder: Path) -> tuple[Counter[str], list[str]]:
    data, reduction = Data(folder), Reduction(folder)
    sphere = basis(folder / "S0_AdamsE2_basis.csv", module=False)
    moore = basis(folder / "C2_AdamsE2_basis.csv", module=True)
    count: Counter[str] = Counter()
    wrong = []
    for n in range(1, LAST + 1):
        if not isinstance(data.stem(n), Stem):
            continue
        for x in data.i[n]:
            if x.level <= 5000:
                continue
            number = {m: k for k, m in moore[n, x.s].items()}
            image = frozenset(
                number[m]
                for m in reduction.normal_form(
                    [(sphere[n, x.s][b][0], BOTTOM) for b in x.base]
                )
            )
            if x.jump:
                hit = [
                    y.base
                    for y in data.moore[n]
                    if y.s == x.s and y.level < 5000
                ]
                kind, right = "jump", rank([*hit, image]) == rank(hit)
            else:
                kind, right = "jump 0", image == x.diff
            count[kind] += 1
            if not right:
                wrong.append(
                    f"stem {n}, filtration {x.s}, {kind}: image {sorted(image)}"
                )
    return count, wrong


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("folder", type=Path)
    count, wrong = compare(ap.parse_args().folder)
    print(
        f"{count['jump 0']} rows of jump 0, {count['jump']} with a jump, {len(wrong)} do not agree"
    )
    print("\n".join(wrong))
    return 1 if wrong else 0


if __name__ == "__main__":
    sys.exit(main())
