"""Groups that Baer's last pages leave between two, settled by a comparison.

research/unstable-groups-plan.md §8. `scripts/stems/unstable_groups.py` lists
the groups that the last page of one sphere allows. Here a cell is compared with
a group that is known: that of a later sphere, the stable one, or that of an
earlier sphere. The suspension is a homomorphism that respects the filtration
and is known on the last page; a choice of the unknown doublings stays only if
such a homomorphism exists. On S^3 no element has order 8 (James 1957).

    uv run python scripts/tables/unstable_comparison.py DIR [--write FILE]

DIR holds the tables of our own programs (`unstable_own`); to compare, it can
be Baer's unpacked archive adams-ehp-v1.0.0 (doi 10.5281/zenodo.22820890).
Prints for each cell the groups before and after, and for each differential
longer than d_8 that the degrees allow, what excludes it: a map
under which its target stays nonzero, or a reason why its sources are cycles.
--write saves the pages the test uses.
"""

import argparse
import csv
import json
from collections import defaultdict
from collections.abc import Iterable, Iterator, Mapping, Set
from itertools import combinations, product
from pathlib import Path
from typing import TypedDict

import unstable_groups as ug
from unstable_own import last_page

type Cell = tuple[int, int]
type Row = dict[str, str]


class Case(TypedDict):
    """One comparison: the last page of a cell and, unless the exponent of S^3
    decides, that of the known group with the map between the two."""

    page: dict[str, list[str]]
    other: dict[str, list[str]]
    h0: dict[str, list[str]]
    suspension: dict[str, list[str]]


# (n, s): the sphere whose group is known, and that group as exponents of 2;
# n + s + 2 stands for the stable group, 0 for the exponent of S^3
STABLE = {
    37: (1, 1),
    38: (2, 1),
    43: (3,),
    45: (4, 1, 1, 1),
    49: (1, 1),
}
CELLS: dict[Cell, tuple[int, ug.Partition]] = {
    (3, 41): (0, ()),
    (3, 45): (0, ()),
    **{
        (n, s): (s + 2, STABLE[s])
        for s, spheres in {
            37: (30, 31, 32),
            38: (30, 31, 32, 33),
            43: (15, 16, 17, 35, 37),
            45: (9,),
            49: (37, 38, 42, 43),
        }.items()
        for n in spheres
    },
    **{(n, 44): (17, (3,)) for n in (19, 21, 30, 34)},
    (10, 37): (7, (1, 1, 1)),
    (9, 37): (10, (1,) * 5),
    (11, 37): (10, (1,) * 5),
    (21, 37): (10, (1,) * 5),
    (11, 36): (9, (1, 1)),
    (10, 36): (11, (1,) * 4),
}
# the 2-primary stable stems whose last page is used below: log of the order
STEMS = {
    20: 3,
    25: 2,
    26: 2,
    27: 3,
    28: 1,
    35: 5,
    36: 1,
    37: 2,
    38: 3,
    40: 7,
    41: 5,
    42: 5,
    43: 3,
    44: 3,
    45: 7,
    48: 6,
    49: 2,
}
# the same for groups π_{n+s}(S^n) that are known from elsewhere, by (n, s)
UNSTABLE = {(3, 25): 5, (19, 27): 5, (21, 26): 5, (21, 27): 5}
# a class that is a product of two permanent cycles, the second of them stable
PRODUCTS = {"3_45_9": ("3_25_5", "28_20_4")}


def presentations(page: ug.Page, h0: ug.Doubling) -> set[tuple[int, ...]]:
    """All choices of the doublings, as `Group.twice`, up to a change of basis
    that keeps the classes."""
    pos = {
        x: i
        for i, x in enumerate(
            x for f in sorted(page, reverse=True) for x in page[f]
        )
    }
    level: set[tuple[int, ...]] = {()}
    for f in sorted(page, reverse=True):
        deep = sum(len(page[g]) for g in page if g >= f + 2)
        new = set()
        for twice in level:
            doubles = ug.Group(twice).span(twice)
            free = [i for i in range(deep) if i not in doubles]
            hidden = [
                sum(b << i for b, i in zip(bits, free, strict=True))
                for bits in product((0, 1), repeat=len(free))
            ]
            seen = [sum(1 << pos[y] for y in h0.get(x, ())) for x in page[f]]
            new |= {
                twice + rows
                for rows in product(*([x | a for a in hidden] for x in seen))
            }
        level = new
    return level


def maps(
    a: tuple[int, ...],
    b: tuple[int, ...],
    choices: list[list[int]],
) -> bool:
    """Is there a homomorphism from the group a to the group b that takes the
    i-th generator to one of choices[i]?"""
    source, target = ug.Group(a), ug.Group(b)
    images: list[int] = []

    def value(bits: int) -> int:
        out = 0
        for i, y in enumerate(images):
            if bits >> i & 1:
                out = target.add(out, y)
        return out

    def extend(i: int) -> bool:
        if i == len(source.twice):
            return True
        want = value(source.twice[i])
        for y in choices[i]:
            if target.double(y) == want:
                images.append(y)
                if extend(i + 1):
                    return True
                images.pop()
        return False

    return extend(0)


def filtered(page: Mapping[str, list[str]]) -> dict[int, list[str]]:
    return {int(f): names for f, names in page.items()}


def compare(
    cell: Cell, case: Case
) -> tuple[Set[ug.Partition], Set[ug.Partition]]:
    """The groups the page allows, and those that the comparison leaves."""
    m, known = CELLS[cell]
    page = filtered(case["page"])
    mine = presentations(page, case["h0"])
    before = {ug.Group(t).partition() for t in mine}
    if m == 0:
        return before, {p for p in before if max(p) <= 2}
    other = filtered(case["other"])
    theirs = [
        t
        for t in presentations(other, case["h0"])
        if ug.Group(t).partition() == known
    ]
    up = m > cell[0]
    low, high = (page, other) if up else (other, page)
    place = {
        x: i
        for i, x in enumerate(
            x for f in sorted(high, reverse=True) for x in high[f]
        )
    }
    after: set[ug.Partition] = set()
    for t in mine:
        group = ug.Group(t).partition()
        if group in after:
            continue
        for u in theirs:
            a, b = (t, u) if up else (u, t)
            target = ug.Group(b)
            choices = []
            for f in sorted(low, reverse=True):
                deeper = sum(len(high[g]) for g in high if g > f)
                for x in low[f]:
                    seen = sum(
                        1 << place[y] for y in case["suspension"].get(x, ())
                    )
                    choices.append(
                        [target.add(seen, h) for h in range(1 << deeper)]
                    )
            if maps(a, b, choices):
                after.add(group)
                break
    return before, after


class Data:
    """The last page with the maps on it."""

    def __init__(self, chart: Iterable[Row]) -> None:
        self.row: dict[str, Row] = {}
        self.cells: dict[Cell, list[str]] = defaultdict(list)
        for r in chart:
            self.row[r["name"]] = r
            self.cells[int(r["n"]), int(r["stem"])].append(r["name"])

    def degree(self, x: str) -> tuple[int, int, int]:
        r = self.row[x]
        return int(r["n"]), int(r["stem"]), int(r["Adams filtration"])

    def image(self, v: Iterable[str], column: str) -> set[str]:
        """The image of a sum of classes under one of the published maps."""
        out: set[str] = set()
        for x in v:
            if t := self.row[x][column]:
                out ^= set(t.split(";"))
        if missing := out - self.row.keys():
            msg = f"not on the last page: {missing}"
            raise ValueError(msg)
        return out

    def suspend(self, v: Iterable[str], times: int) -> set[str]:
        w = set(v)
        for _ in range(times):
            w = self.image(w, "E")
        return w

    def page(self, cell: Cell) -> dict[str, list[str]]:
        out: dict[str, list[str]] = defaultdict(list)
        for x in self.cells[cell]:
            out[str(self.degree(x)[2])].append(x)
        return dict(out)

    def case(self, cell: Cell) -> Case:
        n, s = cell
        m = CELLS[cell][0]
        names = self.cells[cell] + (self.cells[m, s] if m else [])
        low = min(m, n)
        return {
            "page": self.page(cell),
            "other": self.page((m, s)) if m else {},
            "h0": {
                x: t.split(";") for x in names if (t := self.row[x]["h0target"])
            },
            "suspension": {
                x: sorted(v)
                for x in (self.cells[low, s] if m else [])
                if (v := self.suspend([x], abs(m - n)))
            },
        }

    def long(self, cell: Cell) -> Iterator[tuple[str, str, int, int]]:
        """The places of the differentials d_r, r > 8, that the degrees allow
        out of the cell and into it: source, target, r, sphere."""
        n, s = cell
        for t in (s, s + 1):
            for x, y in product(self.cells[n, t], self.cells[n, t - 1]):
                r = self.degree(y)[2] - self.degree(x)[2]
                if r > 8:
                    yield x, y, r, n

    def witness(self, v: Set[str]) -> str:
        """A map under which this sum of classes stays nonzero on a last page
        that has exactly the order of the known group: the suspension to the
        stable stem, or James's map H and then that. Empty if there is none."""
        n, s, _ = self.degree(next(iter(v)))
        if s in STEMS and self.suspend(v, max(0, s + 2 - n)):
            return f"stable stem {s}"
        if w := self.image(v, "H"):
            m, t, _ = self.degree(next(iter(w)))
            if (m, t) in UNSTABLE:
                return f"H, stem {t} of S^{m}"
            if t in STEMS and self.suspend(w, max(0, t + 2 - m)):
                return f"H, stable stem {t}"
        return ""

    def cycle(self, x: str) -> str:
        """Why the class x carries no differential longer than d_8: it is a
        product of permanent cycles, or h0 times one, or it is suspended from a
        class that has no such differential for degree reasons."""
        n, s, f = self.degree(x)
        for y in self.cells[n, s]:
            if y in PRODUCTS and x in (y, self.row[y]["h0target"]):
                return "product"
        for m in range(n - 1, 1, -1):
            last = max(
                (self.degree(y)[2] for y in self.cells[m, s - 1]), default=0
            )
            below = [y for y in self.cells[m, s] if self.degree(y)[2] == f]
            if last <= f + 8 and any(
                self.suspend(v, n - m) == {x}
                for k in range(1, len(below) + 1)
                for v in combinations(below, k)
            ):
                return f"from S^{m}"
        return ""

    def check_orders(self) -> None:
        """The last page has the order of the known groups in the stems used."""
        for s, log in STEMS.items():
            assert len(self.cells[s + 2, s]) == log, s
        for cell, log in UNSTABLE.items():
            assert len(self.cells[cell]) == log, cell

    def check_products(self, folder: Path) -> None:
        """The products of PRODUCTS are in the table of compositions (the
        places have dimension 1 on E_2), and their factors lie on last pages
        without a longer differential."""
        his = folder / "data" / "compositions.csv"
        for x, (a, b) in PRODUCTS.items():
            y, z = a.split("_"), b.split("_")
            want = (a, b, x) if his.exists() else (*y, "0", *z[1:], "0", "0")
            path = his if his.exists() else folder / "compositions.csv"
            with path.open() as file:
                assert any(tuple(r) == want for r in csv.reader(file)), x
        for a, b in PRODUCTS.values():
            n, s, _ = self.degree(a)
            m, t, _ = self.degree(b)
            assert (n, s) in UNSTABLE
            assert m == n + s >= t + 2
            assert t in STEMS


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("dir", type=Path)
    parser.add_argument("--write", type=Path)
    args = parser.parse_args()
    data = Data(last_page(args.dir))
    data.check_orders()
    data.check_products(args.dir)
    cases = {cell: data.case(cell) for cell in sorted(CELLS)}
    for cell, case in cases.items():
        before, after = compare(cell, case)
        print(*cell, *sorted(before), "->", *sorted(after))
        targets: dict[tuple[int, int], set[str]] = defaultdict(set)
        sources: dict[tuple[int, int], set[str]] = defaultdict(set)
        for x, y, _, _ in data.long(cell):
            targets[data.degree(y)[1:]].add(y)
            sources[data.degree(y)[1:]].add(x)
        for (s, f), found in sorted(targets.items()):
            for k in range(1, len(found) + 1):
                for v in combinations(sorted(found), k):
                    why = {data.cycle(x) for x in sources[s, f]}
                    w = data.witness(set(v)) or (
                        "NOT EXCLUDED"
                        if "" in why
                        else "sources: " + ", ".join(sorted(why))
                    )
                    print(f"    into stem {s}, filtration {f}: {w}")
    if args.write:
        text = {f"{n},{s}": case for (n, s), case in cases.items()}
        args.write.write_text(json.dumps(text, separators=(",", ":")) + "\n")


if __name__ == "__main__":
    main()
