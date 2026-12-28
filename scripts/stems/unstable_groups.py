"""The groups that the last pages allow for the 2-primary π_{n+s}(S^n).

research/unstable-groups-plan.md, stage 2. From the page after d_8 one reads the quotients E^f = F^f / F^{f+1} of the Adams
filtration and h0: E^f → E^{f+1}, which is doubling, since composition with 2 on
the right doubles. `possible` lists every abelian group with such a filtration.
Every group that can occur is on the list; not every one on it has to occur.

    uv run python scripts/stems/unstable_groups.py DIR

DIR holds the tables of our own programs (`unstable_own`); to compare, it can
be Baer's unpacked archive adams-ehp-v1.0.0 (doi 10.5281/zenodo.22820890).
Prints a cell a line: n, stem, the groups as lists of exponents of 2; a line
with "at least" was too large to list and only sampled. Cells with an open
differential are left out.
"""

import random
import sys
from collections import defaultdict
from collections.abc import Iterable, Mapping
from itertools import pairwise, product
from pathlib import Path

from unstable_own import last_page

type Partition = tuple[int, ...]
# filtration -> names of a basis; name -> names whose sum is h0 times it
type Page = Mapping[int, list[str]]
type Doubling = Mapping[str, Iterable[str]]

CAP = 3000  # groups built at most before sampling
SAMPLES = 150


class Group:
    """Generators e_0, e_1, …; 2e_i is the sum of the e_j in the bits of
    twice[i], all with j < i. Elements are sums of different e_i: bit sets."""

    def __init__(self, twice: tuple[int, ...]) -> None:
        self.twice = twice

    def add(self, a: int, b: int) -> int:
        while b:
            a, both = a ^ b, a & b
            b = self.double(both)
        return a

    def double(self, a: int) -> int:
        out = 0
        while a:
            i = a.bit_length() - 1
            a ^= 1 << i
            out = self.add(out, self.twice[i])
        return out

    def span(self, gens: Iterable[int]) -> dict[int, int]:
        """The subgroup, by its elements with different leading bits."""
        basis: dict[int, int] = {}
        todo = list(gens)
        while todo:
            v = todo.pop()
            while v:
                p = v.bit_length() - 1
                if p not in basis:
                    basis[p] = v
                    todo.append(self.double(v))
                    break
                v = self.add(v, basis[p])
        return basis

    def partition(self) -> Partition:
        sizes = [len(self.twice)]
        gens = [1 << i for i in range(sizes[0])]
        while sizes[-1]:
            gens = list(self.span(self.double(g) for g in gens).values())
            sizes.append(len(gens))
        ranks = [a - b for a, b in pairwise(sizes)]
        return tuple(
            sum(r > i for r in ranks) for i in range(ranks[0] if ranks else 0)
        )


def possible(
    page: Page, h0: Doubling, cap: int = CAP
) -> tuple[set[Partition], bool]:
    """The possible groups, and whether these are all of them.

    From the top filtration down: F^f is an extension of E^f by A = F^{f+1},
    given by 2x = a in A for each x of a basis; a is h0 x modulo F^{f+2} and
    counts only modulo 2A.
    """
    pos = _positions(page)
    level: set[tuple[int, ...]] = {()}
    for f in sorted(page, reverse=True):
        deep = sum(len(page[g]) for g in page if g >= f + 2)
        new: set[tuple[int, ...]] = set()
        for twice in level:
            doubles = Group(twice).span(twice)
            free = [i for i in range(deep) if i not in doubles]
            if len(new) + 2 ** (len(free) * len(page[f])) > cap:
                return _sampled(page, h0), False
            hidden = [
                sum(b << i for b, i in zip(bits, free, strict=True))
                for bits in product((0, 1), repeat=len(free))
            ]
            new.update(
                twice + rows
                for rows in product(
                    *([_seen(x, h0, pos) | a for a in hidden] for x in page[f])
                )
            )
        level = new
    return {Group(twice).partition() for twice in level}, True


def _positions(page: Page) -> dict[str, int]:
    names = [x for f in sorted(page, reverse=True) for x in page[f]]
    return {x: i for i, x in enumerate(names)}


def _seen(x: str, h0: Doubling, pos: Mapping[str, int]) -> int:
    return sum(1 << pos[y] for y in h0.get(x, ()))


def _sampled(page: Page, h0: Doubling) -> set[Partition]:
    """Some of the possible groups: random choices of the hidden part."""
    rng = random.Random(1)
    pos = _positions(page)
    out = set()
    for trial in range(SAMPLES):
        p = (0, 0.15, 0.5)[trial % 3]
        twice = []
        for f in sorted(page, reverse=True):
            deep = sum(len(page[g]) for g in page if g >= f + 2)
            twice += [
                _seen(x, h0, pos)
                | sum(1 << i for i in range(deep) if rng.random() < p)
                for x in page[f]
            ]
        out.add(Group(tuple(twice)).partition())
    return out


def read(
    chart: Iterable[Mapping[str, str]], top_stem: int = 50
) -> tuple[dict[tuple[int, int], dict[int, list[str]]], dict[str, list[str]]]:
    """The cells (n, s) without an open differential, s > 0, up to the first
    stable one, and h0. The cells s = n - 1, n even, are infinite: left out."""
    cells: dict[tuple[int, int], dict[int, list[str]]] = defaultdict(
        lambda: defaultdict(list)
    )
    h0 = {}
    unsure = set()
    for row in chart:
        n, s = int(row["n"]), int(row["stem"])
        if row["nulldif"]:  # noted at the source; it may hit stem s - 1
            unsure |= {(n, s), (n, s - 1)}
        if row.get("doubtful") or row["h0target"] == "?":
            unsure.add((n, s))
            continue
        if n < 2 or not 0 < s <= top_stem or n > s + 2:
            continue
        if n % 2 == 0 and s == n - 1:
            continue
        cells[n, s][int(row["Adams filtration"])].append(row["name"])
        if row["h0target"]:
            h0[row["name"]] = row["h0target"].split(";")
    return {k: dict(v) for k, v in cells.items() if k not in unsure}, h0


def main() -> None:
    cells, h0 = read(last_page(Path(sys.argv[1])))
    for (n, s), page in sorted(cells.items()):
        groups, complete = possible(page, h0)
        text = " or ".join(str(list(g)) for g in sorted(groups))
        print(n, s, text if complete else f"at least {text}")


if __name__ == "__main__":
    main()
