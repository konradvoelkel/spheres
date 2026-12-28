"""Which 2-primary groups π_{n+s}(S^n) their neighbours force.

research/unstable-groups-plan.md, stage 3. Every structure that the last page
allows (`unstable_structures`) is held against the neighbouring cells: the
suspension E, the Hopf invariant H, the Whitehead map P and all compositions
are homomorphisms that raise the filtration by a fixed number and have the
published map as leading term. A structure without such a homomorphism to (or
from) any structure of the neighbour is impossible. Repeated until nothing
changes. Cells with an open differential, or where one after d_8 is not
excluded (`Late`), are left out altogether.

    uv run python scripts/stems/unstable_neighbours.py DIR KNOWN OUT

DIR holds the tables of our own programs (`unstable_own`). To compare: with
--chains CHAINS, DIR and CHAINS are the unpacked archives of Baer's data (doi
10.5281/zenodo.22820890). KNOWN is a JSON list of [n, s, [exponents of 2]]
(n = s + 2 is the stable group). OUT gets, as JSON, the groups still possible in each cell, and which map
excluded how many structures. With --blind only the stable groups are used:
then every group of KNOWN must still be possible.
"""

import argparse
import json
import multiprocessing as mp
import sys
from collections import defaultdict
from functools import cache
from pathlib import Path
from typing import NamedTuple

from unstable_groups import Group, Partition
from unstable_own import OwnPages
from unstable_pages import Basis, Pages, Tri, rref
from unstable_structures import (
    Structure,
    exponent,
    homomorphism,
    structures,
)

TOP = 50  # stems
STABLE = 17  # stems of the classes composed with on the right
PAIRS = 6000  # pairs of structures compared at most for one map
FEW = 12  # structures of a neighbour that may prune while listing

type Cell = tuple[int, int]


class Arrow(NamedTuple):
    """E, H, P; R: composition with `by` on the right; L: on the left."""

    kind: str
    source: Cell
    target: Cell
    by: Basis | None = None


def stable(cell: Cell) -> Cell:
    n, s = cell
    return min(n, s + 2), s


class Last:
    """The cells of the last page, each with its basis, deepest first."""

    def __init__(self, pages: Pages) -> None:
        self.pages = pages
        self.basis = cache(self._basis)
        self.lead = cache(self._lead)

    def _basis(self, cell: Cell) -> list[Basis]:
        tris = sorted(self.pages.cells.get(cell, ()), key=lambda x: -x[2])
        return [(x, i) for x in tris for i in range(len(self.pages.last[x]))]

    def filtrations(self, cell: Cell) -> list[int]:
        return [x[2] for x, _ in self.basis(cell)]

    def vector(self, b: Basis) -> int:
        return self.pages.last[b[0]][b[1]]

    def place(self, x: Tri, v: int) -> int | None:
        """A vector over E_2 at x, over the basis of its cell."""
        c = self.pages.coordinates(x, v)
        if not c:
            return c
        first = self.basis((x[0], x[1])).index((x, 0))
        return c << first

    def send(self, a: Arrow, b: Basis) -> tuple[Tri, int]:
        p = self.pages
        x, v = b[0], self.vector(b)
        if a.by is None:
            return p.apply(a.kind, x, v)
        y, w = a.by[0], self.vector(a.by)
        return p.times(x, v, y, w) if a.kind == "R" else p.times(y, w, x, v)

    def _lead(self, a: Arrow) -> list[int | None]:
        return [self.place(*self.send(a, b)) for b in self.basis(a.source)]

    def h0(self, cell: Cell) -> list[int | None]:
        """Twice each basis element, one filtration up."""
        two = (cell[0] + cell[1], 0, 1), 0
        return self.lead(Arrow("R", cell, cell, two))

    def shift(self, a: Arrow) -> int:
        return a.by[0][2] if a.by else {"E": 0, "H": -1, "P": 2}[a.kind]


class Late:
    """Differentials d_r with r ≥ 9: `left` holds the pairs (source, target) of
    tridegrees between which one is not excluded."""

    def __init__(self, last: Last, known: set[Cell]) -> None:
        self.last, self.pages, self.known = last, last.pages, known
        self.left: dict[Cell, set[tuple[Tri, Tri]]] = defaultdict(set)
        # near an open differential the last page is not known: take E_2 there
        cells: dict[Cell, set[Tri]] = defaultdict(set)
        for x in [*self.pages.last, *self.pages.unsure]:
            if x in self.pages.first:
                cells[x[:2]].add(x)
        for n, s in cells:
            if not 0 < s <= TOP + 1 or not 2 <= n <= s + 1:
                continue
            if self.is_known((n, s)) or self.is_known((n, s + 1)):
                continue
            for a in cells.get((n, s + 1), ()):
                for b in cells[n, s]:
                    if b[2] - a[2] >= 9:
                        self.left[n, s].add((a, b))
        self.into: dict[Tri, set[tuple[Tri, Tri]]] = defaultdict(set)
        for (a, _), (b, _) in self.pages.products:
            if a[1] + a[2] and b[1] + b[2]:
                self.into[a[0], a[1] + b[1], a[2] + b[2]].add((a, b))
        before = -1
        while before != (now := sum(map(len, self.left.values()))):
            before = now
            for cell, pairs in self.left.items():
                fine = {b for _, b in pairs if self._detected(b)}
                cycles = {a for a, _ in pairs if self._permanent(a)}
                self.left[cell] = {
                    (a, b)
                    for a, b in pairs
                    if a not in cycles and b not in fine
                }

    def is_known(self, cell: Cell) -> bool:
        """The order of the group is that of the last page: no differential
        comes in or goes out."""
        return cell[0] >= cell[1] + 2 or cell in self.known

    def cells(self) -> set[Cell]:
        hit = {c for c, pairs in self.left.items() if pairs}
        return hit | {(n, s + 1) for n, s in hit}

    def unsure(self, x: Tri) -> bool:
        return x in self.pages.unsure

    def _closed(self, x: Tri, stem: int) -> bool:
        return stem > TOP + 1 or self.unsure(x)

    def not_hit(self, x: Tri) -> bool:
        n, s, _ = x
        if self.is_known((n, s)):
            return True
        if self._closed(x, s):
            return False
        return all(b != x for _, b in self.left.get((n, s), ()))

    def lives(self, x: Tri) -> bool:
        """Every class at x is a permanent cycle."""
        n, s, _ = x
        if self.is_known((n, s)):
            return True
        if self._closed(x, s - 1):
            return False
        return all(a != x for a, _ in self.left.get((n, s - 1), ()))

    def _detected(self, b: Tri) -> bool:
        """The maps to places where nothing is hit have no common kernel."""
        n, s, _ = b
        if self.unsure(b):
            return False
        last = self.pages.last
        rows = [0] * len(last[b])
        width = 0

        def see(y: Tri, vectors: list[int]) -> bool:
            nonlocal width
            if y not in last or not self.not_hit(y):
                return False
            found = [self.pages.coordinates(y, v) for v in vectors]
            for i, c in enumerate(found):
                if c is None:
                    return False
                rows[i] |= c << width
            width += len(last[y])
            return len(rref(rows)) == len(rows)

        x, vectors = b, last[b]
        while x[0] < s + 2:  # suspensions, over places of any kind
            out = [self.pages.apply("E", x, v) for v in vectors]
            x, vectors = out[0][0], [v for _, v in out]
            if see(x, vectors):
                return True
        for name in "HP" if n % 2 and n > 3 else "H":
            out = [self.pages.apply(name, b, v) for v in last[b]]
            if out[0][0][1] >= 0 and see(out[0][0], [v for _, v in out]):
                return True
        for t in range(1, min(STABLE, TOP + 1 - s) + 1):
            for y in self.pages.cells.get((n + s, t), ()):
                for w in last[y]:
                    out = [self.pages.times(b, v, y, w) for v in last[b]]
                    if see(out[0][0], [v for _, v in out]):
                        return True
        return False

    def _permanent(self, a: Tri) -> bool:
        """Images and compositions of permanent cycles span the place a."""
        n, s, f = a
        if self.unsure(a):
            return False
        last = self.pages.last
        got: list[int] = []

        def full(vectors: list[int]) -> bool:
            got.extend(self.pages.coordinates(a, v) or 0 for v in vectors)
            return len(rref(got)) == len(last[a])

        for m in range(n - 1, 1, -1):
            if (m, s, f) in last and self.lives((m, s, f)):
                vectors = last[m, s, f]
                for j in range(m, n):
                    vectors = [
                        self.pages.apply("E", (j, s, f), v)[1] for v in vectors
                    ]
                if full(vectors):
                    return True
        before = [("P", (2 * n + 1, s - n + 1, f - 2))]
        if n % 2:
            m = (n + 1) // 2
            before.append(("H", (m, s + m - 1, f + 1)))
        for name, x in before:
            if self._good(x) and full(
                [self.pages.apply(name, x, v)[1] for v in last[x]]
            ):
                return True
        return any(
            self._good(x)
            and self._good(y)
            and full(
                [
                    self.pages.times(x, v, y, w)[1]
                    for v in last[x]
                    for w in last[y]
                ]
            )
            for x, y in self.into.get(a, ())
        )

    def _good(self, x: Tri) -> bool:
        return x in self.pages.last and (x[1] == 0 or self.lives(x))


class Search:
    def __init__(self, last: Last, left_out: set[Cell]) -> None:
        self.last = last
        self.possible: dict[Cell, list[Structure]] = {}
        self.log: list[tuple[Cell, Arrow, int]] = []
        # an open differential, or one whose rank is known but not its kernel
        self.vague = last.pages.open | {x[:2] for x in last.pages.unsure}
        self.usable = {
            (n, s)
            for n, s in last.pages.cells
            if 0 < s <= TOP
            and n <= s + 2
            and (n % 2 or s != n - 1)
            and (n, s) not in self.vague | left_out
            and None not in last.h0((n, s))
        }

    def arrows(self) -> list[Arrow]:
        out = []
        last = self.last
        for n, s in sorted(self.usable):
            if n < s + 2:
                out.append(Arrow("E", (n, s), (n + 1, s)))
            if s >= n:
                out.append(Arrow("H", (n, s), (2 * n - 1, s - n + 1)))
            if s - n + 1 > 0:
                out.append(Arrow("P", (2 * n + 1, s - n + 1), (n, s)))
            for t in range(1, min(STABLE, n + s - 2, TOP - s) + 1):
                out += [
                    Arrow("R", (n, s), (n, s + t), x)
                    for x in last.basis((n + s, t))
                ]
            for x in last.basis((n, s)):
                out += [
                    Arrow("L", (n + s, t), (n, s + t), x)
                    for t in range(1, TOP - s + 1)
                ]
        return [
            a
            for a in out
            if stable(a.source) in self.usable
            and stable(a.target) in self.usable
            and a.source not in self.vague
            and a.target not in self.vague
            and last.basis(a.source)
            and any(v != 0 for v in last.lead(a))
        ]

    def kill(self, a: Arrow) -> int | None:
        """k with 2^k times the map zero: the order of a class composed with."""
        if a.by is None or (a.kind == "L" and a.source[1] > a.source[0] - 2):
            return None  # there the right factor need not be a suspension
        (n, s, f), i = a.by
        cell = stable((n, s))
        if cell not in self.possible:
            return None
        place = self.last.basis(cell).index(((cell[0], s, f), 0))
        same = (
            [i] if cell == (n, s) else range(len(self.last.pages.last[n, s, f]))
        )
        fs = self.last.filtrations(cell)
        return max(
            exponent(g, fs, place + j)
            for g in self.possible[cell]
            for j in same
        )

    def fits(
        self, a: Arrow, x: Structure, y: Structure, kill: int | None
    ) -> bool:
        last = self.last
        return homomorphism(
            x,
            last.filtrations(a.source),
            y,
            last.filtrations(a.target),
            last.lead(a)[: len(x)],
            last.shift(a),
            kill,
        )

    def list_cell(
        self, cell: Cell, arrows: list[tuple[Arrow, int | None]]
    ) -> list[Structure] | None:
        """All structures of a cell; the subgroups F^f have to agree with the
        maps from and to neighbours that have few structures left."""
        last = self.last
        fs = last.filtrations(cell)

        def allowed(top: Structure) -> bool:
            f = fs[len(top) - 1]
            for a, kill in arrows:
                if stable(a.source) == cell:
                    others = self.possible[stable(a.target)]
                    if not any(self.fits(a, top, y, kill) for y in others):
                        return False
                else:
                    others = self.possible[stable(a.source)]
                    f_in = last.filtrations(a.source)
                    k = sum(g + last.shift(a) >= f for g in f_in)
                    if k and not any(
                        homomorphism(
                            x[:k],
                            f_in[:k],
                            top,
                            fs[: len(top)],
                            last.lead(a)[:k],
                            last.shift(a),
                            kill,
                        )
                        for x in others
                    ):
                        return False
            return True

        return structures(fs, [v or 0 for v in last.h0(cell)], allowed)

    def compare(self, a: Arrow, kill: int | None) -> tuple[set[int], set[int]]:
        """The structures of source and target that some partner admits."""
        xs = self.possible[stable(a.source)]
        ys = self.possible[stable(a.target)]
        good_x: set[int] = set()
        good_y: set[int] = set()
        for i, x in enumerate(xs):
            for j in sorted(range(len(ys)), key=lambda j: j in good_y):
                if i in good_x and j in good_y:
                    continue
                if self.fits(a, x, ys[j], kill):
                    good_x.add(i)
                    good_y.add(j)
        return good_x, good_y


SEARCH: Search  # for the worker processes, which are forked


def _list(
    job: tuple[Cell, list[tuple[Arrow, int | None]]],
) -> tuple[Cell, list[Structure] | None]:
    return job[0], SEARCH.list_cell(*job)


def _compare(
    job: tuple[Arrow, int | None],
) -> tuple[Arrow, set[int], set[int]]:
    return job[0], *SEARCH.compare(*job)


class Run:
    """Fills search.possible, and prunes it until nothing changes."""

    def __init__(
        self, search: Search, fixed: dict[Cell, Partition], jobs: int
    ) -> None:
        global SEARCH
        SEARCH = search
        self.search, self.fixed, self.jobs = search, fixed, jobs
        self.arrows = search.arrows()
        self.at: dict[Cell, list[Arrow]] = defaultdict(list)
        for a in self.arrows:
            self.at[stable(a.source)].append(a)
            self.at[stable(a.target)].append(a)
        self.seen: dict[Arrow, tuple[int, int, int | None]] = {}
        self.helped: dict[Cell, int] = {}
        print(len(search.usable), "cells,", len(self.arrows), "maps")
        while self.list_cells() | self.prune():
            pass

    def list_cells(self) -> bool:
        """Lists the cells that are not listed; a cell with too many structures
        again when more neighbours can prune it."""
        possible = self.search.possible
        todo = []
        for c in sorted(self.search.usable - set(possible)):
            helpers = [
                (a, self.search.kill(a))
                for a in self.at[c]
                if stable(a.source) != stable(a.target)
                and any(
                    0 < len(possible.get(stable(e), ())) <= FEW
                    for e in (a.source, a.target)
                )
            ]
            if self.helped.get(c) != len(helpers):
                self.helped[c] = len(helpers)
                todo.append((c, helpers))
        new = False
        with mp.get_context("fork").Pool(self.jobs) as pool:
            for c, found in pool.imap_unordered(_list, todo):
                if found is None:
                    continue
                if c in self.fixed:
                    found = [
                        g
                        for g in found
                        if Group(g).partition() == self.fixed[c]
                    ]
                if not found:
                    sys.exit(f"no structure at {c}")
                possible[c] = found
                new = True
        return new

    def prune(self) -> bool:
        possible = self.search.possible
        pairs = []
        for a in self.arrows:
            ends = stable(a.source), stable(a.target)
            if not all(e in possible for e in ends):
                continue
            x, y = (len(possible[e]) for e in ends)
            state = x, y, self.search.kill(a)
            if x * y <= PAIRS and self.seen.get(a) != state:
                self.seen[a] = state
                pairs.append((x * y, a, state[2]))
        pairs.sort(key=lambda p: p[0])
        gone: dict[Cell, set[int]] = defaultdict(set)
        with mp.get_context("fork").Pool(self.jobs) as pool:
            jobs = [(a, kill) for _, a, kill in pairs]
            for a, *good in pool.imap_unordered(_compare, jobs, chunksize=4):
                for end, g in zip((a.source, a.target), good, strict=True):
                    c = stable(end)
                    bad = set(range(len(possible[c]))) - g - gone[c]
                    if bad:
                        self.search.log.append((c, a, len(bad)))
                        gone[c] |= bad
        for c, bad in gone.items():
            possible[c] = [g for i, g in enumerate(possible[c]) if i not in bad]
            if not possible[c]:
                sys.exit(f"contradiction at {c}: {self.search.log[-20:]}")
        cells = sum(map(bool, gone.values()))
        print(len(pairs), "maps compared,", cells, "cells changed", flush=True)
        return bool(cells)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("dir", type=Path)
    parser.add_argument("known", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("--chains", type=Path)
    parser.add_argument("--blind", action="store_true")
    parser.add_argument("--jobs", type=int, default=4)
    args = parser.parse_args()
    known: dict[Cell, Partition] = {
        (n, s): tuple(g)
        for n, s, g in json.loads(args.known.read_text())
        if s <= TOP + 1
    }
    pages = Pages(args.dir, args.chains) if args.chains else OwnPages(args.dir)
    last = Last(pages)
    fixed = {
        c: g for c, g in known.items() if not args.blind or c[0] == c[1] + 2
    }
    for c, g in known.items():
        if c not in last.pages.open and sum(g) != len(last.basis(c)):
            sys.exit(f"{c}: the known order is not that of the page")
    whole = {c for c, g in known.items() if sum(g) == len(last.basis(c))}
    late = Late(last, whole)
    print(len(late.cells()), "cells with a differential after d8 not excluded")
    search = Search(last, late.cells())
    Run(search, fixed, args.jobs)
    groups = {
        c: sorted({Group(g).partition() for g in found})
        for c, found in sorted(search.possible.items())
    }
    lost = [c for c in known if c in groups and known[c] not in groups[c]]
    print("known groups that are not possible:", lost)
    used: dict[Cell, list[object]] = defaultdict(list)
    for c, a, k in search.log:
        used[c].append([a.kind, a.source, a.target, a.by, k])
    args.out.write_text(
        json.dumps([[*c, g, used[c]] for c, g in groups.items()]) + "\n"
    )


if __name__ == "__main__":
    main()
