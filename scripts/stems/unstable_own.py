"""The last page E_9 of the unstable Adams spectral sequences at 2 with all its
maps, from our own programs `unstable-ext` and `unstable-pages`.

The same attributes as `unstable_pages.Pages`, which reads Baer's archives. The
folder holds dimensions.csv, E.csv, H.csv, P.csv, compositions.csv and
pages.csv, computed to stem + filtration TOP (programs/unstable-ext/README.md).
TOP = 84 contains each d_2 to d_8 out of the stems up to 51, with its target.

A place (n, s, f) can be undecided in four ways:

- `sources`: a class there may support a differential, and the rank is not
  known. The basis of the last page keeps such classes, after the others;
- `kernels`: the rank is known and not the kernel; one kernel is chosen;
- `images`: a class there is hit, and which one is not known; one is chosen;
- `perhaps_hit`: a class of the stem above dies, and it is not known by which
  differential. The basis of the last page keeps what each of them may hit.
"""

import csv
import sys
from collections import defaultdict
from collections.abc import Iterable, Iterator, Mapping
from pathlib import Path
from typing import NamedTuple

from unstable_pages import Basis, Pages, Tri, bits, reduce, rref

LAST = 9  # the page after the last differential that the program treats
NEVER = 99


class Class(NamedTuple):
    """Survives to E_life, not beyond E_end; is 0 on E_hit. `values`: for each
    page that is not decided, the possible values of the differential."""

    life: int
    end: int
    hit: int
    values: Mapping[int, tuple[int, ...]]


def read_classes(path: Path, stem: int) -> dict[Tri, dict[int, Class]]:
    out: dict[Tri, dict[int, Class]] = defaultdict(dict)
    with path.open(encoding="utf-8", newline="") as file:
        rows = csv.reader(file)
        next(rows)
        for n, s, f, v, life, end, hit, cells in rows:
            if int(s) > stem or int(n) < 2:
                continue
            values = {}
            for part in filter(None, cells.split(";")):
                r, found = part.split(":")
                values[int(r)] = tuple(map(int, found.split()))
            out[int(n), int(s), int(f)][int(v)] = Class(
                int(life), int(end), int(hit), values
            )
    return dict(out)


def span(vectors: Iterable[int]) -> set[int]:
    out = {0}
    for v in vectors:
        if v not in out:
            out |= {v ^ w for w in out}
    return out


def extend(start: Iterable[int], within: set[int]) -> list[int]:
    """A basis of a largest subspace of the set that contains `start`: greedy,
    which is enough where all such subspaces have the same dimension."""
    basis: list[int] = []
    for v in [*start, *sorted(within)]:
        if v not in (old := span(basis)) and all(v ^ w in within for w in old):
            basis.append(v)
    return basis


def _sum(indices: str) -> int:
    return sum(1 << int(i) for i in indices.split())


def one_rank(classes: Mapping[int, Class]) -> bool:
    """Is the rank of all differentials together 1? So it is if they can be
    nonzero on one page only, with one value, which some class takes."""
    pages: dict[int, set[tuple[int, ...]]] = defaultdict(set)
    for c in classes.values():
        for r, values in c.values.items():
            if any(values):
                pages[r].add(values)
    if len(pages) != 1:
        return False
    (found,) = pages.values()
    nonzero = {v for x in found for v in x if v}
    return len(nonzero) == 1 and any(0 not in x for x in found)


class OwnPages(Pages):
    def __init__(self, folder: Path, stem: int = 54) -> None:
        self.folder, self.stem = folder, stem
        self.classes = read_classes(folder / "pages.csv", stem)
        self.first = {
            x: (len(c) + 1).bit_length() - 1 for x, c in self.classes.items()
        }
        self.range = max(s + f for _, s, f in self.classes)
        self.last: dict[Tri, list[int]] = {}
        self.boundaries: dict[Tri, list[int]] = defaultdict(list)
        # the open differentials: source, place in the basis -> targets
        self.sources: dict[Basis, dict[Tri, list[int]]] = {}
        self.kernels: set[Tri] = set()
        self.images: set[Tri] = set()
        self.perhaps_hit: set[Tri] = set()
        for x, classes in self.classes.items():
            self._place(x, classes)
        self._ambiguous_images()
        self._stable_spheres()
        self.unsure = self.kernels | self.images | self.perhaps_hit
        self.open = {x[:2] for x in self.perhaps_hit}
        for (x, _), targets in self.sources.items():
            self.unsure |= {x, *targets}
            self.open |= {x[:2], *(y[:2] for y in targets)}
        self.last = {x: basis for x, basis in self.last.items() if basis}
        self.cells: dict[tuple[int, int], list[Tri]] = defaultdict(list)
        for x in sorted(self.last):
            if x[0] > 1:
                self.cells[x[0], x[1]].append(x)
        self.maps = {k: self._own_map(k) for k in "EHP"}
        self.products = self._products()

    def _place(self, x: Tri, classes: Mapping[int, Class]) -> None:
        n, s, f = x
        hit = rref(v for v, c in classes.items() if c.hit <= LAST)
        self.boundaries[x] = hit
        sure = {0} | {v for v, c in classes.items() if c.life >= LAST}
        maybe = {0} | {v for v, c in classes.items() if c.end == NEVER}
        basis = extend(extend([], sure), maybe)
        fixed = len(rref(sure))
        if one_rank(classes):
            fixed = len(basis)
        if span(maybe) != maybe:
            self.kernels.add(x)
        keep: list[int] = []
        for i, v in enumerate(basis):
            if v in span([*hit, *keep]):
                continue
            keep.append(v)
            if i < fixed:
                continue
            targets: dict[Tri, list[int]] = {}
            for r, values in classes[v].values.items():
                # what a shorter differential hits is 0 on this page
                below = self.classes.get((n, s - 1, f + r), {})
                if left := [w for w in values if w and below[w].hit >= r]:
                    targets[n, s - 1, f + r] = left
            beyond = s - 1 + f + LAST - 1 > self.range
            if not targets and beyond:  # only targets out of range are left
                first = max(LAST - 1, classes[v].life)
                targets[n, s - 1, f + first] = []
            if targets:
                self.sources[x, len(keep) - 1] = targets
        self.last[x] = keep

    def _ambiguous_images(self) -> None:
        """A class that does not survive, with several possible values: if no
        value is known to be hit, one is."""
        for (n, s, f), classes in self.classes.items():
            for c in classes.values():
                if c.end > LAST:
                    continue
                if c.life != c.end:
                    self.perhaps_hit |= {
                        y
                        for r, values in c.values.items()
                        if (y := (n, s - 1, f + r)) in self.boundaries
                        and any(reduce(v, self.boundaries[y]) for v in values)
                    }
                    continue
                values = [v for v in c.values.get(c.end, ()) if v]
                y = n, s - 1, f + c.end
                if (
                    y not in self.classes
                    or y in self.images
                    or any(reduce(v, self.boundaries[y]) == 0 for v in values)
                ):
                    continue
                self.images.add(y)
                self.kill(y, values[0])

    def choose_kernel(self, x: Tri, name: str, zero: bool) -> None:
        """Of the classes that may span the kernel at x beside those that are
        known to survive, the one whose image under the map `name` is 0, or is
        not 0. There has to be exactly one."""
        classes, hit = self.classes[x], self.boundaries[x]
        sure = rref([v for v, c in classes.items() if c.life >= LAST] + hit)
        ((i, _),) = [
            (i, v) for i, v in enumerate(self.last[x]) if reduce(v, sure)
        ]
        found = {
            reduce(v, sure)
            for v, c in classes.items()
            if c.end == NEVER
            and reduce(v, sure)
            and (self.coordinates(*self.apply(name, x, v)) == 0) == zero
        }
        (self.last[x][i],) = found
        self.kernels.discard(x)

    def _stable_spheres(self) -> None:
        """The spheres after S^TOP, as right factors: copies of S^TOP."""
        self.top = max(n for n, _, _ in self.last)
        for x in [x for x in self.last if x[0] == self.top]:
            for n in range(self.top + 1, 2 * self.stem + 3):
                y = n, *x[1:]
                self.first[y] = self.first[x]
                self.last[y] = self.last[x]
                self.boundaries[y] = self.boundaries[x]
                for kind in (self.kernels, self.images, self.perhaps_hit):
                    kind |= {y} & {(n, *z[1:]) for z in kind if z == x}

    def kill(self, y: Tri, v: int) -> None:
        """v is hit."""
        self.boundaries[y] = rref([*self.boundaries[y], v])
        keep: list[int] = []
        for w in self.last[y]:
            if w not in span([*self.boundaries[y], *keep]):
                keep.append(w)
        self.last[y] = keep

    def _own_map(self, name: str) -> dict[Basis, int]:
        with (self.folder / f"{name}.csv").open() as file:
            rows = csv.reader(file)
            next(rows)
            out = {
                ((int(n), int(s), int(f)), int(i)): _sum(image)
                for n, s, f, i, image in rows
                if int(s) <= self.stem
            }
        if name == "E":  # an isomorphism from S^TOP on
            out |= {
                (x, i): 1 << i
                for x, d in self.first.items()
                if x[0] >= self.top
                for i in range(d)
            }
        return out

    def _products(self) -> dict[tuple[Basis, Basis], int]:
        out = {}
        with (self.folder / "compositions.csv").open() as file:
            rows = csv.reader(file)
            next(rows)
            for row in rows:
                n, s, f, i, t, g, j = map(int, row[:7])
                if s + t <= self.stem:
                    out[((n, s, f), i), ((n + s, t, g), j)] = _sum(row[7])
        return out

    def coordinates(self, x: Tri, v: int) -> int | None:
        return None if x[1] + x[2] > self.range else self._coordinates(x, v)

    def name(self, x: Tri, i: int) -> str:
        """As in Baer's charts: the number only where there are several."""
        text = "_".join(map(str, x))
        return f"{text}_{i}" if len(self.last[x]) > 1 else text

    def names(self, x: Tri, c: int) -> str:
        return ";".join(self.name(x, i) for i in bits(c))

    def chart(self) -> Iterator[dict[str, str]]:
        """The rows of a chart of the last page: those columns of Baer's charts
        that our scripts read. '?': not known."""
        unclear = self.kernels | self.images | self.perhaps_hit
        for x, basis in sorted(self.last.items()):
            two = (x[0] + x[1], 0, 1)
            for i, v in enumerate(basis):
                row = {
                    "name": self.name(x, i),
                    "n": str(x[0]),
                    "stem": str(x[1]),
                    "Adams filtration": str(x[2]),
                    # rank known, but not on which class
                    "doubtful": "x" * (x in unclear),
                    "nulldif": ";".join(
                        self.names(y, self.coordinates(y, w) or 0)
                        or "_".join(map(str, y))  # hit in any case
                        for y, values in self.sources.get((x, i), {}).items()
                        for w in values
                    ),
                }
                found = {
                    "h0target": self.times(x, v, two, 1),
                    "E": self.apply("E", x, v),
                    "H": self.apply("H", x, v),
                }
                for column, (y, w) in found.items():
                    c = self.coordinates(y, w) if w else 0
                    row[column] = "?" if c is None else self.names(y, c)
                yield row


def last_page(folder: Path) -> list[dict[str, str]]:
    """The chart of our own pages, or of Baer's if the folder is his archive."""
    his = folder / "charts" / "data" / "E8_76.csv"
    if not his.exists():
        return list(OwnPages(folder).chart())
    with his.open() as file:
        return list(csv.DictReader(file))


def main() -> None:
    p = OwnPages(Path(sys.argv[1]))
    top = int(sys.argv[2]) if len(sys.argv) > 2 else 51

    def show(what: str, places: Iterable[Tri]) -> None:
        found = sorted({x for x in places if 1 <= x[1] <= top and x[0] > 1})
        print(what, len(found), *found)

    show("sources", (x for x, _ in p.sources))
    show("kernels", p.kernels)
    show("images", p.images)
    show("perhaps hit", p.perhaps_hit)


if __name__ == "__main__":
    main()
