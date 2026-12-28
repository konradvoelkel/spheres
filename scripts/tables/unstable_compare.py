"""Compare two computations of the unstable E2 page with the maps E, H and P.

The bases differ, so only what does not depend on them is compared: all
dimensions, and in each place the ranks of E, H and P, of E^k for every k, and
of the composite H P (the first differential of the algebraic EHP sequence). If
both folders have compositions, these too: for each two places the ranks of
the bilinear map x, y -> x y, as a map on either factor and on the tensor
product.

    uv run python scripts/tables/unstable_compare.py OURS OTHER TOP [MOST]

OURS is a folder that programs/unstable-ext wrote. OTHER is one more, or the
folder `data` of Baer's release, or the word `curtis` for our Python script
(dimensions and E^k only). TOP bounds stem + filtration, MOST the spheres.
"""

import csv
import sys
from collections import defaultdict
from collections.abc import Callable, Iterable, Iterator
from pathlib import Path
from typing import NamedTuple

import unstable_ext

type Place = tuple[int, int, int]  # sphere, stem, filtration
type Images = dict[Place, list[int]]  # a bit vector for each class


class Page(NamedTuple):
    dimension: dict[Place, int]
    e: Images
    h: Images
    p: Images


def rank(rows: Iterable[int]) -> int:
    pivots: dict[int, int] = {}
    for start in rows:
        row = start
        while row and row.bit_length() in pivots:
            row ^= pivots[row.bit_length()]
        if row:
            pivots[row.bit_length()] = row
    return len(pivots)


def through(vector: int, images: list[int]) -> int:
    out = 0
    for i, image in enumerate(images):
        if vector >> i & 1:
            out ^= image
    return out


def _filled(dimension: dict[Place, int]) -> Images:
    return defaultdict(list, {k: [0] * d for k, d in dimension.items()})


def _rows(path: Path) -> Iterator[list[str]]:
    with path.open() as file:
        rows = csv.reader(file)
        next(rows)
        yield from rows


def read_ours(folder: Path) -> Page:
    dimension = {
        (int(n), int(s), int(f)): int(d)
        for n, s, f, d in _rows(folder / "dimensions.csv")
    }
    maps = []
    for name in "EHP":
        images = _filled(dimension)
        for n, s, f, i, image in _rows(folder / f"{name}.csv"):
            place = (int(n), int(s), int(f))
            if place not in dimension:  # P on a sphere beyond the last one
                stable = (max(k[0] for k in dimension), *place[1:])
                images.setdefault(place, [0] * dimension[stable])
            images[place][int(i)] = sum(1 << int(j) for j in image.split())
        maps.append(images)
    return Page(dimension, *maps)


def _split(name: str) -> tuple[Place, int]:
    n, s, f, *index = map(int, name.split("_"))
    return (n, s, f), index[0] if index else 0


def read_baer(folder: Path) -> Page:
    dimension = {
        (int(n), int(s), int(f)): int(d)
        for n, s, f, d in _rows(folder / "rank.csv")
        if int(n) > 0
    }

    maps = []
    for name in "EHP":
        images = _filled(dimension)
        for source, image in _rows(folder / f"{name}.csv"):
            place, i = _split(source)
            if image != "0":
                images[place][i] = sum(
                    1 << _split(x)[1] for x in image.split(" + ")
                )
        maps.append(images)
    return Page(dimension, *maps)


type Pair = tuple[Place, Place]  # x on S^n, y on S^{n + stem of x}
type Bilinear = dict[Pair, dict[tuple[int, int], int]]


def read_our_compositions(folder: Path) -> Bilinear:
    out: Bilinear = defaultdict(dict)
    for row in _rows(folder / "compositions.csv"):
        n, s, f, i, s2, f2, j = map(int, row[:7])
        out[(n, s, f), (n + s, s2, f2)][i, j] = sum(
            1 << int(k) for k in row[7].split()
        )
    return out


def read_baer_compositions(folder: Path) -> Bilinear:
    out: Bilinear = defaultdict(dict)
    for left, right, image in _rows(folder / "compositions.csv"):
        (x, i), (y, j) = _split(left), _split(right)
        if x[2] and y[2]:  # not the identity
            out[x, y][i, j] = sum(1 << _split(z)[1] for z in image.split(" + "))
    return out


def ranks(table: dict[tuple[int, int], int]) -> tuple[int, int, int]:
    """The ranks of a bilinear map: in x, in y, on the tensor product."""
    width = max((v.bit_length() for v in table.values()), default=0)
    by_x: dict[int, int] = defaultdict(int)
    by_y: dict[int, int] = defaultdict(int)
    for (i, j), value in table.items():
        by_x[i] |= value << j * width
        by_y[j] |= value << i * width
    return rank(by_x.values()), rank(by_y.values()), rank(table.values())


def different_compositions(
    ours: Bilinear, other: Bilinear, top: int, most: int
) -> tuple[int, dict[str, list[Pair]]]:
    """How many pairs of places with a product not 0, and the differences:
    `less` where ours has no larger rank and one smaller, and so on."""
    pairs = [
        k
        for k in ours.keys() | other.keys()
        if sum(k[0][1:] + k[1][1:]) <= top and 2 <= k[0][0] <= most
    ]
    wrong: dict[str, list[Pair]] = {"less": [], "more": [], "unclear": []}
    for k in sorted(pairs):
        a, b = ranks(ours.get(k, {})), ranks(other.get(k, {}))
        if a == b:
            continue
        less = all(x <= y for x, y in zip(a, b, strict=True))
        more = all(x >= y for x, y in zip(a, b, strict=True))
        wrong["less" if less else "more" if more else "unclear"].append(k)
    return len(pairs), wrong


def suspensions(page: Page, place: Place, most: int) -> list[int]:
    """The ranks of E^k on a place, for k = 1, 2, ..."""
    n, s, f = place
    now = [1 << i for i in range(page.dimension.get(place, 0))]
    out = []
    for m in range(n, most):
        now = [through(x, page.e.get((m, s, f), [])) for x in now]
        out.append(rank(now))
    return out


def differences(
    ours: Page, other: Page, top: int, most: int
) -> dict[str, tuple[int, int, list[Place]]]:
    """For each quantity: places compared, places not 0, and differences."""
    places = [
        (n, t - f, f)
        for n in range(2, most + 1)
        for t in range(top + 1)
        for f in range(t + 1)
    ]

    def has_p(place: Place) -> bool:
        n, s, f = place
        # the image on S^((n-1)/2) must lie in the range
        return n % 2 == 1 and n > 1 and s + f + (n - 1) // 2 + 1 <= top

    def hp(page: Page, place: Place) -> int:
        n, s, f = place
        low = (n - 1) // 2
        if low < 2 or place not in page.p:
            return 0
        h = page.h.get((low, s + low - 1, f + 2), [])
        return rank(through(x, h) for x in page.p[place])

    everywhere = [p for p in places if p[1] > 0]
    quantities: dict[
        str, tuple[list[Place], Callable[[Page, Place], object]]
    ] = {
        "dimension": (everywhere, lambda q, k: q.dimension.get(k, 0)),
        "E": (
            [p for p in everywhere if p[0] < most],
            lambda q, k: rank(q.e.get(k, [])),
        ),
        "E^k": (everywhere, lambda q, k: tuple(suspensions(q, k, most))),
        "H": (everywhere, lambda q, k: rank(q.h.get(k, []))),
        "P": (
            [p for p in everywhere if has_p(p)],
            lambda q, k: rank(q.p.get(k, [])),
        ),
        "HP": ([p for p in everywhere if has_p(p)], hp),
    }
    out = {}
    for name, (where, value) in quantities.items():
        pairs = [(p, value(ours, p), value(other, p)) for p in where]
        out[name] = (
            len(pairs),
            sum(bool(a) and a != (0,) * (most - p[0]) for p, a, _ in pairs),
            [p for p, a, b in pairs if a != b],
        )
    return out


def differences_from_curtis(
    ours: Page, top: int, most: int
) -> dict[str, tuple[int, int, list[Place]]]:
    """The same for dimensions and E^k, against the classes of Curtis."""
    bars = defaultdict(list)
    for b in unstable_ext.bars(top):
        bars[b.stem, b.filtration].append((b.born, b.dies or most + 1))
    out: dict[str, tuple[int, int, list[Place]]] = {}
    counts = {"dimension": [0, 0], "E^k": [0, 0]}
    wrong: dict[str, list[Place]] = {"dimension": [], "E^k": []}
    for n in range(1, most + 1):
        for t in range(1, top + 1):
            for f in range(1, t + 1):
                place = (n, t - f, f)
                here = [x for x in bars[t - f, f] if x[0] <= n < x[1]]
                expected = [
                    sum(m < dies for _, dies in here)
                    for m in range(n + 1, most + 1)
                ]
                found = ours.dimension.get(place, 0)
                ranks = suspensions(ours, place, most)
                for name, is_, should in (
                    ("dimension", [found], [len(here)]),
                    ("E^k", ranks, expected),
                ):
                    counts[name][0] += 1
                    counts[name][1] += any(is_)
                    if is_ != should:
                        wrong[name].append(place)
    for name, (all_, nonzero) in counts.items():
        out[name] = (all_, nonzero, wrong[name])
    return out


def main_compositions(ours: Path, folder: Path, top: int, most: int) -> int:
    baer = (folder / "rank.csv").exists()
    other = (read_baer_compositions if baer else read_our_compositions)(folder)
    pairs, wrong = different_compositions(
        read_our_compositions(ours), other, top, most
    )
    print(f"products  {pairs:7} pairs of places, not zero")
    for name, where in wrong.items():
        print(f"  ours {name}: {len(where)}", *where[:6])
    return sum(map(len, wrong.values()))


def main() -> int:
    top = int(sys.argv[3])
    ours = read_ours(Path(sys.argv[1]))
    most = min(int(sys.argv[4]) if len(sys.argv) > 4 else top, top)
    if sys.argv[2] == "curtis":
        found = differences_from_curtis(ours, top, most)
    else:
        folder = Path(sys.argv[2])
        baer = (folder / "rank.csv").exists()
        other = read_baer(folder) if baer else read_ours(folder)
        found = differences(ours, other, top, most)
    for name, (places, nonzero, wrong) in found.items():
        print(
            f"{name:9} {places:7} places, {nonzero:6} not zero, "
            f"{len(wrong)} different",
            *wrong[:8],
        )
    bad = any(wrong for _, _, wrong in found.values())
    one, two = Path(sys.argv[1]), Path(sys.argv[2])
    if all((x / "compositions.csv").exists() for x in (one, two)):
        bad |= main_compositions(one, two, top, most) > 0
    return int(bad)


if __name__ == "__main__":
    sys.exit(main())
