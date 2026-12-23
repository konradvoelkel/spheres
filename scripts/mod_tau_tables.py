"""The Adams spectral sequence of the cofibre of tau over C, with its differentials, as the site shows it (`/ext/mod-tau/`).

    uv run python scripts/mod_tau_tables.py TABLES MAPS [--last 61] [--check]

TABLES is a folder that `scripts/cmot_basis.py` of the atlas's program algnov (https://github.com/konradvoelkel/algnov) wrote:
E_2 with its products and all d_r in the basis of `cmot`; MAPS the `maps.csv` of its `scripts/cmot_maps.py`: the maps i: S -> S/tau and p: S/tau -> S on
Ext. Writes `data/ext/mod-tau-2.json`; with --check it compares instead.

**The basis is chosen so that every differential goes from one basis class to one basis class** (up to targets of shorter
differentials): the sources, the targets, and the rest of the classes on which all d_r vanish. Each class is a sum of named ones:

- `iK`: the image of the generator K of Ext over C (its index in `motivic-c-large.csv.gz`) in the same stem and filtration;
- `pK`: a class that p sends to tau^(m-1) K, where K, in the stem before and one filtration higher, is killed by tau^m. It is one choice
  among the classes with this image.

**Tails.** Many classes start a tower: their multiples by all powers of h_1 are nonzero, with the same differentials as far as the
tables were followed (stem 90). The basis is chosen to respect this, and the towers are left out after their first class, or after
the last one that has a differential with a class outside such a tower. `goes_on` marks the class after which a tower is left out.
"""

from __future__ import annotations

import argparse
import csv
import hashlib
import itertools
import json
import sys
from collections import Counter, defaultdict
from dataclasses import dataclass
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / "data" / "ext" / "mod-tau-2.json"
PRODUCTS = "products.csv"
FAR = 90  # how far a tail is followed
TOWER = 24  # the h_0-tower of stem 0 has no end; the file has it up to this filtration
type Key = tuple[int, int, int]  # stem, filtration, weight
type Vector = frozenset[int]
ZERO: Vector = frozenset()
SHIFT = {0: (0, 0), 1: (1, 1), 2: (3, 2)}  # stem and weight of h_i


def vector(text: str) -> Vector:
    if text == "?":
        raise SystemExit("a class in the range is not known")
    return ZERO if text == "-" else frozenset(int(x) for x in text.split("+"))


def total(vectors: list[Vector]) -> Vector:
    out: Vector = ZERO
    for v in vectors:
        out ^= v
    return out


class Span:
    """The coordinates of vectors with respect to a list of independent ones."""

    def __init__(self) -> None:
        self.rows: dict[int, tuple[Vector, Vector]] = {}
        self.basis: list[Vector] = []

    def reduce(self, x: Vector) -> tuple[Vector, Vector]:
        rest, used = x, ZERO
        for p in sorted(self.rows, reverse=True):
            if p in rest:
                rest, used = rest ^ self.rows[p][0], used ^ self.rows[p][1]
        return rest, used

    def add(self, x: Vector) -> bool:
        rest, used = self.reduce(x)
        if not rest:
            return False
        p = max(rest)
        used ^= {len(self.basis)}
        for q, (row, tag) in list(self.rows.items()):
            if p in row:
                self.rows[q] = row ^ rest, tag ^ used
        self.rows[p] = rest, used
        self.basis.append(x)
        return True

    def coordinates(self, x: Vector) -> Vector:
        rest, used = self.reduce(x)
        if rest:
            raise SystemExit("a vector is not in the span of the basis")
        return used


def size(x: Vector) -> tuple[int, list[int]]:
    return len(x), sorted(x)


def sums(vectors: list[Vector]) -> list[Vector]:
    return [
        total(list(c))
        for n in range(len(vectors) + 1)
        for c in itertools.combinations(vectors, n)
    ]


type Pair = tuple[int, Vector, Vector]  # page, source, target


def down(key: Key) -> Key:
    return key[0] - 1, key[1] - 1, key[2] - 1


def up(key: Key) -> Key:
    return key[0] + 1, key[1] + 1, key[2] + 1


@dataclass(eq=False)
class Class:
    """A class of the basis: `page` and `target` if it is the source of a differential, `source` if it is the target of one."""

    key: Key
    x: Vector
    page: int
    source: Class | None = None
    target: Class | None = None
    next: Class | None = None  # h_1 times it
    first: bool = True  # not h_1 times a basis class
    endless: bool = False
    tail: bool = False
    number: int = -1


class Page:
    def __init__(self, tables: Path, maps: Path, last: int) -> None:
        self.last = last
        self.rows: dict[Key, list[tuple[int, Vector, Vector]]] = defaultdict(
            list
        )  # page, source, target
        self.proved: dict[Key, bool] = {}
        self.dimension: dict[Key, int] = {}
        self.h: dict[tuple[int, Key, int], Vector] = {}
        for key, r in self.read(tables / "degrees.csv"):
            if r["differentials"] not in ("complete", "h1"):
                raise SystemExit(f"{key}: the differentials are not known")
            self.dimension[key] = int(r["dimension"])
        for key, r in self.read(tables / "differentials.csv"):
            self.rows[key].append(
                (int(r["page"]), vector(r["source"]), vector(r["target"]))
            )
        for key, r in self.read(tables / "permanent.csv"):
            self.rows[key].append((0, vector(r["class"]), ZERO))
            if r["zero_through"] != "all":
                raise SystemExit(f"{key}: a differential is not excluded")
        for key, r in self.read(tables / PRODUCTS):
            for i in SHIFT:
                if r[f"h{i}"] != "?":
                    self.h[i, key, int(r["class"])] = vector(r[f"h{i}"])
        self.i: dict[Key, list[tuple[int, Vector]]] = defaultdict(list)
        self.p: dict[Key, dict[int, Vector]] = defaultdict(dict)
        for key, r in self.read(maps, last):
            if r["map"] == "i":
                self.i[key].append((int(r["index"]), vector(r["image"])))
            else:
                self.p[key][int(r["index"])] = vector(r["image"])
        self.shown = [key for key in self.dimension if key[0] <= last]
        for key in self.shown:
            if (
                len(self.rows[key]) != self.dimension[key]
                or len(self.p[key]) != self.dimension[key]
            ):
                raise SystemExit(f"{key}: the rows are not a basis")
        self.names = {key: self.named(key) for key in self.shown}

    def read(
        self, path: Path, last: int = FAR
    ) -> list[tuple[Key, dict[str, str]]]:
        with path.open() as f:
            rows = [
                ((int(r["stem"]), int(r["filtration"]), int(r["weight"])), r)
                for r in csv.DictReader(f)
            ]
        return [
            (k, r) for k, r in rows if k[0] <= last and (k[0] or k[1] <= TOWER)
        ]

    def times(self, i: int, key: Key, x: Vector) -> Vector:
        return total([self.h[i, key, k] for k in x])

    def named(self, key: Key) -> tuple[Span, list[str]]:
        """The images of i, then for each class in the image of p the shortest lift."""
        span, names = Span(), []
        for index, x in sorted(self.i[key]):
            if not x or not span.add(x):
                raise SystemExit(f"{key}: i is not injective on the generators")
            names.append(f"i{index}")
        for index in sorted(set().union(*self.p[key].values())):
            lifts = [
                x
                for x in sums([frozenset([k]) for k in self.p[key]])
                if total([self.p[key][k] for k in x]) == {index}
            ]
            if not lifts or not span.add(min(lifts, key=size)):
                raise SystemExit(
                    f"{key}: p is not onto the classes killed by tau"
                )
            names.append(f"p{index}")
        if len(names) != self.dimension[key]:
            raise SystemExit(f"{key}: the two maps do not give a basis")
        return span, names

    def length(self, key: Key, x: Vector) -> tuple[int, list[int]]:
        return size(
            self.names[key][0].coordinates(x) if key in self.names else x
        )

    def shortest(self, key: Key, x: Vector, modulo: list[Vector]) -> Vector:
        """The class of x modulo the others that is the shortest sum of named classes."""
        if key not in self.names:
            return x
        return min(
            (x ^ y for y in sums(modulo)), key=lambda v: self.length(key, v)
        )

    def sources(self, key: Key, before: list[Pair]) -> list[Pair]:
        """A basis of the sources: h_1 times those of the degree before where this is right, else short sums."""
        here, out = [row for row in self.rows[key] if row[0]], []
        everything = Span()
        rows = [*here, *(row for row in self.rows[key] if not row[0])]
        for _, x, _ in rows:
            everything.add(x)
        below = down(key)
        for page in sorted({r for r, _, _ in here}):
            group = [(x, y) for r, x, y in here if r == page]
            longer = [x for r, x, _ in rows if r == 0 or r > page]
            seen = Span()
            for x in longer:
                seen.add(x)
            for r, x, y in before:
                hx = self.times(1, below, x)
                parts = (
                    [rows[k][0] for k in everything.coordinates(hx)]
                    if hx
                    else []
                )
                if (
                    r == page
                    and parts
                    and min(q or FAR for q in parts) == page
                    and seen.add(hx)
                ):
                    out.append(
                        (
                            page,
                            hx,
                            self.times(
                                1, (below[0] - 1, below[1] + r, below[2]), y
                            ),
                        )
                    )
            options: list[tuple[Vector, Vector]] = []
            for n in (
                range(1, len(group) + 1)
                if len(seen.basis) < len(group) + len(longer)
                else ()
            ):
                options.extend(
                    (
                        self.shortest(key, total([x for x, _ in c]), longer),
                        total([y for _, y in c]),
                    )
                    for c in itertools.combinations(group, n)
                )
            out += [
                (page, x, y)
                for x, y in sorted(
                    options, key=lambda o: self.length(key, o[0])
                )
                if seen.add(x)
            ]
        return out

    def adapted(self) -> dict[Key, list[Class]]:
        """The basis of each degree: sources, targets, and the rest."""
        keys = sorted(self.dimension, key=lambda k: (2 * k[2] - k[0], k))
        chosen: dict[Key, list[Pair]] = {}
        into: dict[Key, list[tuple[int, Vector, Class]]] = defaultdict(list)
        basis: dict[Key, list[Class]] = defaultdict(list)
        for key in keys:
            chosen[key] = self.sources(key, chosen.get(down(key), []))
            for page, x, y in chosen[key]:
                basis[key].append(Class(key, x, page))
                into[key[0] - 1, key[1] + page, key[2]].append(
                    (page, y, basis[key][-1])
                )
        for key in keys:
            hit, cycles = Span(), [x for r, x, _ in self.rows[key] if r == 0]
            for page, y, source in sorted(into[key], key=lambda t: t[0]):
                multiple = down(source.key) in basis and any(
                    source.x == self.times(1, b.key, b.x)
                    for b in basis[down(source.key)]
                    if b.page == page
                )
                if not multiple:
                    y = self.shortest(
                        key, y, [z for r, z, _ in into[key] if r < page]
                    )
                if not hit.add(y):
                    raise SystemExit(
                        f"{key}: two differentials with the same target"
                    )
                source.target = Class(key, y, 0, source=source)
                basis[key].append(source.target)
            known = len(basis[key])
            before = [
                self.times(1, b.key, b.x)
                for b in basis.get(down(key), [])
                if not b.page
            ]
            short = (
                sorted(sums(cycles), key=lambda v: self.length(key, v))
                if key in self.names
                else cycles
            )
            zero = Span()
            for x in cycles:
                zero.add(x)
            for x in [
                *(x for x in before if x and not zero.reduce(x)[0]),
                *short,
            ]:
                if x and hit.add(x):
                    basis[key].append(Class(key, x, 0))
            if (
                len(basis[key]) != self.dimension[key]
                or known > self.dimension[key]
            ):
                raise SystemExit(f"{key}: not a basis")
        return basis

    def mark_tails(self, basis: dict[Key, list[Class]]) -> None:
        """A tail begins after a class whose multiples by powers of h_1 are basis classes with the same differentials, to the end."""
        every = [c for key in sorted(basis) for c in basis[key]]
        for c in every:
            if c.key[0] < 1:
                continue
            hx = self.times(1, c.key, c.x) if c.key[0] < FAR else ZERO
            c.next = next(
                (
                    d
                    for d in basis.get(up(c.key), [])
                    if d.x == hx and d.page == c.page
                ),
                None,
            )
            if c.next:
                c.next.first = False
        for c in reversed(every):  # stems downwards
            c.endless = c.key[0] == FAR or (
                c.next is not None and c.next.endless
            )
        tail = {id(c) for c in every if c.endless and not c.first}
        change = True
        while change:
            change = False
            for c in every:
                partners = [d for d in (c.source, c.target) if d]
                if id(c) in tail and any(id(d) not in tail for d in partners):
                    tail.discard(id(c))
                    change = True
                if c.next and id(c.next) not in tail and id(c) in tail:
                    tail.discard(id(c))
                    change = True
        for c in every:
            c.tail = id(c) in tail

    def table(self) -> tuple[list[list[object]], int]:
        basis = self.adapted()
        self.mark_tails(basis)
        shown = [
            c for key in sorted(self.shown) for c in basis[key] if not c.tail
        ]
        for n, c in enumerate(shown):
            c.number = n
        out: list[list[object]] = []
        for c in shown:
            span, names = self.names[c.key]
            products = []
            for i, (dn, dw) in SHIFT.items():
                to = c.key[0] + dn, c.key[1] + 1, c.key[2] + dw
                y = self.times(i, c.key, c.x) if to in self.names else ZERO
                ends = Span()
                for d in basis[to] if y else ():
                    ends.add(d.x)
                products.append(
                    sorted(
                        d.number
                        for d in (basis[to][k] for k in ends.coordinates(y))
                        if not d.tail
                    )
                    if y
                    else []
                )
            name = "+".join(names[k] for k in sorted(span.coordinates(c.x)))
            target = c.target.number if c.target else None
            out.append(
                [
                    *c.key,
                    name,
                    *products,
                    c.page,
                    target,
                    int(c.next is not None and c.next.tail),
                ]
            )
        return out, sum(self.dimension[k] for k in self.shown) - len(shown)


def make(tables: Path, maps: Path, last: int) -> str:
    page = Page(tables, maps, last)
    rows, left_out = page.table()
    about = (tables / "about.txt").read_text().splitlines()
    head = {
        "kind": "E_2 and all differentials of the C-motivic Adams spectral sequence of the cofibre of tau at the prime 2",
        "base": "C",
        "prime": 2,
        "script": "scripts/mod_tau_tables.py",
        "program": "https://github.com/konradvoelkel/algnov",
        "program_run": about[:2],
        "inputs_sha256": {
            p.name: hashlib.sha256(p.read_bytes()).hexdigest()
            for p in (*sorted(tables.glob("*.csv")), maps)
        },
        "last_stem": last,
        "classes": len(rows) + left_out,
        "classes_left_out": left_out,
        "columns": [
            "stem",
            "filtration",
            "weight",
            "name",
            "h0",
            "h1",
            "h2",
            "page",
            "target",
            "goes_on",
        ],
    }
    lines = ",\n".join(json.dumps(r, separators=(",", ":")) for r in rows)
    return (
        json.dumps(head, indent=1)[:-2]
        + ',\n "rows": [\n'
        + lines
        + "\n ]\n}\n"
    )


def main() -> int:
    parser = argparse.ArgumentParser(description=(__doc__ or "").split("\n")[0])
    parser.add_argument("tables", type=Path)
    parser.add_argument("maps", type=Path)
    parser.add_argument("--last", type=int, default=61)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    text = make(args.tables, args.maps, args.last)
    if args.check:
        if OUT.read_text() != text:
            print(f"{OUT.name} is out of date", file=sys.stderr)
            return 1
        return 0
    OUT.write_text(text)
    data = json.loads(text)
    print(
        f"{len(data['rows'])} classes shown, {data['classes_left_out']} in tails; differentials",
        Counter(r[7] for r in data["rows"]),
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
