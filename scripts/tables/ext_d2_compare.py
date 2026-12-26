"""The d_2 of the classical Adams spectral sequence that our transport proves, against the published ones of Beauvais-Feisthauer, Chatham and Chua.

    uv run python scripts/stems/cofibre_transport.py --cofibre DIR0 --max-stem 112 --out OUT
    uv run python scripts/tables/ext_d2_compare.py --ledger OUT/ledger.csv --reference DIR [--last 112] [--fixture 40 FILE]

DIR holds the unpacked files of Zenodo 8021736 (`rank.csv`, `products.csv`, `d2.csv`). The ledger rests on our Ext over C, on `algnov` and on
the two maps of the cofibre of tau; it reads no published differential, so the two sides are independent (`research/tau-multiples.md`).

Ours: a free class x of `motivic-c-large.csv.gz` is a classical class, and so is tau^j x. A verdict on any tau^j x says what d_2(x) is
classically: the free summands of d_2(tau^j x); zero for a permanent cycle, for a first differential on a later page, and where d_2 is not among
the pages left open. The ledger leaves d_2 open on some classes; there nothing is compared.

The bases differ. Three steps, each independent of the choice of a basis:

1. The dimensions, and the ranks of the products with h_0, h_1, h_2, in every bidegree.
2. The rank of d_2 where we know it on the whole bidegree; elsewhere the rank on the part that we know is at most the published one.
3. One change of basis for all bidegrees together: an invertible linear map in each that commutes with the products with h_0 to h_7 and
   carries every d_2 of ours to the published one. The conditions are linear, and a search among their solutions finds an invertible one."""

from __future__ import annotations

import argparse
import csv
import gzip
import json
import random
import re
from collections import defaultdict
from collections.abc import Iterable, Iterator
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

from ext_names import bits, inverse

TABLE = Path(__file__).resolve().parents[2] / "data/ext/motivic-c-large.csv.gz"
type Place = tuple[int, int]  # stem, filtration
type Rows = dict[int, int]  # index of a class -> its image, a vector as bits
STEM = [2**i - 1 for i in range(8)]  # of h_0, ..., h_7
TOP = 100  # of the filtration; above it both tables have powers of h_0 only


@dataclass
class Side:
    """Ext with products and d_2; a class that is missing in `h` or `d2` has an unknown value there."""

    dim: dict[Place, int] = field(default_factory=lambda: defaultdict(int))
    h: dict[tuple[int, Place], Rows] = field(
        default_factory=lambda: defaultdict(dict)
    )
    d2: dict[Place, Rows] = field(default_factory=lambda: defaultdict(dict))


def rank(vectors: Iterable[int]) -> int:
    pivots: dict[int, int] = {}
    for v in vectors:
        while v and v.bit_length() in pivots:
            v ^= pivots[v.bit_length()]
        if v:
            pivots[v.bit_length()] = v
    return len(pivots)


def rows_of(path: Path) -> Iterator[dict[str, str]]:
    with gzip.open(path, "rt") if path.suffix == ".gz" else path.open() as fh:
        yield from csv.DictReader(fh)


def coefficients(cell: str) -> int:
    """`[1, 0, 1]`: a list of coefficients, not of indices."""
    return sum(int(x) << i for i, x in enumerate(re.findall(r"\d", cell)))


def published(folder: Path, last: int) -> Side:
    out = Side()
    for r in rows_of(folder / "rank.csv"):
        n, f = int(r["stem"]), int(r["Adams_filtration"])
        if n <= last and f <= TOP:
            out.dim[n, f] = int(r["rank"])
    for (n, f), size in list(out.dim.items()):
        for i, s in enumerate(STEM):  # a product that is left out is zero
            if n + s <= last:
                out.h[i, (n, f)] = dict.fromkeys(range(size), 0)
        out.d2[n, f] = dict.fromkeys(range(size), 0)
    for i, s in enumerate(STEM):  # the file has no products with 1
        if s <= last:
            out.h[i, (0, 0)][0] = 1
    for r in rows_of(folder / "products.csv"):
        a, b = (
            (int(r[f"stem_{k}"]), int(r[f"Adams_filtration_{k}"])) for k in "12"
        )
        value = coefficients(r["product"])
        for h, x, k in ((a, b, r["index_2"]), (b, a, r["index_1"])):
            if (
                h[1] == 1
                and h[0] in STEM
                and h[0] + x[0] <= last
                and x[1] < TOP
            ):
                out.h[STEM.index(h[0]), x][int(k)] = value
    for r in rows_of(folder / "d2.csv"):
        x = int(r["stem"]), int(r["Adams_filtration"])
        if x[0] <= last and x[1] <= TOP:
            out.d2[x][int(r["index"])] = coefficients(r["target"])
    return out


def ledger_d2(r: dict[str, str]) -> list[tuple[int, int, int]] | None:
    """The summands of d_2(tau^j x) in a row of the ledger, without their powers of tau; None where it is not known."""
    if r["status"] == "survives":
        return []
    if r["status"] == "open":
        pages = r["open_pages"].split(",")
        return (
            None if {"2", "all"} & set(pages) else []
        )  # an empty list: no page
    m = re.match(r"d_(\d+)\(x\) = (.*)", r["detail"])
    if m and m[1] != "2":
        return []
    if m:
        out = []
        for term in m[2].split(" + "):
            t = re.fullmatch(r"(\d+)\.(\d+)\.(\d+)(\*tau\^\d+)?", term)
            if not t:
                return None
            out.append((int(t[1]), int(t[2]), int(t[3])))
        return out
    m = re.search(r"d_(\d+) and no shorter", r["detail"])
    return [] if m and m[1] != "2" else None


def ours(table: Path, ledger: Path, last: int) -> Side:
    out = Side()
    number: dict[tuple[int, int, int], int] = {}  # among the free classes
    free = []
    for r in rows_of(table):
        n, f = int(r["stem"]), int(r["filtration"])
        if n <= last and f <= TOP and not r["tau_torsion"]:
            number[n, f, int(r["index"])] = out.dim[n, f]
            out.dim[n, f] += 1
            free.append(r)

    def vector(places: Iterable[tuple[int, int, int]]) -> int:
        v = 0
        for p in places:
            if p in number:  # a class killed by tau is zero at tau = 1
                v ^= 1 << number[p]
        return v

    for r in free:
        n, f = int(r["stem"]), int(r["filtration"])
        k = number[n, f, int(r["index"])]
        for i, s in enumerate(STEM):
            cell = r[f"h{i}"]
            if n + s <= last and "?" not in cell:
                out.h[i, (n, f)][k] = vector(
                    (n + s, f + 1, int(t.split("*")[-1]))
                    for t in cell.split("+")
                    if t
                )
    for r in rows_of(ledger):
        x = int(r["stem"]), int(r["filtration"]), int(r["index"])
        value = ledger_d2(r) if x in number else None
        if value is not None:
            row = out.d2[x[:2]]
            v = vector(value)
            if row.setdefault(number[x], v) != v:
                raise SystemExit(f"{x}: two values of d_2 in the ledger")
    return out


class ChangeOfBasis:
    """The linear maps from our side to theirs in all bidegrees that commute with the products and, if asked, with d_2."""

    def __init__(self, a: Side, b: Side, with_d2: bool = True):
        self.a = a
        self.places = [p for p, size in a.dim.items() if size]
        self.at: dict[Place, int] = {}
        n = 0
        for p in self.places:
            self.at[p] = n
            n += a.dim[p] ** 2
        self.one = 1 << n
        self.pivot: dict[int, int] = {}
        self.consistent = True
        self.add(self.form((0, 0), 1, 0) ^ self.one)  # 1 goes to 1
        for (i, x), rows in a.h.items():
            self.commute(
                x, (x[0] + STEM[i], x[1] + 1), rows, b.h.get((i, x), {})
            )
        if with_d2:
            for x, rows in a.d2.items():
                self.commute(x, (x[0] - 1, x[1] + 2), rows, b.d2.get(x, {}))

    def form(self, p: Place, v: int, j: int) -> int:
        """The j-th coordinate of the image of v, as a linear form in the unknowns."""
        size = self.a.dim[p]
        return sum(1 << (self.at[p] + size * c + j) for c in bits(v))

    def commute(self, x: Place, to: Place, mine: Rows, theirs: Rows) -> None:
        """map(op(e)) = op(map(e)) for each basis element e of x whose op we know."""
        if not self.a.dim.get(to) or not self.a.dim.get(x):
            return
        for e, value in mine.items():
            for j in range(self.a.dim[to]):
                row = self.form(to, value, j)
                for c in range(self.a.dim[x]):
                    if theirs.get(c, 0) >> j & 1:
                        row ^= self.form(x, 1 << e, c)
                self.add(row)

    def add(self, row: int) -> None:
        while low := row & (self.one - 1):
            p = low.bit_length()
            if p not in self.pivot:
                self.pivot[p] = row
                return
            row ^= self.pivot[p]
        self.consistent &= not row

    def matrix(self, p: Place, solution: int) -> list[int]:
        size = self.a.dim[p]
        return [
            solution >> (self.at[p] + size * c) & ((1 << size) - 1)
            for c in range(size)
        ]

    def solve(self, seed: int = 1, tries: int = 200000) -> list[Place]:
        """The bidegrees where no invertible matrix was found together with the others: empty if there is a change of basis."""
        if not self.consistent:
            return self.places
        rng = random.Random(seed)
        # every unknown as a form in the free ones
        for p in sorted(self.pivot):
            row = self.pivot[p]
            for c in list(bits(row & ((1 << (p - 1)) - 1))):
                if c + 1 in self.pivot:
                    row ^= self.pivot[c + 1]
            self.pivot[p] = row
        unknowns = self.one.bit_length() - 1
        free = [c for c in range(unknowns) if c + 1 not in self.pivot]
        effect = {c: 1 << c for c in free}  # what a change of c changes
        solution = 0
        for p, row in self.pivot.items():
            if row & self.one:
                solution |= 1 << (p - 1)
            for c in bits(row & (self.one - 1) & ~(1 << (p - 1))):
                effect[c] |= 1 << (p - 1)
        owner = [p for p in self.places for _ in range(self.a.dim[p] ** 2)]
        touched = {c: {owner[u] for u in bits(e)} for c, e in effect.items()}
        moves: dict[Place, list[int]] = defaultdict(list)
        for c, places in touched.items():
            for place in places:
                moves[place].append(c)
            if rng.random() < 0.5:
                solution ^= effect[c]

        def singular(p: Place, s: int) -> bool:
            return inverse(self.matrix(p, s), self.a.dim[p]) is None

        bad = {p for p in self.places if singular(p, solution)}
        for _ in range(tries):
            movable = sorted(p for p in bad if moves[p])
            if not movable:
                break
            c = rng.choice(moves[rng.choice(movable)])
            new = solution ^ effect[c]
            after = {p for p in touched[c] if singular(p, new)}
            if len(after) <= len(bad & touched[c]) or rng.random() < 0.02:
                solution, bad = new, bad - touched[c] | after
        return sorted(bad)


def compare(a: Side, b: Side) -> dict[str, Any]:
    """Counts and lists of the three steps; the bidegrees are those of the source of d_2."""
    out: dict[str, Any] = {
        "other_dimension": sorted(
            p for p in {*a.dim, *b.dim} if a.dim.get(p, 0) != b.dim.get(p, 0)
        ),
        "other_product_rank": sorted(
            (i, *x)
            for (i, x), rows in a.h.items()
            if i < 3
            and len(rows) == a.dim[x]
            and rank(rows.values()) != rank(b.h.get((i, x), {}).values())
        ),
        "equal": [],
        "equal_and_not_zero": [],
        "different": [],
        "partly_known": [],
        "partly_known_different": [],
        "not_known": [],
    }
    for x in sorted(a.dim):
        if not a.dim[x] or not a.dim.get((x[0] - 1, x[1] + 2)):
            continue
        mine, theirs = a.d2.get(x, {}), rank(b.d2.get(x, {}).values())
        r = rank(mine.values())
        if len(mine) == a.dim[x]:
            out["equal" if r == theirs else "different"].append(x)
            if r == theirs and r:
                out["equal_and_not_zero"].append(x)
        elif not mine:
            out["not_known"].append(x)
        else:
            # what is missing can add at most one to the rank for each class
            fits = r <= theirs <= r + a.dim[x] - len(mine)
            out["partly_known"].append(x)
            if not fits:
                out["partly_known_different"].append(x)
    return out


def pack(s: Side, last: int) -> dict[str, Any]:
    """A side to a stem as plain data, for the test."""
    return {
        "dim": [[*p, n] for p, n in sorted(s.dim.items()) if p[0] <= last],
        "h": [
            [i, *x, sorted(rows.items())]
            for (i, x), rows in sorted(s.h.items())
            if x[0] + STEM[i] <= last and any(rows.values())
        ],
        "d2": [
            [*x, sorted(rows.items())]
            for x, rows in sorted(s.d2.items())
            if 0 < x[0] <= last and s.dim.get((x[0] - 1, x[1] + 2))
        ],
    }


def unpack(doc: dict[str, Any], last: int) -> Side:
    out = Side()
    for n, f, size in doc["dim"]:
        out.dim[n, f] = size
        for i, s in enumerate(STEM):
            if n + s <= last:
                out.h[i, (n, f)] = dict.fromkeys(range(size), 0)
    for i, n, f, rows in doc["h"]:
        out.h[i, (n, f)] = dict(rows)
    for n, f, rows in doc["d2"]:
        out.d2[n, f] = dict(rows)
    return out


def main() -> None:
    ap = argparse.ArgumentParser(
        description=__doc__,
        formatter_class=argparse.RawDescriptionHelpFormatter,
    )
    ap.add_argument("--ledger", type=Path, required=True)
    ap.add_argument("--reference", type=Path, required=True)
    ap.add_argument("--last", type=int, default=112)
    ap.add_argument("--fixture", nargs=2, metavar=("STEM", "FILE"))
    args = ap.parse_args()
    a = ours(TABLE, args.ledger, args.last)
    b = published(args.reference / "8021736", args.last)
    found = compare(a, b)
    for key, places in found.items():
        shown = places if len(places) <= 12 or "different" in key else "..."
        print(f"{key}: {len(places)} {shown}")
    for key in ("equal", "partly_known", "not_known"):
        total = sum(rank(b.d2[x].values()) for x in found[key])
        print(f"published rank of d_2 in {key}, added up: {total}")
    known = sum(map(len, a.d2.values()))
    print(f"d_2 known on {known} of {sum(a.dim.values())} classes")
    for with_d2 in (False, True):
        c = ChangeOfBasis(a, b, with_d2)
        print(
            f"change of basis, d_2 {'included' if with_d2 else 'left out'}: "
            f"{c.one.bit_length() - 1} unknowns, {len(c.pivot)} conditions, consistent {c.consistent}, no invertible map in {c.solve()}"
        )
    if args.fixture:
        last = int(args.fixture[0])
        doc = {
            "published_by": "Joey Beauvais-Feisthauer, Hood Chatham, Dexter Chua, doi:10.5281/zenodo.7339847, version 1.0.1, CC BY 4.0",
            "changes": f"stems 0 to {last}: dimensions, products with h_0 to h_7 and d_2 as vectors in bits; products that are zero left out",
            "last": last,
            "ours": pack(a, last),
            "published": pack(b, last),
        }
        text = json.dumps(doc, separators=(",", ":"))
        Path(args.fixture[1]).write_text(text + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
