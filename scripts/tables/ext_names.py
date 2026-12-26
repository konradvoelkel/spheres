"""Names for the classes of the large Ext table over C (SPEC §13.38), from the published chart data of Isaksen, Wang and Xu.

    uv run python scripts/tables/ext_names.py --reference DIR [--last 96]

DIR holds the unpacked files of Zenodo 6987157. Their names belong to a basis of their own. Both tables have the same classes in every
tridegree with the same torsion; the script looks for all identifications that respect the products with h_0, h_1, h_2, as linear
equations over F_2, modulo tau. A class gets a name, or a sum of names, if all of them give it the same one, up to multiples of tau and to
classes that a smaller power of tau kills. Written: `data/ext/names-c-2.json`."""

from __future__ import annotations

import argparse
import csv
import gzip
import json
import re
from collections import defaultdict
from collections.abc import Iterator
from dataclasses import dataclass, field
from itertools import product
from pathlib import Path

DATA = Path(__file__).resolve().parents[2] / "data" / "ext"
OUT = DATA / "names-c-2.json"
SHIFT = ((0, 0), (1, 1), (3, 2))  # stem and weight of h_0, h_1, h_2
FREE = 99  # the torsion of a free class, above every power of tau
MOST = 16  # open parameters in one tridegree that are tried out

type Tri = tuple[int, int, int]  # stem, filtration, weight

# a misprint in the published file: h_1 times the class of weight 50 in stem 93 has weight 51
WEIGHT = {"P^3 D h1 d0^2 e0": 51}
# places left without shared names: a published product there contradicts the other products
LEFT_OUT = {(82, 12, 45), (85, 13, 47)}


@dataclass
class Ours:
    place: tuple[int, int, int]  # stem, filtration, index
    kill: int
    h: list[
        set[int]
    ]  # the indices of the summands of h_i x without a power of tau


@dataclass
class Name:
    tri: Tri
    kill: (
        int | None
    )  # None: a class of an h_1-tower, which the file does not write out
    h: list[list[tuple[str, str]]] = field(default_factory=lambda: [[], [], []])
    h0_tower: bool = False


def bits(x: int) -> Iterator[int]:
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b


def read_ours(last: int) -> dict[Tri, list[Ours]]:
    out: dict[Tri, list[Ours]] = defaultdict(list)
    with gzip.open(DATA / "motivic-c-large.csv.gz", "rt") as fh:
        for r in csv.DictReader(fh):
            s, f = int(r["stem"]), int(r["filtration"])
            if not 0 < s <= last:
                continue
            h = [
                {int(t) for t in r[f"h{i}"].split("+") if t.isdigit()}
                for i in range(3)
            ]
            kill = int(r["tau_torsion"] or FREE)
            out[s, f, int(r["weight"])].append(
                Ours((s, f, int(r["index"])), kill, h)
            )
    return out


def times_h1(name: str, j: int) -> str:
    """h_1^j times a name, written as in the file: "P h1 d0", 2 -> "P h1^3 d0"."""
    if not j:
        return name
    if " + " in name:
        return f"h1^{j} ({name})"
    m = re.search(r"\bh1(?:\^(\d+))?\b", name)
    if m:
        return f"{name[: m.start()]}h1^{int(m[1] or 1) + j}{name[m.end() :]}"
    return f"{name} h1^{j}" if j > 1 else f"{name} h1"


def add_names(names: list[str]) -> str:
    """The sum of names mod 2: a summand that occurs twice cancels ("A'" and "A+A'" give "A")."""
    terms: set[str] = set()
    for n in names:
        parts = [n] if "(" in n else re.split(r"\s*\+\s*", n)
        for t in parts:
            terms ^= {t}
    return " + ".join(sorted(terms))


def read_names(path: Path, last: int) -> dict[str, Name]:
    names: dict[str, Name] = {}
    towers = []
    with path.open(encoding="utf-8") as fh:
        for r in csv.DictReader(fh):
            s = int(r["stem"])
            if not 0 < s <= last:
                continue
            # a second line "... again" gives a second summand of a product
            name = r["name"].removesuffix(" again")
            if name not in names:
                w = WEIGHT.get(name, int(r["weight"]))
                names[name] = Name(
                    (s, int(r["Adams filtration"]), w),
                    int(r["tautorsion"]) or FREE,
                )
            for i in range(3):
                target = r[f"h{i}target"]
                if target != "loc":
                    if target:
                        names[name].h[i].append((r[f"h{i}info"], target))
                elif i == 1:
                    towers.append(name)
                else:
                    names[name].h0_tower = True
    for name in towers:
        s, f, w = names[name].tri
        before = name
        for j in range(1, last - s + 1):
            here = f"{name}|{j}"
            names[here] = Name((s + j, f + j, w + j), None)
            names[before].h[1].append(("", here))
            before = here
    return names


class Matching:
    def __init__(self, ours: dict[Tri, list[Ours]], names: dict[str, Name]):
        self.ours, self.names = ours, names
        self.at: dict[Tri, list[str]] = defaultdict(list)
        for n, x in names.items():
            self.at[x.tri].append(n)
        for t in set(ours) | set(self.at):
            if len(ours.get(t, [])) != len(self.at.get(t, [])):
                raise SystemExit(f"{t}: a different number of classes")
            kills = [names[n].kill for n in self.at[t]]
            if None not in kills and sorted(k or 0 for k in kills) != sorted(
                x.kill for x in ours[t]
            ):
                raise SystemExit(f"{t}: different torsion")
        self.var: dict[tuple[str, int], int] = {}
        for t, ns in self.at.items():
            if len(ns) > 1 and t not in LEFT_OUT:
                for n in ns:
                    for j, y in enumerate(ours[t]):
                        if (names[n].kill or FREE) >= y.kill:
                            self.var[n, j] = len(self.var)
        self.nv = len(self.var)
        self.one = 1 << self.nv
        self.pivot: dict[int, int] = {}
        self.equations = 0
        self.solve()

    def entry(self, n: str, j: int) -> int:
        """The coefficient of our j-th class in the class with name n: a linear form in the unknowns."""
        if len(self.at[self.names[n].tri]) == 1:
            return self.one
        return 1 << self.var[n, j] if (n, j) in self.var else 0

    def add(self, row: int) -> None:
        self.equations += 1
        while row:
            if row == self.one:
                raise SystemExit("the products contradict each other")
            b = (row & (self.one - 1)).bit_length()
            if b not in self.pivot:
                self.pivot[b] = row
                return
            row ^= self.pivot[b]

    def solve(self) -> None:
        for n, x in self.names.items():
            if x.tri in LEFT_OUT:
                continue
            for i, (ds, dw) in enumerate(SHIFT):
                to = x.tri[0] + ds, x.tri[1] + 1, x.tri[2] + dw
                if to not in self.ours or to in LEFT_OUT:
                    continue
                if (i == 0 and x.h0_tower) or any(p == "p" for p, _ in x.h[i]):
                    continue
                targets = [m for p, m in x.h[i] if p == ""]
                if any(
                    m not in self.names or self.names[m].tri != to
                    for m in targets
                ):
                    continue
                for j, y in enumerate(self.ours[to]):
                    row = 0
                    for m in targets:
                        row ^= self.entry(m, j)
                    for c, e in enumerate(self.ours[x.tri]):
                        if y.place[2] in e.h[i]:
                            row ^= self.entry(n, c)
                    self.add(row)
        for b in sorted(self.pivot):
            r = self.pivot[b]
            for c in list(bits(r & ((1 << (b - 1)) - 1))):
                if c + 1 in self.pivot:
                    r ^= self.pivot[c + 1]
            self.pivot[b] = r

    def solutions(self, t: Tri) -> list[list[int]]:
        """The invertible matrices in a tridegree that solve the equations: for each name the sum of our classes, as bits."""
        size = len(self.at[t])
        forms = []
        for n in self.at[t]:
            row = []
            for j in range(size):
                v = self.var.get((n, j))
                if v is None:
                    row.append(0)
                elif v + 1 in self.pivot:
                    row.append(self.pivot[v + 1] ^ (1 << v))
                else:
                    row.append(1 << v)
            forms.append(row)
        free = sorted(
            {c for row in forms for f in row for c in bits(f & (self.one - 1))}
        )
        if len(free) > MOST:
            return []
        out = []
        for choice in product((0, 1), repeat=len(free)):
            on = self.one | sum(
                b << c for b, c in zip(choice, free, strict=True)
            )
            m = [
                sum(((f & on).bit_count() & 1) << j for j, f in enumerate(row))
                for row in forms
            ]
            if inverse(m, size) is not None:
                out.append(m)
        return out

    def labels(self) -> dict[tuple[int, int, int], list[str]]:
        """For every class of ours the names whose sum it is."""
        out: dict[tuple[int, int, int], list[str]] = {}
        for t, ns in self.at.items():
            xs = self.ours[t]
            if len(ns) == 1:
                out[xs[0].place] = ns
                continue
            if t in LEFT_OUT:
                continue
            found: list[set[tuple[str, ...]]] = [set() for _ in xs]
            for m in self.solutions(t):
                inv = inverse(m, len(ns)) or []
                kill = [
                    max(xs[j].kill for j in bits(row)) for row in m
                ]  # of the named class
                for j, x in enumerate(xs):
                    found[j].add(
                        tuple(
                            n
                            for c, n in enumerate(ns)
                            if inv[j] >> c & 1 and kill[c] == x.kill
                        )
                    )
            for j, x in enumerate(xs):
                if len(found[j]) == 1:
                    out[x.place] = list(found[j].pop())
        return out


def inverse(m: list[int], size: int) -> list[int] | None:
    """The inverse of a matrix over F_2 given by its rows as bits."""
    rows = [r | 1 << (size + i) for i, r in enumerate(m)]
    for c in range(size):
        p = next((i for i in range(c, size) if rows[i] >> c & 1), None)
        if p is None:
            return None
        rows[c], rows[p] = rows[p], rows[c]
        for i in range(size):
            if i != c and rows[i] >> c & 1:
                rows[i] ^= rows[c]
    return [r >> size for r in rows]


def main() -> None:
    ap = argparse.ArgumentParser(
        description=__doc__,
        formatter_class=argparse.RawDescriptionHelpFormatter,
    )
    ap.add_argument("--reference", type=Path, required=True)
    ap.add_argument("--last", type=int, default=96)
    a = ap.parse_args()
    ours = read_ours(a.last)
    m = Matching(
        ours,
        read_names(a.reference / "6987157" / "Adams-motivic-E2.csv", a.last),
    )
    labels = m.labels()
    rows = []
    for (s, f, i), ns in sorted(labels.items()):
        if not ns or len(ns) > 2:
            continue
        written = [
            times_h1(n.split("|")[0], int((n + "|0").split("|")[1])) for n in ns
        ]
        # a class of a tower is a product with h_1 of a named class; the page writes it so
        if s <= a.last - 1 and not (len(ns) == 1 and "|" in ns[0]):
            rows.append([s, f, i, add_names(written)])
    doc = {
        "authors": "Daniel C. Isaksen, Guozhen Wang, Zhouli Xu",
        "title": "Classical and C-motivic Adams charts",
        "doi": "10.5281/zenodo.6987156",
        "record": "https://zenodo.org/records/6987157",
        "license": "CC-BY-4.0",
        "file": "Adams-motivic-E2.csv",
        "changes": "the names of the classes of motivic-c-large.csv.gz, found by scripts/tables/ext_names.py from degree, torsion and the products "
        "with h_0, h_1, h_2; up to multiples of tau and classes killed by a smaller power of tau",
        "last_stem": a.last - 1,
        "columns": ["stem", "filtration", "index", "name"],
    }
    text = json.dumps(doc, ensure_ascii=False, indent=1)[:-2]
    body = ",\n".join(json.dumps(r, ensure_ascii=False) for r in rows)
    OUT.write_text(f'{text},\n "rows": [\n{body}\n ]\n}}\n', encoding="utf-8")
    free = [
        x
        for xs in ours.values()
        for x in xs
        if x.kill == FREE and x.place[0] < a.last
    ]
    print(
        f"{sum(map(len, ours.values()))} classes to stem {a.last}, {m.nv} unknowns, {m.equations} equations; {len(rows)} names written; "
        f"free classes with a name: {sum(1 for x in free if labels.get(x.place) and len(labels[x.place]) < 3)} of {len(free)}"
    )


if __name__ == "__main__":
    main()
