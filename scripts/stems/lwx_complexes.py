"""Lin, Wang and Xu's classical tables (Zenodo 14875701) for a ring and modules over it: bases, maps, differentials.

    uv run python scripts/stems/lwx_complexes.py TABLES   # check the bases of S, S/2, C eta and P = CW_2_V_eta

A monomial of a module is a monomial of the ring and one generator of the module. Their file of bases of P is empty, so bases are built here
from the relations; the order within a degree is the one their other files of bases have, and `main` checks it and exactness.
"""

from __future__ import annotations

import csv
import sys
from collections import defaultdict
from collections.abc import Callable
from pathlib import Path
from typing import Any

sys.path.append(str(Path(__file__).resolve().parents[1] / "tables"))

from tmf_map import Ring, monomial

type Mono = tuple[tuple[int, ...], int]  # ring monomial, module generator
type Deg = tuple[int, int]  # stem, filtration
type Column = Callable[[Any], int]  # a basis monomial to its image

NAMES = {"S0": "S", "C2": "C2", "Ceta": "Ceta", "CW_2_V_eta": "P"}


class Unknown(Exception):
    pass


def read(path: Path) -> list[dict[str, str]]:
    with path.open(encoding="utf-16") as fh:
        return list(csv.DictReader(fh))


def numbers(text: str) -> list[int]:
    return [int(x) for x in text.split(",")] if text else []


def term(text: str) -> Mono:
    """`0,2,3` is h_0^2 times the module generator 3."""
    *ring, gen = numbers(text)
    return tuple(
        g for g, e in zip(ring[::2], ring[1::2], strict=True) for _ in range(e)
    ), gen


class Sphere:
    def __init__(self, folder: Path, last: int, high: int) -> None:
        gens = read(folder / "S0_AdamsE2_generators.csv")
        self.names = [g["name"] for g in gens]
        self.degrees = [(int(g["stem"]), int(g["s"])) for g in gens]
        self.ring = Ring(
            self.degrees,
            [r["rel"] for r in read(folder / "S0_AdamsE2_relations.csv")],
        )
        self.basis: dict[Deg, list[tuple[int, ...]]] = defaultdict(list)
        for r in read(folder / "S0_AdamsE2_basis.csv"):
            k = int(r["stem"]), int(r["s"])
            if k[0] <= last and k[1] <= high:
                assert int(r["index"]) == len(self.basis[k])
                self.basis[k].append(monomial(r["mon"]))
        self.index = {
            m: i for ms in self.basis.values() for i, m in enumerate(ms)
        }

    def vector(self, p: Any) -> int:
        return sum(1 << self.index[m] for m in p)

    def name(self, m: Any) -> str:
        if isinstance(m, tuple) and m and isinstance(m[0], tuple):
            ring, gen = m
            return f"{self.name(ring)}[{gen}]"
        out = []
        for g in sorted(set(m)):
            n = self.names[g]
            e = m.count(g)
            out.append(n + (f"^{e}" if e > 1 else ""))
        return " ".join(out) or "1"


class Module:
    def __init__(
        self, sphere: Sphere, folder: Path, name: str, last: int, high: int
    ) -> None:
        self.sphere = sphere
        gens = read(folder / f"{name}_AdamsE2_generators.csv")
        self.degrees = [(int(g["stem"]), int(g["s"])) for g in gens]
        self.rules: dict[int, list[tuple[Mono, list[Mono]]]] = defaultdict(list)
        for r in read(folder / f"{name}_AdamsE2_relations.csv"):
            lead, *rest = r["rel"].split(";")
            m = term(lead)
            self.rules[m[1]].append((m, [term(t) for t in rest]))
        self.normal: dict[Mono, frozenset[Mono]] = {}
        ring = [m for ms in sphere.basis.values() for m in ms]
        self.basis: dict[Deg, list[Mono]] = defaultdict(list)
        for g, (n, s) in enumerate(self.degrees):
            for mono in ring:
                a, b = sphere.ring.degree(mono)
                if (
                    n + a <= last
                    and s + b <= high
                    and self.lead(mono, g) is None
                ):
                    self.basis[n + a, s + b].append((mono, g))
        # their order: by descending generator, then descending ring monomial; `main` checks it against their files
        for ms in self.basis.values():
            ms.sort(key=lambda t: (t[1], t[0]), reverse=True)
        self.index = {
            m: i for ms in self.basis.values() for i, m in enumerate(ms)
        }

    def lead(
        self, m: tuple[int, ...], g: int
    ) -> tuple[tuple[int, ...], list[Mono]] | None:
        for (d, _), rest in self.rules[g]:
            q = self.sphere.ring.divide(m, d)
            if q is not None:
                return q, rest
        return None

    def reduce(self, m: tuple[int, ...], g: int) -> frozenset[Mono]:
        key = m, g
        if key not in self.normal:
            out: frozenset[Mono] = frozenset()
            nf = self.sphere.ring.reduce(m)
            if nf != frozenset({m}):
                for t in nf:
                    out ^= self.reduce(t, g)
            else:
                found = self.lead(m, g)
                if found is None:
                    out = frozenset({key})
                else:
                    q, rest = found
                    for t, h in rest:
                        out ^= self.reduce(tuple(sorted(q + t)), h)
            self.normal[key] = out
        return self.normal[key]

    def times(self, m: tuple[int, ...], v: frozenset[Mono]) -> frozenset[Mono]:
        out: frozenset[Mono] = frozenset()
        for t, g in v:
            out ^= self.reduce(tuple(sorted(m + t)), g)
        return out

    def vector(self, p: frozenset[Mono]) -> int:
        return sum(1 << self.index[m] for m in p)


def images(folder: Path, name: str) -> dict[int, str]:
    return {int(r["id"]): r["map"] for r in read(folder / f"{name}.csv")}


def poly(text: str, module: bool) -> frozenset[Any]:
    if not text:
        return frozenset()
    return frozenset(
        term(t) if module else monomial(t) for t in text.split(";")
    )


class Complexes:
    """S, the three modules, and the maps as columns: (source, degree) -> one vector per basis element."""

    def __init__(self, folder: Path, last: int, high: int) -> None:
        self.folder, self.last, self.high = folder, last, high
        self.s = s = Sphere(folder, last + 2, high)
        self.m = {
            NAMES[n]: Module(s, folder, n, last, high)
            for n in ("C2", "Ceta", "CW_2_V_eta")
        }
        self.basis: dict[str, dict[Deg, Any]] = {
            "S": s.basis,
            **{k: m.basis for k, m in self.m.items()},
        }
        h0, h1 = self.generator(0, 1), self.generator(1, 1)
        c2, ce, p = self.m["C2"], self.m["Ceta"], self.m["P"]

        def unit(target: Module) -> Column:
            return lambda m: target.vector(target.reduce(m, 0))

        def on_generators(
            source: Module, target: Module | None, table: str
        ) -> Column:
            image = images(folder, table)

            def f(m: tuple[tuple[int, ...], int]) -> int:
                ring, g = m
                value = poly(image[g], target is not None)
                # an index out of range is their mark for an image they do not give
                known = len(target.degrees) if target else len(s.degrees)
                if any(
                    (t[1] if target else max(t, default=0)) >= known
                    for t in value
                ):
                    raise Unknown
                if target is None:
                    out: frozenset[object] = frozenset()
                    for t in value:
                        out ^= s.ring.reduce(tuple(sorted(ring + t)))
                    return s.vector(out)
                return target.vector(target.times(ring, value))

            return f

        # name, source, target, shift, function of a basis monomial of the source
        self.maps: list[tuple[str, str, str, Deg, Column]] = [
            (
                "two",
                "S",
                "S",
                (0, 1),
                lambda m: s.vector(s.ring.reduce(tuple(sorted((*m, h0))))),
            ),
            (
                "eta",
                "S",
                "S",
                (1, 1),
                lambda m: s.vector(s.ring.reduce(tuple(sorted((*m, h1))))),
            ),
            ("i C2", "S", "C2", (0, 0), unit(c2)),
            (
                "q C2",
                "C2",
                "S",
                (-1, 0),
                on_generators(c2, None, "map_C2_to_S0"),
            ),
            ("i Ceta", "S", "Ceta", (0, 0), unit(ce)),
            (
                "q Ceta",
                "Ceta",
                "S",
                (-2, 0),
                on_generators(ce, None, "map_Ceta_to_S0"),
            ),
            (
                "i eta",
                "S",
                "C2",
                (1, 1),
                lambda m: c2.vector(c2.reduce(tuple(sorted((*m, h1))), 0)),
            ),
            (
                "a C2",
                "C2",
                "P",
                (0, 0),
                on_generators(c2, p, "map_C2_to_CW_2_V_eta"),
            ),
            (
                "q two",
                "P",
                "S",
                (-2, 0),
                on_generators(p, None, "map_CW_2_V_eta__S2"),
            ),
            (
                "i two",
                "S",
                "Ceta",
                (0, 1),
                lambda m: ce.vector(ce.reduce(tuple(sorted((*m, h0))), 0)),
            ),
            (
                "a Ceta",
                "Ceta",
                "P",
                (0, 0),
                on_generators(ce, p, "map_Ceta_to_CW_2_V_eta"),
            ),
            (
                "q one",
                "P",
                "S",
                (-1, 0),
                on_generators(p, None, "map_CW_2_V_eta__S1"),
            ),
        ]
        self.columns: dict[tuple[str, Deg], list[int]] = {}

    def generator(self, stem: int, s: int) -> int:
        return self.s.degrees.index((stem, s))

    def column(self, name: str, deg: Deg) -> list[int] | None:
        """None if the target is outside the range."""
        if (name, deg) not in self.columns:
            _, src, _to, shift, f = next(m for m in self.maps if m[0] == name)
            there = deg[0] + shift[0], deg[1] + shift[1]
            if there[0] > self.last or there[1] > self.high:
                return None
            try:
                self.columns[name, deg] = [
                    f(m) for m in self.basis[src].get(deg, ())
                ]
            except Unknown:
                return None
        return self.columns[name, deg]


# the four cofibre sequences A -f-> B -g-> C -p-> A
SEQUENCES = [
    ("two", "i C2", "q C2"),
    ("eta", "i Ceta", "q Ceta"),
    ("i eta", "a C2", "q two"),
    ("i two", "a Ceta", "q one"),
]


def rank(vectors: list[int]) -> int:
    rows: dict[int, int] = {}
    for v in vectors:
        while v and v.bit_length() in rows:
            v ^= rows[v.bit_length()]
        if v:
            rows[v.bit_length()] = v
    return len(rows)


def exactness(c: Complexes, last: int, high: int) -> tuple[int, list[str]]:
    """At the three places of each sequence: the composite is 0 and rank in + rank out = dimension."""
    bad, count = [], 0
    ends = {n: (src, to, shift) for n, src, to, shift, _ in c.maps}
    for f, g, p in SEQUENCES:
        for a, b in ((f, g), (g, p), (p, f)):
            _, mid, sh = ends[a]
            for n in range(last + 1):
                for s in range(1, high + 1):
                    before = n - sh[0], s - sh[1]
                    into = (
                        c.column(a, before)
                        if before[0] >= 0 and before[1] >= 0
                        else []
                    )
                    out = c.column(b, (n, s))
                    if into is None or out is None:
                        continue
                    count += 1
                    dim = len(c.basis[mid].get((n, s), ()))
                    zero = True
                    for v in into:
                        w = 0
                        for k in range(v.bit_length()):
                            if v >> k & 1:
                                w ^= out[k]
                        zero &= not w
                    if not zero or rank(into) + rank(out) != dim:
                        bad.append(
                            f"{a}, {b} at {mid} {(n, s)}: {rank(into)}+{rank(out)} != {dim}, composite zero {zero}"
                        )
    return count, bad


def main() -> None:
    folder = Path(sys.argv[1])
    last, high = 99, 40
    c = Complexes(folder, last, high)
    for name in ("C2", "Ceta"):
        theirs: dict[Deg, list[Mono]] = defaultdict(list)
        for r in read(folder / f"{name}_AdamsE2_basis.csv"):
            k = int(r["stem"]), int(r["s"])
            if k[0] <= last and k[1] <= high:
                theirs[k].append(term(r["mon"]))
        diff = [
            k
            for k in set(theirs) | set(c.m[name].basis)
            if theirs.get(k, []) != c.m[name].basis.get(k, [])
        ]
        print(
            name,
            "degrees",
            len(theirs),
            "differ from their basis:",
            len(diff),
            sorted(diff)[:4],
        )
    for file, name in NAMES.items():
        rows: dict[Deg, int] = defaultdict(int)
        for r in read(folder / f"{file}_AdamsE2_ss.csv"):
            k = int(r["stem"]), int(r["s"])
            if k[0] <= last and k[1] <= high:
                rows[k] += 1
        diff = [
            k
            for k in set(rows) | set(c.basis[name])
            if k[0] <= last and rows.get(k, 0) != len(c.basis[name].get(k, []))
        ]
        print(
            name,
            "degrees whose dimension differs from the table of differentials:",
            len(diff),
            sorted(diff)[:4],
        )
    count, bad = exactness(c, last - 2, high - 2)
    print("exactness:", count, "places,", len(bad), "fail", bad[:6])
    print(
        "largest dimension",
        max(len(v) for b in c.basis.values() for v in b.values()),
    )


if __name__ == "__main__":
    main()
