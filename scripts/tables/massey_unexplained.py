"""Every threefold Massey product in the classical Ext at 2 that can contain one of the generators for which we know no bracket.

    uv run python scripts/tables/massey_unexplained.py WORKDIR

Compiles `massey_classical.cpp`, resolves to internal degree 95 and filtration 10 (about a quarter of an hour), takes every pair of classes of positive filtration (all
sums within a degree) with product zero, and for each target every triple <a, b, c> of the right degree. It prints the products that are nonzero modulo their
indeterminacy, as vectors over the program's own basis. Which classes the vectors are, and which of them survive, is in `proofs/unexplained-generators.md`.
"""

from __future__ import annotations

import collections
import re
import subprocess
import sys
from pathlib import Path

SOURCE = Path(__file__).with_name("massey_classical.cpp")
T, S = 95, 10
# (stem, filtration)
TARGETS = {
    "h3^2 h5": (45, 3),
    "R": (62, 10),
    "B5+D2'": (66, 10),
    "Q3": (67, 5),
    "x76,9": (76, 9),
    "h1 h4 D3": (77, 6),
    "h0^6 h4 h6": (78, 8),
    "h2 h4 h6": (81, 3),
    "x87,7": (87, 7),
}

type Degree = tuple[int, int]
type Triple = tuple[Degree, str, Degree, str, Degree, str]


class Ext:
    def __init__(self, work: Path, top: int = T, height: int = S) -> None:
        work.mkdir(parents=True, exist_ok=True)
        self.work, self.top, self.height = work, top, height
        self.program = work / "massey_classical"
        if not self.program.exists():
            subprocess.run(
                [
                    "g++",
                    "-O2",
                    "-std=c++17",
                    str(SOURCE),
                    "-o",
                    str(self.program),
                ],
                check=True,
            )
        self._run([])
        basis: dict[Degree, int] = collections.Counter()
        for line in (work / "ext.txt").read_text().split("\n"):
            if line:
                s, t, _ = map(int, line.split())
                if s > 0:
                    basis[(t - s, s)] += 1
        self.basis = dict(basis)

    def _run(self, queries: list[str]) -> list[str]:
        args = [str(self.program.resolve()), str(self.top), str(self.height)]
        if queries:
            (self.work / "queries.txt").write_text("\n".join(queries) + "\n")
            args.append("queries.txt")
        done = subprocess.run(
            args, cwd=self.work, check=True, capture_output=True, text=True
        )
        return [x for x in done.stdout.split("\n") if x]

    def vectors(self, degree: Degree) -> list[str]:
        n = self.basis.get(degree, 0)
        return [format(m, "b").zfill(n)[::-1] for m in range(1, 2**n)]

    @staticmethod
    def word(degree: Degree, vector: str) -> str:
        stem, s = degree
        return f"{s} {stem + s} {vector}"

    def products(
        self, pairs: list[tuple[Degree, str, Degree, str]]
    ) -> list[str]:
        out = self._run(
            [
                f"prod {self.word(a, x)} {self.word(b, y)}"
                for a, x, b, y in pairs
            ]
        )
        return [line.rsplit("= ", 1)[1] for line in out]

    def massey(
        self, triples: list[Triple]
    ) -> list[tuple[str, list[str]] | None]:
        """For each (a, x, b, y, c, z): the value and the indeterminacy, or None where a product is not zero."""
        results: list[tuple[str, list[str]] | None] = []
        for i in range(0, len(triples), 300):
            lines = self._run(
                [
                    f"massey {self.word(a, x)} {self.word(b, y)} {self.word(c, z)}"
                    for a, x, b, y, c, z in triples[i : i + 300]
                ]
            )
            for line in lines:
                found = re.search(r"= (\S+) ; indet:(.*)$", line)
                results.append(found and (found[1], found[2].split()))
        return results


def span(vectors: list[str]) -> set[int]:
    out = {0}
    for v in vectors:
        if v != "-":
            out |= {x ^ int(v, 2) for x in out}
    return out


def main(work: Path) -> None:
    ext = Ext(work)
    degrees = sorted(ext.basis)
    pairs = [
        (a, x, b, y)
        for a in degrees
        for b in degrees
        if a <= b
        and a[0] + b[0] <= 86
        and a[1] + b[1] <= S
        and sum(a) + sum(b) <= T
        for x in ext.vectors(a)
        for y in ext.vectors(b)
    ]
    zero: dict[tuple[Degree, str], set[tuple[Degree, str]]] = (
        collections.defaultdict(set)
    )
    for (a, x, b, y), value in zip(pairs, ext.products(pairs), strict=True):
        if set(value) <= set("0-"):
            zero[(a, x)].add((b, y))
            zero[(b, y)].add((a, x))
    for name, (stem, s) in TARGETS.items():
        triples = [
            (a, x, b, y, c, z)
            for (b, y), partners in zero.items()
            for a, x in partners
            for c, z in partners
            if a[0] + b[0] + c[0] == stem - 1
            and a[1] + b[1] + c[1] == s + 1
            and (a, x) <= (c, z)
        ]
        found = [
            (t, r)
            for t, r in zip(triples, ext.massey(triples), strict=True)
            if r and int(r[0], 2) not in span(r[1])
        ]
        print(
            f"{name} {(stem, s)}: {len(triples)} triples, {len(found)} nonzero"
        )
        for (a, x, b, y, c, z), (value, indeterminacy) in found:
            print(f"  <{a} {x}, {b} {y}, {c} {z}> = {value}  {indeterminacy}")


if __name__ == "__main__":
    main(Path(sys.argv[1]))
