"""The unit map of mmf on Ext over C at the prime 2: Ext over the motivic Steenrod algebra A -> Ext over A(2).

It is computed, not read from a table: `unit_map_mmf.cpp` lifts the identity of F2[tau] to a map from a resolution over A(2) (`ext_motivic.py`) to
the resolution over A of the program `cmot`. The classes on both sides are those of the persistence algorithm in `ext_motivic.py`. A class of the sphere
has the number that it has in the tables of `cmot_tables` (`sphere.csv`), a class of mmf the number of its row in `motivic-c-A2-2.json` among the rows of its
stem and filtration.

`Unit.check` tests what a chain map must satisfy and what the program does not use: phi(h_i x) = h_i phi(x) for i = 0, 1, 2, with the products found on each side alone.

    uv run python scripts/tables/ext_mmf.py CMOT_SAVE_FILE --top 140 --stem 96 --out FOLDER

writes FOLDER/mmf.csv (Ext over A(2)), FOLDER/unit.csv (the map) and FOLDER/products-mmf.csv (products with the named generators of Ext over A(2)). Most of
the time goes into the resolution over A(2); it needs a minute and a half to t = 140.
"""

from __future__ import annotations

import argparse
import csv
import os
import struct
import subprocess
import sys
import tempfile
from collections import defaultdict
from functools import cache
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from ext_certificate_cmot import MARKER, number, operations
from ext_motivic import (
    HOPF,
    HOPF_WEIGHT,
    Bar,
    WeightedResolution,
    _express,
    literature_names,
    motivic_bars,
    motivic_products,
)

HERE = Path(__file__).resolve().parent

type Dual = dict[tuple[int, int], list[int]]
type Sum = list[list[int]]  # [row, p]: tau^p times the class of the row


@cache
def place(d: int) -> dict[int, int]:
    """The number of a monomial in the order of `cmot`."""
    return {number(x): k for k, x in enumerate(operations(d))}


@cache
def kept(d: int) -> dict[int, int]:
    """The operations that give Ext and the products with h_0, h_1, h_2: number in the order of `cmot` -> monomial."""
    if d == 0:
        return {0: 1}
    return {place(d)[HOPF[i]]: HOPF[i] for i in HOPF if 2**i == d}


def save(r: WeightedResolution, path: Path) -> None:
    """A resolution of `ext_motivic.py` as a save file of `cmot`."""
    todo: dict[int, list[tuple[int, int]]] = defaultdict(list)
    for s, gens in enumerate(r.gens):
        for i, (t, _) in enumerate(gens):
            todo[t].append((s, i))
    with path.open("wb") as fh:
        for t in range(r.top + 1):
            for s, i in todo[t]:
                blocks: dict[int, list[int]] = defaultdict(list)
                for j, m in r.diff[s - 1][i] if s else ():
                    blocks[j].append(place(t - r.gens[s - 1][j][0])[m])
                fh.write(struct.pack("<4I", s, t, r.gens[s][i][1], len(blocks)))
                for j, ks in blocks.items():
                    fh.write(struct.pack("<3I", j, len(ks), 0))
                    fh.write(struct.pack(f"<{len(ks)}H", *ks))
            fh.write(struct.pack("<2I", MARKER, t))


def indecomposable(path: Path, top: int) -> WeightedResolution:
    """The resolution in a save file to degree `top`, of its differentials only the terms in `kept`."""
    r = WeightedResolution(-1)
    r.top = top
    r.gens = [[] for _ in range(2 * top + 6)]
    r.diff = [[] for _ in range(2 * top + 6)]
    pending: list[tuple[int, int, int, list[tuple[int, tuple[int, ...]]]]] = []
    last = -1
    with path.open("rb") as fh:

        def words(n: int) -> tuple[int, ...]:
            data = fh.read(4 * n)
            if len(data) < 4 * n:
                raise ValueError(f"the file is complete to degree {last} only")
            return struct.unpack(f"<{n}I", data)

        while last < top:
            s, t = words(2)
            if s == MARKER:
                if t == MARKER:
                    pending = []
                    continue
                last = t
                for a, u, w, blocks in pending:
                    if u > t:
                        continue
                    r.gens[a].append((u, w))
                    if a:
                        r.diff[a - 1].append(
                            [
                                (j, m)
                                for j, ks in blocks
                                for k, m in kept(
                                    u - r.gens[a - 1][j][0]
                                ).items()
                                if k in ks
                            ]
                        )
                pending = [g for g in pending if g[1] > t]
                continue
            w, count = words(2)
            blocks = []
            for _ in range(count):
                j, m, n = words(3)
                blocks.append(
                    (j, struct.unpack(f"<{m + n}H", fh.read(2 * (m + n))))
                )
            pending.append((s, t, w, blocks))
    return r


class Lifts:
    """The program `unit_map_mmf`, compiled, with the resolution over A(2) in a file."""

    def __init__(self, small: WeightedResolution, stem: int, folder: Path):
        self.top, self.stem, self.d = small.top, stem, folder / "d.bin"
        self.program = folder / "unit_map_mmf"
        save(small, self.d)
        flags = ["-O3", "-march=native", "-std=c++20", "-pthread"]
        source = HERE / "unit_map_mmf.cpp"
        subprocess.run(["g++", *flags, "-o", self.program, source], check=True)

    def run(self, c: Path | str, text: str = "") -> str:
        threads = max(1, (os.cpu_count() or 2) - 2)
        numbers = map(str, (self.top, self.stem, threads))
        done = subprocess.run(
            [self.program, c, self.d, *numbers],
            input=text,
            check=True,
            stdout=subprocess.PIPE,
            text=True,
        )
        return done.stdout

    @staticmethod
    def dual(text: str) -> dict[tuple[int, int], list[int]]:
        """(s, g), g a generator of the target -> the generators in the filtration s of D with g in their image."""
        out: dict[tuple[int, int], list[int]] = defaultdict(list)
        for line in text.splitlines():
            s, e, *gs = map(int, line.split())
            for g in gs:
                out[s, g].append(e)
        return out

    def products(self, xs: list[Bar], r: WeightedResolution) -> list[Dual]:
        """For each class x of Ext over A(2) the lift of x."""
        lines = []
        for x in xs:
            syms = r.syms[x.s, x.t]  # type: ignore[attr-defined]
            es = [e for p, e in enumerate(syms) if x.rep >> p & 1]
            lines.append(" ".join(map(str, (x.s, x.t, x.birth, *es))))
        parts = self.run("=", "\n".join(lines) + "\n").split("x\n")[1:]
        return [self.dual(p) for p in parts]


class Unit:
    """Both sides with their classes, and phi of every class of the sphere with stem <= `stem` and t <= `top`."""

    def __init__(self, save_file: Path, top: int, stem: int) -> None:
        self.top, self.stem = top, stem
        self.small = WeightedResolution(top, 2)
        self.mmf = motivic_bars(self.small)
        self.sphere_resolution = r = indecomposable(save_file, top)
        self.sphere = motivic_bars(r)
        with tempfile.TemporaryDirectory() as name:
            lifts = Lifts(self.small, stem, Path(name))
            self.dual = lifts.dual(lifts.run(save_file))
            found = generators(self.mmf, top)
            duals = lifts.products(list(found.values()), self.small)
        self.products = {
            name: [
                self.value(self.small, b, x, dual)
                if b.t + x.t <= top and b.t - b.s + x.t - x.s <= stem
                else None
                for b in self.mmf
            ]
            for (name, x), dual in zip(found.items(), duals, strict=True)
        }
        self.phi = [
            self.of(b) if b.t - b.s <= stem else None for b in self.sphere
        ]
        self.number = numbers(self.sphere)
        self.number_mmf = numbers(self.mmf, by_row=True)

    def of(self, b: Bar) -> Sum:
        return self.value(self.sphere_resolution, b, None, self.dual)

    def value(
        self, source: WeightedResolution, b: Bar, x: Bar | None, dual: Dual
    ) -> Sum:
        """The image of the class b in Ext over A(2): under phi, or multiplied by x."""
        s, t, w = (x.s, x.t, x.birth) if x else (0, 0, 0)
        syms = source.syms[b.s, b.t]  # type: ignore[attr-defined]
        pos = self.small.pos.get((b.s + s, b.t + t), {})  # type: ignore[attr-defined]
        y = 0
        for p, g in enumerate(syms):
            if b.rep >> p & 1:
                for e in dual.get((b.s + s, g), ()):
                    if self.small.gens[b.s + s][e][0] == b.t + t:
                        y ^= 1 << pos[e]
        return _express(self.small, y, b.birth + w, b.s + s, b.t + t)

    def add(self, a: Sum, b: Sum, power: int = 0) -> Sum:
        """a + tau^power b, in one degree of Ext over A(2)."""
        out = {term[0]: term[1] for term in a}
        for row, p in b:
            kill = self.mmf[row].kill
            if kill is not None and p + power >= kill:
                continue
            if row in out:
                del out[row]
            else:
                out[row] = p + power
        return sorted([row, p] for row, p in out.items())

    def check(self) -> int:
        """phi(h_i x) = h_i phi(x), and tau^k phi(x) = 0 if tau^k x = 0; returns the number of products that are not zero in mmf."""
        here = motivic_products(self.sphere_resolution, self.sphere)
        there = motivic_products(self.small, self.mmf)
        count = 0
        for b, image in zip(self.sphere, self.phi, strict=True):
            if image is None:
                continue
            if b.kill is not None and self.add([], image, b.kill):
                raise ArithmeticError(f"phi is not linear over tau at {b.row}")
            for i in HOPF_WEIGHT:
                if b.t + 2**i > self.top or b.t - b.s + 2**i - 1 > self.stem:
                    continue
                left: Sum = []
                for row, p in here[b.row][i]:
                    value = self.phi[row]
                    assert value is not None
                    left = self.add(left, value, p)
                right: Sum = []
                for row, p in image:
                    right = self.add(right, there[row][i], p)
                if left != right:
                    raise ArithmeticError(
                        f"phi(h{i} x) != h{i} phi(x), {b.row}"
                    )
                count += bool(right)
        for i in HOPF_WEIGHT:
            for one, two in zip(there, self.products[f"h{i}"], strict=True):
                if two is not None and one[i] != two:
                    raise ArithmeticError(f"two values of a product with h{i}")
        return count


def generators(bars: list[Bar], top: int) -> dict[str, Bar]:
    """The generators of Ext over A(2) over C that Isaksen names, where the degree has a single class."""
    at: dict[tuple[int, ...], list[Bar]] = defaultdict(list)
    for b in bars:
        at[b.t - b.s, b.s, b.birth].append(b)
    named = literature_names("A(2)", "C", top)
    return {name: at[d][0] for d, name in named if len(at[d]) == 1}


def numbers(bars: list[Bar], by_row: bool = False) -> list[int]:
    """The number of each class in its stem and filtration: in the tables of `cmot` they are in order of the leading generator."""
    groups: dict[tuple[int, int], list[Bar]] = defaultdict(list)
    for b in bars:
        groups[b.s, b.t].append(b)
    out = [0] * len(bars)
    for group in groups.values():
        if not by_row:
            group.sort(key=lambda b: b.rep.bit_length())
        for n, b in enumerate(group):
            out[b.row] = n
    return out


def cell(u: Unit, image: Sum | None) -> str:
    """tau^p*n + ..., n the number of a class of mmf; - is zero, ? not computed."""
    if image is None:
        return "?"
    terms = [
        f"tau^{p}*{u.number_mmf[row]}" if p else str(u.number_mmf[row])
        for row, p in image
    ]
    return "+".join(terms) or "-"


def write(u: Unit, folder: Path) -> None:
    folder.mkdir(parents=True, exist_ok=True)
    head = ["stem", "filtration", "weight", "index", "tau_torsion"]

    def start(b: Bar, number: int) -> list[object]:
        kill = "free" if b.kill is None else b.kill
        return [b.t - b.s, b.s, b.birth, number, kill]

    with (folder / "mmf.csv").open("w", newline="") as fh:
        out = csv.writer(fh, lineterminator="\n")
        out.writerow(head)
        for b in u.mmf:
            out.writerow(start(b, u.number_mmf[b.row]))
    with (folder / "unit.csv").open("w", newline="") as fh:
        out = csv.writer(fh, lineterminator="\n")
        out.writerow([*head, "image"])
        for b, image in zip(u.sphere, u.phi, strict=True):
            if image is not None:
                out.writerow([*start(b, u.number[b.row]), cell(u, image)])

    names = list(u.products)
    with (folder / "products-mmf.csv").open("w", newline="") as fh:
        out = csv.writer(fh, lineterminator="\n")
        out.writerow(["stem", "filtration", "index", *names])
        for b in u.mmf:
            row = [cell(u, u.products[name][b.row]) for name in names]
            out.writerow([b.t - b.s, b.s, u.number_mmf[b.row], *row])


def main() -> None:
    ap = argparse.ArgumentParser(description=(__doc__ or "").splitlines()[0])
    ap.add_argument("save_file", type=Path)
    ap.add_argument("--top", type=int, default=140)
    ap.add_argument("--stem", type=int, default=96)
    ap.add_argument("--out", type=Path, required=True)
    args = ap.parse_args()
    u = Unit(args.save_file, args.top, args.stem)
    count = u.check()
    write(u, args.out)
    nonzero = sum(bool(x) for x in u.phi)
    print(
        f"{len(u.phi)} classes of the sphere, {nonzero} not zero in mmf; {count} products that are not zero agree"
    )


if __name__ == "__main__":
    main()
