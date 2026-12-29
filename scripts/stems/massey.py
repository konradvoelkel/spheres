"""Massey products <a, b, c> in Ext over C at 2, with their indeterminacy, computed from a resolution that `cmot` has stored.

    uv run python scripts/stems/massey.py CMOT_SAVE_FILE --top 100 "h0, h1, h0" "h1, h0, h3 * h3"

A class is written as in `moss.py`: a sum of products of factors (`factors.csv` of `cmot_tables`), of `stem.filtration.index` and of `t` for tau, `^` as
in a name or for a power. The cocycles and the chain maps are those of `scripts/tables/massey.cpp`; here they are read as classes. A product is zero,
and a value is in the indeterminacy, in Ext as a whole: tau-torsion and all weights are part of the computation.

This is the Massey product on E_2. On E_r, r >= 3, it needs the differentials d_(r-1): `moss_brackets.py`.
"""

from __future__ import annotations

import argparse
import csv
import gzip
import itertools
import os
import subprocess
import sys
import tempfile
from collections import defaultdict
from collections.abc import Iterable, Sequence
from dataclasses import dataclass
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tables"))
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from ext_mmf import indecomposable
from ext_motivic import Bar, WeightedResolution, _express, motivic_bars

ROOT = Path(__file__).resolve().parents[2]
NAMES = ROOT / "data/ext/names-c-2.json"
SOURCE = ROOT / "scripts/tables/massey.cpp"

type Gen = tuple[
    int, int, int
]  # stem, filtration, number in the table of `cmot`


@dataclass(frozen=True)
class Class:
    """A sum of tau^p times basis classes of one degree: ((row, p), ...), the rows those of the bars."""

    stem: int
    filtration: int
    weight: int
    terms: tuple[tuple[int, int], ...]

    @property
    def degree(self) -> tuple[int, int, int]:
        return self.stem, self.filtration, self.weight

    def __bool__(self) -> bool:
        return bool(self.terms)


class Ext:
    """The classes to the internal degree `top`, and the program `massey` running beside them."""

    def __init__(
        self,
        save_file: Path | None,
        top: int,
        folder: Path,
        resolution: WeightedResolution | None = None,
    ) -> None:
        if resolution is None:
            assert save_file is not None
            resolution = indecomposable(save_file, top)
        assert save_file is not None
        self.top, self.r = top, resolution
        self.bars = motivic_bars(self.r)
        groups: dict[tuple[int, int], list[Bar]] = defaultdict(list)
        for b in self.bars:
            groups[b.s, b.t].append(b)
        self.gen: dict[Gen, Bar] = {}
        self.of_row: dict[int, Gen] = {}
        for (s, t), group in groups.items():
            group.sort(key=lambda b: b.rep.bit_length())
            for i, b in enumerate(group):
                self.gen[t - s, s, i] = b
                self.of_row[b.row] = t - s, s, i
        program = folder / "massey"
        flags = ["-O3", "-march=native", "-std=c++20", "-pthread"]
        subprocess.run(["g++", *flags, "-o", program, SOURCE], check=True)
        threads = max(1, (os.cpu_count() or 2) - 4)
        self.run = subprocess.Popen(
            [program, save_file, str(top), str(threads)],
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            text=True,
        )
        self.asked: dict[str, str] = {}

    def close(self) -> None:
        assert self.run.stdin is not None
        self.run.stdin.close()
        self.run.wait()

    def ask(self, line: str) -> str:
        if line not in self.asked:
            assert self.run.stdin is not None and self.run.stdout is not None
            self.run.stdin.write(line + "\n")
            self.run.stdin.flush()
            answer = self.run.stdout.readline().rstrip("\n")
            if not answer:
                raise RuntimeError(f"massey stopped at: {line}")
            self.asked[line] = answer
        return self.asked[line]

    # classes

    def basis(self, g: Gen, power: int = 0) -> Class:
        b = self.gen[g]
        if b.kill is not None and power >= b.kill:
            return Class(g[0], g[1], b.birth - power, ())
        return Class(g[0], g[1], b.birth - power, ((b.row, power),))

    def add(self, *classes: Class) -> Class:
        degree = {c.degree for c in classes}
        if len(degree) != 1:
            raise ValueError(f"a sum of different degrees: {sorted(degree)}")
        out: set[tuple[int, int]] = set()
        for c in classes:
            out ^= set(c.terms)
        return Class(*classes[0].degree, tuple(sorted(out)))

    def spanning(self, degree: tuple[int, int, int]) -> list[Class]:
        """An F2-basis of Ext in one degree."""
        n, f, w = degree
        out = []
        i = 0
        while (n, f, i) in self.gen:
            b = self.gen[n, f, i]
            power = b.birth - w
            if power >= 0 and (b.kill is None or power < b.kill):
                out.append(self.basis((n, f, i), power))
            i += 1
        return out

    def words(self, x: Class) -> str:
        """x for the program: its cocycle."""
        s, t = x.filtration, x.stem + x.filtration
        syms = self.r.syms[s, t]  # type: ignore[attr-defined]
        rep = 0
        for row, _ in x.terms:
            rep ^= self.bars[row].rep
        es = [e for p, e in enumerate(syms) if rep >> p & 1]
        return " ".join(map(str, (s, t, x.weight, len(es), *es)))

    def read_cocycle(self, answer: str, degree: tuple[int, int, int]) -> Class:
        n, f, w = degree
        pos = self.r.pos.get((f, n + f), {})  # type: ignore[attr-defined]
        y = 0
        for e in map(int, answer.split()[1:]):
            y ^= 1 << pos[e]
        terms = _express(self.r, y, w, f, n + f) if y else []
        return Class(n, f, w, tuple(sorted((r, p) for r, p in terms)))

    def times(self, x: Class, y: Class) -> Class:
        degree = (
            x.stem + y.stem,
            x.filtration + y.filtration,
            x.weight + y.weight,
        )
        if not x or not y:
            return Class(*degree, ())
        if degree[0] + degree[1] > self.top:
            raise ValueError(f"the product in {degree} lies beyond --top")
        # the one of the larger degree is lifted: the chain map then lands in low degrees
        if x.stem + x.filtration > y.stem + y.filtration:
            x, y = y, x
        answer = self.ask(f"P {self.words(x)} {self.words(y)}")
        return self.read_cocycle(answer, degree)

    def massey(self, a: Class, b: Class, c: Class) -> Bracket:
        ab, bc = self.times(a, b), self.times(b, c)
        degree = (
            a.stem + b.stem + c.stem + 1,
            a.filtration + b.filtration + c.filtration - 1,
            a.weight + b.weight + c.weight,
        )
        if ab or bc:
            what = [t for t, v in (("a b", ab), ("b c", bc)) if v]
            return Bracket(
                degree, None, (), " and ".join(what) + " != 0 in Ext"
            )
        n, f, w = degree
        indeterminacy = []
        for end, other in ((a, c), (c, a)):
            rest = n - end.stem, f - end.filtration, w - end.weight
            for y in self.spanning(rest):
                v = self.times(end, y)
                if v:
                    indeterminacy.append(v)
            del other
        # <a, b, c> = <c, b, a> at 2: the larger of the two ends is taken last, and only low degrees are solved
        if a.stem + a.filtration > c.stem + c.filtration:
            a, c = c, a
        answer = self.ask(f"M {self.words(a)} {self.words(b)} {self.words(c)}")
        if answer in ("ab", "bc"):
            raise RuntimeError(f"a product is zero in Ext and not in {answer}")
        value = self.read_cocycle(answer, degree)
        return Bracket(degree, value, self.reduced(indeterminacy), "")

    def cochain(self, x: Class, y: Class) -> set[int] | None:
        """u with du = x y~, as the generators on which it is 1."""
        answer = self.ask(f"B {self.words(x)} {self.words(y)}")
        return None if answer == "no" else set(map(int, answer.split()[1:]))

    def cocycle(self, x: Class) -> set[int]:
        return set(map(int, self.words(x).split()[4:]))

    def fourfold(self, a: Class, b: Class, c: Class, d: Class) -> Fourfold:
        """<a, b, c, d>: every defining system is gone through, so the values are all of them and nothing is assumed about the indeterminacy."""
        xs = (a, b, c, d)
        degree = (
            sum(x.stem for x in xs) + 2,
            sum(x.filtration for x in xs) - 2,
            sum(x.weight for x in xs),
        )
        choices = []
        for x, y in ((a, b), (b, c), (c, d)):
            u = self.cochain(x, y)
            if u is None:
                return Fourfold(degree, (), (), "a product is not zero")
            free = self.spanning(
                (
                    x.stem + y.stem + 1,
                    x.filtration + y.filtration - 1,
                    x.weight + y.weight,
                )
            )
            options = [u]
            for z in free:
                options += [o ^ self.cocycle(z) for o in options]
            choices.append(options)
        number = len(choices[0]) * len(choices[1]) * len(choices[2])
        if number > 4096:
            return Fourfold(degree, (), (), f"{number} defining systems")
        n, f, w = degree
        linear = []
        for end in (a, d):
            rest = n - end.stem, f - end.filtration, w - end.weight
            linear += [self.times(end, y) for y in self.spanning(rest)]
        span = self.reduced(linear)
        values: list[Class] = []
        for u, v, t in itertools.product(*choices):
            line = " ".join(["F", *map(self.words, xs)])
            for o in (u, v, t):
                line += f" {len(o)} " + " ".join(map(str, sorted(o)))
            answer = self.ask(line)
            if answer in ("abc", "bcd"):
                continue
            value = self.read_cocycle(answer, degree)
            if not any(
                self.inside(self.add(value, old), span) for old in values
            ):
                values.append(value)
        why = "" if values else "no choice makes both triple products zero"
        return Fourfold(degree, tuple(values), span, why)

    # linear algebra in one degree

    def vector(self, x: Class) -> int:
        out = 0
        for row, p in x.terms:
            kill = self.bars[row].kill
            if kill is None or p < kill:
                out |= 1 << row
        return out

    def reduced(self, classes: Iterable[Class]) -> tuple[Class, ...]:
        """A basis of the span."""
        pivots: dict[int, int] = {}
        out = []
        for c in classes:
            v = self.vector(c)
            while v and v.bit_length() in pivots:
                v ^= pivots[v.bit_length()]
            if v:
                pivots[v.bit_length()] = v
                out.append(c)
        return tuple(out)

    def inside(self, x: Class, span: Sequence[Class]) -> bool:
        return len(self.reduced([*span, x])) == len(self.reduced(span))


@dataclass(frozen=True)
class Fourfold:
    """The values of <a, b, c, d> are the sums of one of `values` and an element of the span of `linear`. No value: not defined."""

    degree: tuple[int, int, int]
    values: tuple[Class, ...]
    linear: tuple[Class, ...]
    reason: str


@dataclass(frozen=True)
class Bracket:
    degree: tuple[int, int, int]
    value: Class | None  # None: the bracket is not defined
    indeterminacy: tuple[Class, ...]
    reason: str


class Names:
    """The names of classes: `names-c-2.json`, and the factors of `cmot_tables`."""

    def __init__(self, ext: Ext, factors: Path, names: Path = NAMES) -> None:
        import json

        self.ext = ext
        self.gen: dict[str, Gen] = {}
        for n, f, i, name in json.loads(names.read_text("utf-8"))["rows"]:
            self.gen.setdefault(name, (n, f, i))
        with factors.open() as fh:
            for r in csv.DictReader(fh):
                if r["ring"] == "S":
                    self.gen[r["factor"]] = (
                        int(r["stem"]),
                        int(r["filtration"]),
                        int(r["class"]),
                    )
        self.text = {g: name for name, g in reversed(self.gen.items())}
        # a name stands for its class only up to these, (tau power, number) in the same stem and filtration (`sphere.csv` of `cmot_tables`)
        self.modulo: dict[Gen, list[tuple[int, int]]] = {}
        table = factors.parent / "sphere.csv.gz"
        if table.exists():
            with gzip.open(table, "rt") as fh:
                for r in csv.DictReader(fh):
                    if r["modulo"] != "-":
                        g = (
                            int(r["stem"]),
                            int(r["filtration"]),
                            int(r["index"]),
                        )
                        self.modulo[g] = [
                            (int(p), int(i))
                            for p, i in (
                                t[4:].split("*") if "*" in t else ("0", t)
                                for t in r["modulo"].split()
                            )
                        ]

    def ambiguity(self, x: Class) -> list[Class]:
        """What the names of the classes in x leave open."""
        out = []
        for row, power in x.terms:
            n, f, i = self.ext.of_row[row]
            for more, j in self.modulo.get((n, f, i), []):
                y = self.ext.basis((n, f, j), power + more)
                if y and y.degree == x.degree:
                    out.append(y)
        return out

    def one(self, name: str) -> Class:
        if name in self.gen:
            return self.ext.basis(self.gen[name])
        if name == "1":
            return self.ext.basis((0, 0, 0))
        if name.count(".") == 2:
            n, f, i = map(int, name.split("."))
            return self.ext.basis((n, f, i))
        head, _, power = name.partition("^")
        if head == "t" and (not power or power.isdigit()):
            return self.ext.basis((0, 0, 0), int(power or 1))
        if head in self.gen and power.isdigit():
            return self.read(" * ".join([head] * int(power)))
        raise KeyError(name)

    def read(self, text: str) -> Class:
        if text.startswith("(") and text.endswith(") / t"):
            x = self.read(text[1:-5])
            found = [
                y
                for y in self.ext.spanning((x.stem, x.filtration, x.weight + 1))
                if self.ext.times(self.one("t"), y) == x
            ]
            if len(found) != 1:
                raise KeyError(
                    f"{len(found)} classes y with t y = {text[1:-5]}"
                )
            return found[0]
        if text in self.gen:
            return self.ext.basis(self.gen[text])
        terms = []
        for term in text.split(" + "):
            got: Class | None = None
            for part in term.split("*"):
                nxt = self.one(part.strip())
                got = nxt if got is None else self.ext.times(got, nxt)
            assert got is not None
            terms.append(got)
        return self.ext.add(*terms)

    def show(self, x: Class) -> str:
        if not x:
            return "0"
        out = []
        for row, p in x.terms:
            g = self.ext.of_row[row]
            tau = "" if not p else "t " if p == 1 else f"t^{p} "
            out.append(tau + self.text.get(g, ".".join(map(str, g))))
        return " + ".join(out)


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("save_file", type=Path)
    ap.add_argument("bracket", nargs="+", metavar="A, B, C")
    ap.add_argument("--top", type=int, default=100)
    ap.add_argument("--factors", type=Path, required=True)
    args = ap.parse_args()
    with tempfile.TemporaryDirectory() as folder:
        ext = Ext(args.save_file, args.top, Path(folder))
        names = Names(ext, args.factors)
        for text in args.bracket:
            xs = [names.read(x) for x in text.split(", ")]
            if len(xs) == 4:
                four = ext.fourfold(*xs)
                values = " or ".join(map(names.show, four.values))
                more = ", ".join(map(names.show, four.linear)) or "0"
                print(
                    f"<{text}> in {four.degree} = {values or four.reason}, "
                    f"plus the span of {{{more}}}"
                )
                continue
            a, b, c = xs
            got = ext.massey(a, b, c)
            if got.value is None:
                print(f"<{text}> in {got.degree}: not defined, {got.reason}")
                continue
            more = ", ".join(map(names.show, got.indeterminacy)) or "0"
            print(
                f"<{text}> in {got.degree} = {names.show(got.value)}, "
                f"indeterminacy {{{more}}}"
            )
        ext.close()


if __name__ == "__main__":
    main()
