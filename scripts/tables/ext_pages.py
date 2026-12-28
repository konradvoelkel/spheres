"""The pages after E_4 of the classical Adams spectral sequence at 2, by the Leibniz rule, and the bounds that follow.

    uv run python scripts/tables/ext_pages.py --reference DIR --algnov FILE [--seed 90] [--ledger FILE] [--classes FILE] [--lwx S0_AdamsE2_ss.csv] [--out FILE]

`scripts/tables/ext_bounds.py` finds d_3 to stem 153 from weights, the cofibre of tau and the Leibniz rule. This goes on page by
page. E_(r+1) is computed in each bidegree where the d_r out of it and into it are known; elsewhere it is *unknown*, and no
equation uses it. On each page the entries of d_r are unknowns over F_2, with these equations:

1. Published values, source stem <= --seed: the chart of Isaksen, Wang and Xu (Zenodo 6987157). Used where the chart has as
   many classes on the page as we do; then no d_r in the chart means zero, and one from a line to a line is that map.
   Not used in the bidegrees of DISPUTED.
2. --ledger: the classical differentials of `cofibre_transport.py`, where a line of the page maps to a line. With --seed 0 no
   published d_r of the sphere with r > 2 is used.
3. --tmf: naturality under the unit map of tmf (`tmf_map.py`), with the published differentials of tmf.
4. d_r(ab) = d_r(a)b + a d_r(b) for every generator a of the page and every basis class b.

--classes: `classes.csv` of the engine (`spectra_tables.py`), its verdict on every vector and not on the basis alone. In the least weight of a stem
Ext over C is the classical one there and in the stems beside it, so a vector that supports a differential there is no classical permanent
cycle. The permanent cycles are a subspace without such vectors; what its largest dimension leaves is a third bound for the loss in a bidegree.

The rank of d_r on the classes where all solutions agree is a lower bound for its rank, as in `ext_bounds.py`, so the upper
bounds for the stems fall. --lwx compares with the table of Lin, Wang and Xu (Zenodo 14272279). No value of that table is used; it only
helped to choose DISPUTED, the bidegrees where the chart is not used.
"""

from __future__ import annotations

import argparse
import csv
import json
import re
from collections import Counter, defaultdict
from pathlib import Path
from typing import Any

import ext_bounds as eb
import tmf_map
from ext_bounds import Bideg, Quotient, Span, bits

LAST_PAGE = 12
# Sources of differentials after d_3 in stems <= 91 on which the chart of Isaksen, Wang and Xu says "possible", or that it and
# the table of Lin, Wang and Xu give differently or leave open. (70,4) and (71,5): corrected in arXiv 2408.00987, section 1.2.
DISPUTED = frozenset(
    {
        (67, 5),
        (70, 4),
        (70, 14),
        (71, 5),
        (73, 7),
        (79, 5),
        (80, 5),
        (83, 5),
        (85, 5),
        (85, 6),
    }
    | {(86, 22), (87, 5), (87, 7), (87, 10), (91, 6)}
)
type Matrix = list[int]


class Chart:
    """The published differentials after d_2: how many classes each page has, and the rank of each d_r."""

    def __init__(self, path: Path) -> None:
        self.classes: Counter[Bideg] = Counter()
        targets: dict[tuple[Bideg, int], set[str]] = defaultdict(set)
        for r in eb.rows(path):
            k = eb.bideg(r)
            if not r["name"].endswith(" again"):
                self.classes[k] += 1
            if r["drinfo"].isdigit():
                targets[k, int(r["drinfo"])].add(r["drtarget"])
        # two classes with one target give rank one
        self.rank = Counter({kr: len(t) for kr, t in targets.items()})

    def dim(self, k: Bideg, r: int) -> int:
        out = sum(self.rank[k, q] for q in range(3, r))
        return (
            self.classes[k]
            - out
            - sum(self.rank[(k[0] + 1, k[1] - q), q] for q in range(3, r))
        )


class Ledger:
    """The classical differentials d_r, r > 2, of a ledger of `cofibre_transport.py`, by source and page.

    Not those of rule C: they come from this program, and the page in the ledger is the one over C, which can be
    shorter. At (64,14) d_3(tau x) is killed by tau, and the classical differential is a d_4.
    """

    def __init__(self, path: Path) -> None:
        self.found: set[tuple[Bideg, int]] = set()
        with path.open() as fh:
            for r in csv.DictReader(fh):
                m = re.match(r"d_(\d+)\(x\) = ", r["detail"])
                if "C" in r["rule"].split("+"):
                    continue
                if r["classical"] == "dies" and m and int(m[1]) > 2:
                    k = int(r["stem"]), int(r["filtration"])
                    self.found.add((k, int(m[1])))

    def equations(
        self, r: int, page: Any, var: Any, one: int, equation: Any
    ) -> None:
        for k, q in self.found:
            t = k[0] - 1, k[1] + r
            if q == r and (k, 0, 0) in var and page[k].d == page[t].d == 1:
                equation(1 << var[k, 0, 0] | one)


def largest_without(n: int, bad: set[int]) -> int:
    """The largest dimension of a subspace of F_2^n that has no vector of `bad`."""
    best = 0

    def grow(span: frozenset[int], start: int, dim: int) -> None:
        nonlocal best
        best = max(best, dim)
        for v in range(start, 1 << n):
            if best == n - bool(bad):
                return
            new = {v ^ x for x in span}
            if v not in span and not new & bad:
                grow(span | new, v + 1, dim + 1)

    grow(frozenset({0}), 1, 0)
    return best


def stopped(path: Path) -> dict[Bideg, tuple[int, int]]:
    """From `classes.csv` of the engine: the dimension of a bidegree, and how much of it the permanent cycles leave at least."""
    found: dict[Bideg, dict[int, dict[int, str]]] = defaultdict(
        lambda: defaultdict(dict)
    )
    least: dict[int, int] = {}
    with path.open() as fh:
        for r in csv.DictReader(fh):
            n, w = int(r["stem"]), int(r["weight"])
            found[n, int(r["filtration"])][w][int(r["vector"], 0)] = r["status"]
            least[n] = min(w, least.get(n, w))
    out = {}
    for k, by_weight in found.items():
        verdict = by_weight.get(least[k[0]])
        if verdict:
            d = (len(verdict) + 1).bit_length() - 1
            bad = {x for x, status in verdict.items() if status == "dies"}
            out[k] = d, d - largest_without(d, bad)
    return out


class ThirdPage:
    """The ledger and tmf on E_3, as the `extra` of `ext_bounds.Bounds`; `Pages` uses them on the later pages."""

    def __init__(
        self,
        ledger: Ledger | None,
        folder: Path | None,
        tmf: tmf_map.Tmf | None,
    ) -> None:
        self.ledger, self.folder, self.tmf = ledger, folder, tmf
        self.unit: tmf_map.UnitMap | None = None
        self.seen: dict[int, set[Bideg]] = defaultdict(set)

    def __call__(self, b: Any) -> None:
        if self.ledger is not None:
            self.ledger.equations(3, b.E, b.var, b.one, b.equation)
        if self.tmf is None or self.folder is None:
            return
        self.unit = tmf_map.UnitMap(b, self.folder, self.tmf)

        def lift(k: Bideg, x: int) -> int:
            v = 0
            for i in bits(x):
                v ^= b.E[k].rep[i]
            return v

        def state(k: Bideg) -> str:
            if k[1] > eb.FMAX and b.dim.get(k):
                return "unknown"
            return "known" if k in b.E else "zero"

        self.unit.equations(
            3, b.E, state, lift, b.var, b.one, b.equation, self.seen[3]
        )


class Pages:
    """One page after the other. `E` has the nonzero bidegrees of the page that are known, `unknown` the others that may be
    nonzero; whatever is in neither is zero."""

    def __init__(
        self,
        b: Any,
        chart: Chart | None = None,
        seed: int = 0,
        extra: ThirdPage | None = None,
    ) -> None:
        self.b, self.chart, self.seed, self.extra = b, chart, seed, extra
        self.r = 3
        self.E: dict[Bideg, Quotient] = dict(b.E)
        self.im: dict[Bideg, list[int]] = {k: b.B[k].basis() for k in b.E}
        self.unknown: set[Bideg] = set()
        self.top: int = b.N
        self.D: dict[Bideg, Matrix | None] = {
            k: self.third(k) for k in b.sources
        }
        self.rank: Counter[Bideg] = Counter()

    def third(self, k: Bideg) -> Matrix | None:
        """d_3 as `ext_bounds.py` found it, or None if an entry is open."""
        b, t = self.b, (k[0] - 1, k[1] + 3)
        rows = []
        for i in range(b.E[k].d):
            row = 0
            for j in range(b.E[t].d):
                v = b.var[k, i, j]
                p = b.pivot.get(v + 1)
                if p is None or p & ((1 << v) - 1):
                    return None
                row |= (p >> b.unknowns & 1) << j
            rows.append(row)
        return rows

    def state(self, k: Bideg) -> str:
        if k in self.unknown or k[0] > self.top:
            return "unknown"
        if k[1] > eb.FMAX and self.b.dim.get(k):
            return "unknown"  # these filtrations are not loaded
        return "known" if k in self.E else "zero"

    def lift(self, k: Bideg, x: int) -> int:
        """A representative on E_2 of the class with coordinates x."""
        v = 0
        for i in bits(x):
            v ^= self.E[k].rep[i]
        return v

    # ---- the next page
    def matrix(self, k: Bideg) -> Matrix | None:
        """d_r out of k; [] if it is zero because source or target is zero, None if it is not known."""
        if k[0] <= 0 or k[1] < 0:
            return []
        source, target = self.state(k), self.state((k[0] - 1, k[1] + self.r))
        if "zero" in (source, target):
            return []
        return None if "unknown" in (source, target) else self.D.get(k)

    def next_quotient(self, k: Bideg) -> tuple[Quotient, list[int]] | None:
        q, s = self.E[k], (k[0] + 1, k[1] - self.r)
        out, into = self.matrix(k), self.matrix(s)
        if out is None or into is None:
            return None
        pivots: dict[int, tuple[int, int]] = {}
        cycles = []
        for i in range(q.d):
            v, x = (out[i] if out else 0), 1 << i
            while v and v.bit_length() in pivots:
                a = pivots[v.bit_length()]
                v, x = v ^ a[0], x ^ a[1]
            if v:
                pivots[v.bit_length()] = (v, x)
            else:
                cycles.append(self.lift(k, x))
        im = self.im[k] + [self.lift(k, v) for v in into if v]
        return Quotient(cycles, im), im

    def advance(self) -> None:
        E: dict[Bideg, Quotient] = {}
        im: dict[Bideg, list[int]] = {}
        unknown = set()
        for k in set(self.E) | self.unknown:
            if k[0] >= self.top:
                continue  # what comes in from the next stem is not computed
            new = self.next_quotient(k) if self.state(k) == "known" else None
            if new is None:
                unknown.add(k)
            elif new[0].d:
                E[k], im[k] = new
        self.E, self.im, self.unknown = E, im, unknown
        self.r += 1
        self.top -= 1

    # ---- the equations
    def mul(self, a: Bideg, x: int, b: Bideg, y: int) -> int | None:
        """The product in coordinates of the page; None if it is not zero on E_2 and its bidegree is unknown."""
        k = a[0] + b[0], a[1] + b[1]
        if k[1] > eb.FMAX:
            return None if self.b.dim.get(k) else 0
        v = self.b.mul2(a, self.lift(a, x), b, self.lift(b, y))
        if not v or self.state(k) == "zero":
            return 0
        return self.E[k].coordinates(v) if self.state(k) == "known" else None

    def equation(self, row: int) -> None:
        while row and row != self.one:
            h = (row & (self.one - 1)).bit_length()
            if h not in self.pivot:
                self.pivot[h] = row
                return
            row ^= self.pivot[h]
        if row:
            raise ArithmeticError(
                f"the equations for d_{self.r} contradict each other"
            )

    def form(self, k: Bideg, x: int) -> list[int] | None:
        """The coordinates of d_r(x) as linear forms; [] if the target is zero, None if it is unknown."""
        t = k[0] - 1, k[1] + self.r
        if not x or k[0] == 0 or self.state(t) == "zero":
            return []
        if self.state(t) == "unknown":
            return None
        return [
            sum(1 << self.var[k, i, j] for i in bits(x))
            for j in range(self.E[t].d)
        ]

    def published(self, k: Bideg) -> None:
        if (
            self.chart is None
            or k[0] > self.seed
            or k in DISPUTED
            or self.chart.dim(k, self.r) != self.E[k].d
        ):
            return
        t = k[0] - 1, k[1] + self.r
        shape = self.E[k].d, self.E[t].d
        rank = self.chart.rank[k, self.r]
        if rank == 0:
            for i in range(shape[0]):
                for j in range(shape[1]):
                    self.equation(1 << self.var[k, i, j])
        elif shape == (1, 1):
            self.equation(1 << self.var[k, 0, 0] | self.one)

    def generators(self, keys: list[Bideg]) -> list[tuple[Bideg, int]]:
        """Classes that generate the known part of the page; one too many does no harm."""
        gens: list[tuple[Bideg, int]] = []
        for k in keys:
            if k == (0, 0):
                continue
            s = Span()
            for a, x in gens:
                b = k[0] - a[0], k[1] - a[1]
                if b in self.E and b != (0, 0) and len(s) < self.E[k].d:
                    for j in range(self.E[b].d):
                        s.add(self.mul(a, x, b, 1 << j) or 0)
            gens += [(k, 1 << i) for i in range(self.E[k].d) if s.add(1 << i)]
        return gens

    def leibniz(self, a: Bideg, x: int, b: Bideg, y: int) -> None:
        """One equation per coordinate of the target, unless some term of it is unknown."""
        r = self.r
        t = a[0] + b[0] - 1, a[1] + b[1] + r
        product = self.mul(a, x, b, y)
        da, db = self.form(a, x), self.form(b, y)
        if product is None or da is None or db is None:
            return
        total = self.form((a[0] + b[0], a[1] + b[1]), product)
        if total is None:
            return
        rows = total or [0] * self.E[t].d
        parts = [
            (form, self.mul((a[0] - 1, a[1] + r), 1 << m, b, y))
            for m, form in enumerate(da)
        ]
        parts += [
            (form, self.mul(a, x, (b[0] - 1, b[1] + r), 1 << m))
            for m, form in enumerate(db)
        ]
        if any(v is None for _, v in parts):
            return
        for form, v in parts:
            for c in bits(v or 0):
                rows[c] ^= form
        for row in rows:
            self.equation(row)

    def solve(self) -> None:
        keys = sorted(self.E, key=lambda k: (k[0] + k[1], k[0]))
        self.var: dict[tuple[Bideg, int, int], int] = {}
        sources = [
            k for k in keys if k[0] > 0 and (k[0] - 1, k[1] + self.r) in self.E
        ]
        for k in sources:
            for i in range(self.E[k].d):
                for j in range(self.E[k[0] - 1, k[1] + self.r].d):
                    self.var[k, i, j] = len(self.var)
        self.one = 1 << len(self.var)
        self.pivot: dict[int, int] = {}
        for k in sources:
            self.published(k)
        if self.extra is not None and self.extra.ledger is not None:
            self.extra.ledger.equations(
                self.r, self.E, self.var, self.one, self.equation
            )
        if self.extra is not None and self.extra.unit is not None:
            self.extra.unit.equations(
                self.r,
                self.E,
                self.state,
                self.lift,
                self.var,
                self.one,
                self.equation,
                self.extra.seen[self.r],
            )
        for a, x in self.generators(keys):
            for b in keys:
                t = a[0] + b[0] - 1, a[1] + b[1] + self.r
                if 0 < a[0] + b[0] <= self.top and self.state(t) == "known":
                    for j in range(self.E[b].d):
                        self.leibniz(a, x, b, 1 << j)
        self.read(sources)

    def read(self, sources: list[Bideg]) -> None:
        """What all solutions share: whole maps in `D`, and in `rank` the rank on the classes whose value is decided."""
        for p in sorted(self.pivot):
            row = self.pivot[p]
            for c in list(bits(row & ((1 << (p - 1)) - 1))):
                if c + 1 in self.pivot:
                    row ^= self.pivot[c + 1]
            self.pivot[p] = row
        n = len(self.var)
        self.D, self.rank = {}, Counter()
        for k in sources:
            width = self.E[k[0] - 1, k[1] + self.r].d
            matrix: Matrix = []
            decided = []
            whole = True
            pivots: dict[int, tuple[int, int]] = {}
            for i in range(self.E[k].d):
                open_part = value = 0
                for j in range(width):
                    v = self.var[k, i, j]
                    # an entry without an equation of its own is a free parameter
                    entry = self.pivot.get(v + 1, 1 << v)
                    mask = (
                        (2 << v) - 1
                        if v + 1 not in self.pivot
                        else (1 << v) - 1
                    )
                    open_part |= (entry & mask) << (j * n)
                    value |= (entry >> n & 1) << j
                matrix.append(value)
                whole = whole and not open_part
                while open_part and open_part.bit_length() in pivots:
                    a = pivots[open_part.bit_length()]
                    open_part, value = open_part ^ a[0], value ^ a[1]
                if open_part:
                    pivots[open_part.bit_length()] = (open_part, value)
                else:
                    decided.append(value)
            self.rank[k] = len(Span(decided))
            self.D[k] = matrix if whole else None


def machine_ranks(path: Path) -> tuple[Counter[tuple[Bideg, int]], set[Bideg]]:
    """The table of Lin, Wang and Xu: the rank of each d_r, and the bidegrees with a value it leaves open."""
    rank: Counter[tuple[Bideg, int]] = Counter()
    left_open = set()
    with path.open(encoding="utf-16") as fh:
        for r in csv.DictReader(fh):
            k, level = (int(r["stem"]), int(r["s"])), int(r["level"])
            if level > 5000 and level != 9000:
                if r["diff"] == "[NULL]":
                    left_open.add(k)
                else:
                    rank[k, 10000 - level] += 1
    return rank, left_open


def run(
    b: Any,
    chart: Chart,
    seed: int,
    machine: Path | None,
    extra: ThirdPage | None = None,
) -> tuple[dict[int, int], dict[str, Any]]:
    """The new bounds, and what was found and compared on each page."""
    ranks, left_open = machine_ranks(machine) if machine else (Counter(), set())
    pages = Pages(b, chart, seed, extra)
    s = Counter({k: b.r2[k] + b.r3[k] for k in b.dim})
    report: dict[str, Any] = {}
    # bidegrees in which every class of E_2 supports a differential, with the last page: nothing may be hit there
    gone = {
        k: 2
        for k, d in b.dim.items()
        if d
        and k[0] > 0
        and k not in b.E
        and k[1] <= eb.FMAX
        and not b.B[k].basis()
    }
    for r in range(4, LAST_PAGE + 1):
        alive = {
            k
            for k in pages.E
            if not pages.im[k]
            and (into := pages.matrix((k[0] + 1, k[1] - pages.r))) is not None
            and not any(into)
        }
        pages.advance()
        gone |= {
            k: r - 1
            for k in alive
            if 0 < k[0] < pages.top and pages.state(k) == "zero"
        }
        pages.solve()
        s.update(pages.rank)
        beyond = [
            k for k, m in pages.D.items() if m is not None and k[0] > seed
        ]
        seen = (
            [k for k in beyond if k[0] <= 126 and k not in left_open]
            if machine
            else []
        )
        report[f"d_{r}"] = {
            "decided beyond the seed": len(beyond),
            "rank beyond the seed": sum(
                v for k, v in pages.rank.items() if k[0] > seed
            ),
            "compared": len(seen),
            "differ": [k for k in seen if pages.rank[k] != ranks[k, r]]
            + [
                k
                for k, v in pages.rank.items()
                if machine
                and k[0] <= 126
                and k not in left_open
                and v > ranks[k, r]
            ],
        }
    lost: Counter[int] = Counter()
    e2: Counter[int] = Counter()
    for k, d in b.dim.items():
        e2[k[0]] += d
        lost[k[0]] += max(s[k], b.s.get(k, 0))
    return {n: e2[n] - lost[n] - lost[n + 1] for n in range(1, b.N)}, report | {
        "gone": gone
    }


def main() -> None:
    ap = argparse.ArgumentParser(
        description=__doc__,
        formatter_class=argparse.RawDescriptionHelpFormatter,
    )
    ap.add_argument("--reference", type=Path, required=True)
    ap.add_argument("--algnov", type=Path)
    ap.add_argument("--seed", type=int, default=eb.KNOWN)
    ap.add_argument("--lwx", type=Path)
    ap.add_argument("--ledger", type=Path)
    ap.add_argument(
        "--classes", type=Path, help="`classes.csv` of `spectra_tables.py`"
    )
    ap.add_argument(
        "--tmf", type=Path, help="folder with the files of the data set"
    )
    ap.add_argument("--out", type=Path)
    ap.add_argument(
        "--gone", type=Path, help="for `cofibre_transport.py --classical`"
    )
    a = ap.parse_args()
    extra = ThirdPage(
        Ledger(a.ledger) if a.ledger else None,
        a.tmf,
        tmf_map.Tmf(a.tmf, eb.LAST) if a.tmf else None,
    )
    b = eb.Bounds(a.reference, a.seed, a.algnov, extra=extra)
    if a.classes:
        for k, (d, lost) in stopped(a.classes).items():
            if k[0] > 0 and b.dim.get(k) == d:
                b.s[k] = max(b.s.get(k, 0), lost)
    chart = Chart(a.reference / "6987157/Adams-classical-E3.csv")
    bounds, report = run(b, chart, a.seed, a.lwx, extra)
    gone = report.pop("gone")
    if a.gone:
        with a.gone.open("w", newline="") as fh:
            w = csv.writer(fh)
            w.writerow(["stem", "filtration", "page"])
            w.writerows((*k, r) for k, r in sorted(gone.items()))
    for page, found in report.items():
        print(page, found)
    wrong = b.compare()
    print("d_3 wrong", wrong["d3 wrong"], "too many", wrong["too many"])
    print(
        "sources tmf speaks about", {r: len(k) for r, k in extra.seen.items()}
    )
    low = [n for n in range(1, eb.KNOWN) if bounds[n] < b.einf[n]]
    print("stems below the published E_infinity:", low)
    if (
        low
        or wrong["d3 wrong"]
        or wrong["too many"]
        or any(found["differ"] for found in report.values())
    ):
        raise SystemExit("contradicts published differentials")
    rows = [[n, b.bound[n], bounds[n]] for n in range(eb.KNOWN + 1, b.N)]
    print(" ".join(f"{n}:{x}/{y}" for n, x, y in rows))
    print("sum", sum(x for _, x, _ in rows), sum(y for _, _, y in rows))
    if a.out:
        a.out.write_text(
            json.dumps(
                {
                    "columns": ["stem", "to d_3", "bound"],
                    "seed": a.seed,
                    "rows": rows,
                }
            )
            + "\n"
        )


if __name__ == "__main__":
    main()
