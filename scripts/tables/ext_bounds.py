"""Upper bounds for the 2-primary stable stems from published differentials (proofs/stem-bounds.md has the argument).

    uv run python scripts/tables/ext_bounds.py --reference DIR --algnov FILE [--seed 90] [--without STEM,FILTRATION,WEIGHT ...] [--tmf DIR] [--lwx DIR] [--write]

DIR holds the unpacked data sets 8021736 (Ext, products, d_2; Beauvais-Feisthauer, Chua, Chatham), 6987157 (Adams charts) and 6987227 (algebraic
Novikov; both Isaksen, Wang, Xu) of Zenodo. FILE is data/algnov-180.csv of github.com/konradvoelkel/algnov: the algebraic Novikov spectral sequence by
the atlas's own program; every run compares it with the published machine table. Without it the published table is used alone. --seed: the published d_3 are used up to this stem; what is derived beyond is compared with the
published differentials up to stem 90. --without withholds what FILE says about a tridegree of the cofibre
and shows which bounds rise: so one sees what each rests on. --tmf: the same once more with the unit map of tmf
(`tmf_map.py`, files of Zenodo 14272279), the last column. --write puts the bounds into data/ext/stem-bounds-2.json."""

from __future__ import annotations

import argparse
import csv
import gzip
import hashlib
import json
import re
from collections import Counter, defaultdict
from collections.abc import Callable, Iterable, Iterator
from pathlib import Path
from typing import Any

from ext_published_ranges import read as read_lwx

ROOT = Path(__file__).resolve().parents[2]
TABLE = ROOT / "data/ext/motivic-c-large.csv.gz"
OUT = ROOT / "data/ext/stem-bounds-2.json"
SUMMARY = json.loads((ROOT / "data/ext/large-2.json").read_text())
TMAX: int = SUMMARY[
    "tmax"
]  # the table over C is complete to this stem + filtration
LAST: int = SUMMARY["complete_to_stem"]["classical"]
KNOWN = 90  # Isaksen-Wang-Xu claim completeness to this stem
type Bideg = tuple[int, int]  # stem, filtration
type Trideg = tuple[int, int, int]  # and weight
LWX = 261  # stem + filtration to which the data of Lin, Wang and Xu go
FMAX = (
    (LAST + 4) // 2
)  # no class of the stems 1 to LAST + 1 lies above (Adams: Ext vanishes for 0 < n < 2 f - 3)
ALGNOV = (
    "https://github.com/konradvoelkel/algnov/blob/5d55f17/data/algnov-180.csv"
)
ALGNOV_SHA256 = (
    "52b21375ac8facb26f0dc9f1008e459d5ac6fa79f2053db66f7b187954935cb1"
)


def bits(x: int) -> Iterator[int]:
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b


def rows(path: Path) -> Iterator[dict[str, str]]:
    with gzip.open(path, "rt") if path.suffix == ".gz" else path.open() as fh:
        yield from csv.DictReader(fh)


def bideg(r: dict[str, str]) -> Bideg:
    return int(r["stem"]), int(r["Adams filtration"])


def vector(s: str) -> int:
    return sum(int(x) << i for i, x in enumerate(re.findall(r"\d", s)))


class Degrees(dict[Bideg, int]):
    """The dimensions of E_2 by (stem, filtration). A degree that the table does
    not reach is an error, not an empty one: stems beyond `stems`, and stem +
    filtration beyond `total` where Adams' vanishing does not give 0."""

    def __init__(self, stems: int) -> None:
        super().__init__()
        self.stems, self.total = stems, 0

    def reach(self, k: Bideg) -> None:
        n, f = k
        if n > self.stems or (sum(k) > self.total and n > 0 and n >= 2 * f - 3):
            raise LookupError(f"E_2 is not known in (stem, filtration) {k}")

    def __missing__(self, k: Bideg) -> int:
        self.reach(k)
        return 0

    def get(self, k: Bideg, default: Any = 0) -> Any:
        if k not in self:
            self.reach(k)
        return super().get(k, default)


class Span:
    """A subspace of F_2^n in reduced echelon form; vectors are integers."""

    def __init__(self, xs: Iterable[int] = ()) -> None:
        self.p: dict[int, int] = {}
        for x in xs:
            self.add(x)

    def red(self, x: int) -> int:
        for b in sorted(self.p, reverse=True):
            if x >> (b - 1) & 1:
                x ^= self.p[b]
        return x

    def add(self, x: int) -> bool:
        x = self.red(x)
        if not x:
            return False
        b = x.bit_length()
        for k in self.p:
            if self.p[k] >> (b - 1) & 1:
                self.p[k] ^= x
        self.p[b] = x
        return True

    def __len__(self) -> int:
        return len(self.p)

    def basis(self) -> list[int]:
        return list(self.p.values())


class Quotient:
    """E_3 = ker d_2 / im d_2 in one bidegree: representatives, and the coordinates of a cycle."""

    def __init__(self, cycles: list[int], boundaries: list[int]) -> None:
        self.rep: list[int] = []
        self.e: dict[int, tuple[int, int]] = {}
        for x in boundaries:
            self._insert(x, 0)
        for x in cycles:
            if self._insert(x, 1 << len(self.rep)):
                self.rep.append(x)
        self.d = len(self.rep)

    def _reduce(self, x: int, c: int) -> tuple[int, int]:
        while x and x.bit_length() in self.e:
            a = self.e[x.bit_length()]
            x, c = x ^ a[0], c ^ a[1]
        return x, c

    def _insert(self, x: int, c: int) -> bool:
        x, c = self._reduce(x, c)
        if x:
            self.e[x.bit_length()] = (x, c)
        return bool(x)

    def coordinates(self, x: int) -> int:
        x, c = self._reduce(x, 0)
        assert not x, "not a cycle"
        return c


class Bounds:
    def __init__(
        self,
        ref: Path,
        seed: int,
        algnov: Path | None = None,
        last: int = LAST,
        trust: int = 119,
        without: Iterable[Trideg] = (),
        extra: Callable[[Bounds], None] | None = None,
    ) -> None:
        """`extra` may add equations for d_3 before the Leibniz rule (`ext_pages.py`: the ledger, tmf)."""
        self.N, self.seed, self.extra = last, seed, extra
        self.trust = (
            trust  # the machine table of the cofibre is used to this stem
        )
        self.load(ref)
        if algnov:
            self.own_cofibre(algnov)
        for q in without:
            self.mach.pop(q, None)
            self.complete.discard(q)
            self.clean.discard(q)
        self.third_page()
        self.weights()
        self.solve()
        self.count()

    # ---- data
    def load(self, ref: Path) -> None:
        N = self.N
        a, b, c = ref / "8021736", ref / "6987157", ref / "6987227"
        self.dim = Degrees(N + 1)
        for r in rows(a / "rank.csv"):
            k = int(r["stem"]), int(r["Adams_filtration"])
            self.dim.total = max(self.dim.total, sum(k))
            if k[0] <= N + 1 and int(r["rank"]):
                self.dim[k] = int(r["rank"])
        self.d2: dict[Bideg, dict[int, int]] = defaultdict(dict)
        for r in rows(a / "d2.csv"):
            if int(r["stem"]) <= N + 2:
                self.d2[int(r["stem"]), int(r["Adams_filtration"])][
                    int(r["index"])
                ] = vector(r["target"])
        self.P: dict[tuple[Bideg, Bideg], dict[Bideg, int]] = defaultdict(dict)
        with (a / "products.csv").open() as fh:
            for row in csv.reader(fh):
                if row[0] == "stem_1":
                    continue
                x, y = (int(row[0]), int(row[1])), (int(row[3]), int(row[4]))
                if x[0] + y[0] <= N and x[1] + y[1] <= FMAX:
                    v = vector(row[6])
                    self.P[x, y][int(row[2]), int(row[5])] = v
                    self.P[y, x][int(row[5]), int(row[2])] = v
        # the published files list a class twice ("... again") where the chart draws two lines from it
        self.e3iwx: dict[Bideg, list[str]] = defaultdict(list)
        for r in rows(b / "Adams-classical-E3.csv"):
            if not r["name"].endswith(" again"):
                self.e3iwx[bideg(r)].append(r["drinfo"])
        self.known: Counter[Bideg] = Counter()
        for r in rows(b / "Adams-classical-E2.csv"):
            if r["drinfo"].isdigit() and not r["name"].endswith(" again"):
                self.known[bideg(r)] += 1
        self.einf = Counter(
            int(r["stem"])
            for r in rows(b / "Adams-classical-Einfty.csv")
            if not r["name"].endswith(" again")
        )
        # weights of the free classes and (weight, torsion) of the others, from the atlas's table over C
        self.free: dict[Bideg, list[int]] = defaultdict(list)
        self.tors: dict[Bideg, list[tuple[int, int]]] = defaultdict(list)
        self.cof: Counter[Trideg] = (
            Counter()
        )  # E_2 of the cofibre of tau predicted from it
        for r in rows(TABLE):
            n, f, w, t = (
                int(r["stem"]),
                int(r["filtration"]),
                int(r["weight"]),
                r["tau_torsion"],
            )
            self.cof[n, f, w] += 1
            if t:
                self.tors[n, f].append((w, int(t)))
                self.cof[n + 1, f - 1, w - int(t)] += 1
            else:
                self.free[n, f].append(w)
        assert all(
            len(self.free[k]) == d
            for k, d in self.dim.items()
            if k[0] > 0 and sum(k) <= TMAX
        )
        # differentials of the cofibre from the machine table; the curated table (h_1-towers marked "loc" and filled in) only
        # tests the prediction: it lists several classes with one target, so counting its rows gives no rank
        listed: Counter[Trideg] = Counter()
        self.mach: dict[Trideg, Counter[int]] = defaultdict(Counter)
        towers: set[Trideg] = set()
        targets: Counter[tuple[int, int, int, str, str]] = Counter()
        for r in rows(c / "algNovikov-machine.csv"):
            q = (*bideg(r), int(r["weight"]))
            listed[q] += 1
            if r["drinfo"]:
                self.mach[q][int(r["drinfo"])] += 1
                targets[*q, r["drinfo"], r["drvalue"]] += 1
            if r["h1target"] == "loc":
                towers.add(q)
        assert max(targets.values()) == 1, "two differentials with one target"
        cur: Counter[Trideg] = Counter()
        for r in rows(c / "algNovikov-E2.csv"):
            if r["name"].endswith(" again"):
                continue
            q = (*bideg(r), int(r["weight"]))
            cur[q] += 1
            if r["h1target"] == "loc":
                for j in range(1, 125 - q[0]):
                    cur[q[0] + j, q[1] + j, q[2] + j] += 1
        allq = set(self.cof) | set(listed)
        self.complete = {
            q for q in allq if listed[q] == self.cof[q]
        }  # the file stops at some filtration and omits the towers
        self.clean = {
            q
            for q in allq
            if 0 < q[0] <= self.trust
            and listed[q] == self.cof[q]
            and q not in towers
        }
        both = set(self.cof) | set(cur)
        self.cofibre_differs = sorted(
            q for q in both if 0 < q[0] <= 110 and cur[q] != self.cof[q]
        )
        over = [q for q in listed if listed[q] > self.cof[q]]
        assert not over, over[:3]
        self.machine_top = max(q[1] for q in listed if q[0] > 0)

    def own_cofibre(self, path: Path) -> None:
        """The cofibre of tau from the atlas's program instead of the machine table: stems to 180, Adams-Novikov filtration s <= 40, every Adams
        filtration as far as the table over C can check it, h_1-towers included. Its counts per tridegree and length are ranks."""
        if hashlib.sha256(path.read_bytes()).hexdigest() != ALGNOV_SHA256:
            raise SystemExit(f"{path} is not {ALGNOV}")
        e2: Counter[Trideg] = Counter()
        own: dict[Trideg, Counter[int]] = defaultdict(Counter)
        for r in rows(path):
            q = int(r["stem"]), int(r["f"]), int(r["weight"])
            e2[q] = int(r["e2"])
            for x in r["sources"].split():
                length, n = x.split(":")
                own[q][int(length)] = int(n)

        def covered(q: Trideg) -> bool:
            n, f, w = q
            s = 2 * w - n
            return (
                0 < n <= 180
                and n + f < TMAX
                and 0 <= s <= 40
                and f - s <= max(w, 40)
            )

        places = {q for q in set(self.cof) | set(e2) if covered(q)}
        differ = sorted(q for q in places if e2[q] != self.cof[q])
        missing = sorted(
            (q, length)
            for q, d in self.mach.items()
            for length, n in d.items()
            if own[q][length] < n
        )
        if differ or missing:
            raise SystemExit(
                f"algnov contradicts the table over C at {differ[:5]} or the machine table at {missing[:5]}"
            )
        found = sum(sum(d.values()) for d in self.mach.values())
        self.own_checked = len(places), found
        self.mach, self.complete, self.clean = own, places, set(places)

    # ---- E_3
    def third_page(self) -> None:
        self.B: dict[Bideg, Span] = defaultdict(Span)
        self.r2: Counter[Bideg] = Counter()
        Z: dict[Bideg, list[int]] = {}
        for (n, f), m in self.d2.items():
            for v in m.values():
                self.B[n - 1, f + 2].add(v)
        for k, d in self.dim.items():
            Z[k] = self.cycles([1 << i for i in range(d)], k)
            self.r2[k] = d - len(Z[k])
        self.E: dict[Bideg, Quotient] = {}
        for k in self.dim:
            if k[0] <= self.N and k[1] <= FMAX:
                q = Quotient(Z[k], self.B[k].basis())
                if q.d:
                    self.E[k] = q
        self.keys = sorted(self.E, key=lambda k: (k[0] + k[1], k[0]))

    def cycles(self, xs: list[int], k: Bideg) -> list[int]:
        m = self.d2.get(k, {})
        pivots: dict[int, tuple[int, int]] = {}
        out = []
        for x in xs:
            v = 0
            for i in bits(x):
                v ^= m.get(i, 0)
            while v and v.bit_length() in pivots:
                a = pivots[v.bit_length()]
                v, x = v ^ a[0], x ^ a[1]
            if v:
                pivots[v.bit_length()] = (v, x)
            elif x:
                out.append(x)
        return out

    def mul2(self, a: Bideg, X: int, b: Bideg, Y: int) -> int:
        p, v = self.P.get((a, b), {}), 0
        for i in bits(X):
            for j in bits(Y):
                v ^= p.get((i, j), 0)
        return v

    def mul3(self, a: Bideg, x: int, b: Bideg, y: int) -> int:
        k = a[0] + b[0], a[1] + b[1]
        if k not in self.E:
            return 0
        X = Y = 0
        for i in bits(x):
            X ^= self.E[a].rep[i]
        for i in bits(y):
            Y ^= self.E[b].rep[i]
        return self.E[k].coordinates(self.mul2(a, X, b, Y))

    # ---- F^w E_2: the classes with a lift of weight w
    def fdim(self, k: Bideg, w: int) -> int:
        return sum(1 for u in self.free[k] if u >= w)

    def weights(self) -> None:
        self.L: dict[
            tuple[Bideg, int], Span
        ] = {}  # subspaces known to lie in F^w; equal to it when the dimension is right
        by_sum: dict[Bideg, list[tuple[Bideg, Bideg]]] = defaultdict(list)
        for a, b in self.P:
            if a <= b and (0, 0) not in (a, b):
                by_sum[a[0] + b[0], a[1] + b[1]].append((a, b))
        for k in sorted(
            (
                k
                for k in self.dim
                if k[0] <= self.N and k[1] <= FMAX and self.free[k]
            ),
            key=lambda k: (k[0] + k[1], k[0]),
        ):
            ws = set(self.free[k])
            for w in ws:
                self.L[k, w] = Span()
            self.L[k, min(ws)] = Span(1 << i for i in range(self.dim[k]))
            if len(ws) == 1:
                continue
            for a, b in by_sum[k]:
                for u in set(self.free[a]):
                    for v in set(self.free[b]):
                        if u + v > min(ws) and self.fdim(k, u + v):
                            for X in self.inside(a, u):
                                for Y in self.inside(b, v):
                                    z = self.mul2(a, X, b, Y)
                                    for w in ws:
                                        if w <= u + v:
                                            self.L[k, w].add(z)
            assert all(len(self.L[k, w]) <= self.fdim(k, w) for w in ws), k
        self.d2_checked = 0
        for k in self.dim:  # the rule on the published d_2
            t = k[0] - 1, k[1] + 2
            if 0 < k[0] <= self.N and self.dim.get(t):
                for w in set(self.free[k]):
                    for x in self.inside(k, w):
                        y = 0
                        for i in bits(x):
                            y ^= self.d2[k].get(i, 0)
                        assert not Span(self.outside(t, w)).red(y), (
                            "d_2 lowers the weight",
                            k,
                            w,
                        )
                        self.d2_checked += bool(y)

    def inside(self, k: Bideg, w: int) -> list[int]:
        ws = [u for u in self.free[k] if u >= w]
        return (
            self.L[k, min(ws)].basis() if ws and (k, min(ws)) in self.L else []
        )

    def outside(self, k: Bideg, w: int) -> list[int]:
        """A subspace that contains F^w E_2."""
        above = [u for u in self.free[k] if u >= w]
        if not above:
            return []
        for u in sorted(set(self.free[k]), reverse=True):
            if (
                u <= min(above)
                and (k, u) in self.L
                and len(self.L[k, u]) == self.fdim(k, u)
            ):
                return self.L[k, u].basis()
        return [1 << i for i in range(self.dim[k])]

    def torsion_at(self, k: Bideg, w: int) -> int:
        """The largest e such that some class of tridegree (k, w) is killed by tau^e and not by tau^(e-1);
        beyond the range of the table over C nothing is known, so e is larger than every weight."""
        if sum(k) > TMAX:
            return TMAX
        return max([0] + [t - (g - w) for g, t in self.tors[k] if g >= w])

    # ---- all d_3 compatible with the constraints: linear equations over F_2 for the matrix entries
    def equation(self, row: int) -> None:
        while row and row != self.one:
            b = (row & (self.one - 1)).bit_length()
            if b not in self.pivot:
                self.pivot[b] = row
                return
            row ^= self.pivot[b]
        assert not row, "the constraints contradict each other"

    def form(self, k: Bideg, x: int) -> list[int]:
        """The coordinates of d_3(x) as linear forms in the unknowns."""
        t = k[0] - 1, k[1] + 3
        if k[0] == 0 or t not in self.E:
            return []
        out = []
        for j in range(self.E[t].d):
            v = 0
            for i in bits(x):
                v ^= 1 << self.var[k, i, j]
            out.append(v)
        return out

    def restrict(self, k: Bideg, x: int, U: list[int], c: int = 0) -> None:
        """d_3(x) lies in c + span(U); x, c and U in coordinates of E_3."""
        t = k[0] - 1, k[1] + 3
        s, f = Span(U), self.form(k, x)
        lead = {r.bit_length() - 1: r for r in s.basis()}
        for j in range(self.E[t].d):
            if j in lead:
                continue
            lam = 1 << j
            for b, r in lead.items():
                if r >> j & 1:
                    lam |= 1 << b
            row = self.one if (lam & c).bit_count() & 1 else 0
            for i in bits(lam):
                row ^= f[i]
            self.equation(row)

    def target(self, t: Bideg, w: int) -> list[int]:
        """The part of E_3 in bidegree t that has representatives in F^w E_2."""
        xs = self.cycles(self.outside(t, w) + self.B[t].basis(), t)
        return [self.E[t].coordinates(x) for x in xs]

    def solve(self) -> None:
        E, keys = self.E, self.keys
        self.var: dict[tuple[Bideg, int, int], int] = {}
        for k in keys:
            t = k[0] - 1, k[1] + 3
            if k[0] > 0 and t in E:
                for i in range(E[k].d):
                    for j in range(E[t].d):
                        self.var[k, i, j] = len(self.var)
        nv = len(self.var)
        self.one = 1 << nv
        self.pivot: dict[int, int] = {}
        self.sources = [k for k in keys if (k, 0, 0) in self.var]
        # (1) published d_3, where the rank decides the map
        for k in self.sources:
            t = k[0] - 1, k[1] + 3
            if k[0] <= self.seed and len(self.e3iwx[k]) == E[k].d:
                if "3" not in self.e3iwx[k]:
                    for i in range(E[k].d):
                        self.restrict(k, 1 << i, [])
                elif E[k].d == E[t].d == 1:
                    self.restrict(k, 1, [], 1)
        # (2) weights, (3) cofibre of tau
        for k in self.sources:
            n, f = k
            t = n - 1, f + 3
            for w in sorted(set(self.free[k])):
                e = self.torsion_at((n - 1, f + 2), w)
                q, qt = (n, f, w), (n - 1, f + 3, w)
                h = (
                    n,
                    f + 1,
                    w,
                )  # no d_2 may hit the target, and source, target and h must be listed completely
                usable = (
                    e == 0
                    and q in self.clean
                    and (qt not in self.cof or qt in self.complete)
                )
                usable = usable and (
                    h not in self.cof
                    or (h in self.clean and not self.mach[h][2])
                )
                for x in self.cycles(self.inside(k, w), k):
                    X = E[k].coordinates(x)
                    if not X:
                        continue
                    self.restrict(k, X, self.target(t, w - e))
                    if not usable:
                        continue
                    if not self.mach[q][3]:
                        self.restrict(k, X, self.target(t, w + 1))
                    elif (
                        self.cof[q] == 1
                        and self.fdim(k, w) == 1
                        and self.fdim(t, w) - self.fdim(t, w + 1) == 1
                        and not self.torsion_at(t, w)
                        and len(self.outside(t, w)) == self.fdim(t, w)
                        and len(self.outside(t, w + 1)) == self.fdim(t, w + 1)
                    ):
                        low = Span(self.target(t, w + 1))
                        new = {low.red(z) for z in self.target(t, w)} - {0}
                        if len(new) == 1:
                            self.restrict(k, X, low.basis(), new.pop())
        if self.extra is not None:
            self.extra(self)
        # (4) the Leibniz rule for every generator of E_3
        gens: list[tuple[Bideg, int]] = []
        for k in keys:
            if k == (0, 0):
                continue
            s = Span()
            for a, x in gens:
                b = k[0] - a[0], k[1] - a[1]
                if b in E and b != (0, 0) and len(s) < E[k].d:
                    for j in range(E[b].d):
                        s.add(self.mul3(a, x, b, 1 << j))
            gens += [(k, 1 << i) for i in range(E[k].d) if s.add(1 << i)]
        for a, x in gens:
            da, ta = self.form(a, x), (a[0] - 1, a[1] + 3)
            for b in keys:
                k = a[0] + b[0], a[1] + b[1]
                t, tb = (k[0] - 1, k[1] + 3), (b[0] - 1, b[1] + 3)
                if not 0 < k[0] <= self.N or t not in E:
                    continue
                for j in range(E[b].d):
                    out = [0] * E[t].d
                    for c, form in enumerate(
                        self.form(k, self.mul3(a, x, b, 1 << j))
                    ):
                        out[c] ^= form
                    for m, form in enumerate(da):
                        if form:
                            for c in bits(self.mul3(ta, 1 << m, b, 1 << j)):
                                out[c] ^= form
                    for m, form in enumerate(self.form(b, 1 << j)):
                        if form:
                            for c in bits(self.mul3(a, x, tb, 1 << m)):
                                out[c] ^= form
                    for row in out:
                        self.equation(row)
        # what all solutions share
        for p in sorted(self.pivot):
            r = self.pivot[p]
            for c in list(bits(r & ((1 << (p - 1)) - 1))):
                if c + 1 in self.pivot:
                    r ^= self.pivot[c + 1]
            self.pivot[p] = r
        free = {
            v: i
            for i, v in enumerate(
                v for v in range(nv) if v + 1 not in self.pivot
            )
        }
        self.unknowns, self.parameters = nv, len(free)

        def value(v: int) -> tuple[int, int]:
            if v in free:
                return 0, 1 << free[v]
            r = self.pivot[v + 1]
            return r >> nv & 1, sum(
                1 << free[j] for j in bits(r & ((1 << v) - 1))
            )

        self.undecided: set[Bideg] = set()
        self.r3: Counter[Bideg] = (
            Counter()
        )  # rank of d_3 on the classes where all solutions agree
        for k in self.sources:
            width = E[k[0] - 1, k[1] + 3].d
            pivots: dict[int, tuple[int, int]] = {}
            K = []
            for i in range(E[k].d):
                vs = [value(self.var[k, i, j]) for j in range(width)]
                u = sum(v[1] << (j * len(free)) for j, v in enumerate(vs))
                c = sum(v[0] << j for j, v in enumerate(vs))
                while u and u.bit_length() in pivots:
                    a = pivots[u.bit_length()]
                    u, c = u ^ a[0], c ^ a[1]
                if u:
                    pivots[u.bit_length()] = (u, c)
                else:
                    K.append(c)
            self.r3[k] = len(Span(K))
            if len(K) < E[k].d:
                self.undecided.add(k)

    # ---- differentials of every length
    def may_be_nonzero(self, k: Bideg, r: int) -> bool:
        if r == 2:
            return self.r2[k] > 0
        if r == 3:
            return self.r3[k] > 0 or k in self.undecided
        return k in self.E and (k[0] - 1, k[1] + r) in self.E

    def torsion_free(self, k: Bideg, w: int, R: int) -> bool:
        """No tau-torsion in weight w in the targets of d_2, ..., d_R on bidegree k, on the page where it would matter."""
        n, f = k
        for r in range(2, R + 1):
            t = n - 1, f + r
            if self.torsion_at(t, w):
                return False
            if self.fdim(t, w):
                for q in range(2, r):
                    z = n, f + r - q
                    if any(v < w for v in self.free[z]) and self.may_be_nonzero(
                        z, q
                    ):
                        return False
        return True

    def count(self) -> None:
        self.s: dict[Bideg, int] = {}
        for k in self.dim:
            if not 0 < k[0] <= self.N:
                continue
            c = 0
            for w in set(self.free[k]):
                q = (*k, w)
                d = (
                    self.mach.get(q) if q in self.clean else None
                )  # its targets are distinct, so the count is a rank
                if d:
                    phi = self.free[k].count(w)
                    m = sum(d.values()) - (self.cof[q] - phi)
                    if m > 0 and self.torsion_free(k, w, max(d)):
                        c += m
            self.s[k] = max(c, self.r2[k] + self.r3[k])
        self.add_up()

    def use_tmf(self, unit: Any, folder: Path) -> int:
        """What must map to a class of tmf with a differential does not survive either (`tmf_map.UnitMap`); the number of places where that says more."""
        more = 0
        full = unit.stopped_in_their_basis(folder)
        for k, v in self.s.items():
            s = unit.stopped(k)
            if full.get(k, 0) > self.dim[k]:
                raise ArithmeticError(f"more classes stopped at {k} than exist")
            s = max(s, full.get(k, 0))
            if s > v:
                self.s[k] = s
                more += 1
        self.add_up()
        return more

    def add_up(self) -> None:
        S: Counter[int] = Counter()
        e2: Counter[int] = Counter()
        for k, v in self.s.items():
            S[k[0]] += v
        for k, size in self.dim.items():
            e2[k[0]] += size
        r: Counter[int] = Counter()
        for k, v in self.r2.items():
            r[k[0]] += v
        self.after_d2 = {n: e2[n] - r[n] - r[n + 1] for n in range(1, self.N)}
        self.bound = {n: e2[n] - S[n] - S[n + 1] for n in range(1, self.N)}

    def compare_lwx(self, folder: Path) -> dict[str, Any]:
        """Against the data of Lin, Wang and Xu beyond stem 90, by ranks in each bidegree of their range, stem + filtration at most 261. A level
        10000 - r is the source of a d_r, undetermined if no value is given."""
        listed: dict[Bideg, Counter[int]] = defaultdict(Counter)
        unknown: dict[Bideg, list[int]] = defaultdict(list)
        for x in read_lwx(folder / "S0_AdamsE2_ss.csv"):
            level, k = int(x["level"]), (int(x["stem"]), int(x["s"]))
            if 5000 < level < 9999 and level != 9000:
                if x["diff"] == "[NULL]":
                    unknown[k].append(10000 - level)
                else:
                    listed[k][10000 - level] += 1
        ks = [k for k in self.s if k[0] > KNOWN and sum(k) <= LWX]
        d3 = [
            k
            for k in ks
            if k in self.sources
            and k not in self.undecided
            and not any(r <= 3 for r in unknown[k])
        ]
        return {
            "d2 differs": [
                k
                for k in ks
                if not 0
                <= self.r2[k] - listed[k][2]
                <= sum(r <= 2 for r in unknown[k])
            ],
            "d2 undetermined there, known here": [
                k for k in ks if self.r2[k] > listed[k][2]
            ],
            "d3 compared": len(d3),
            "of these nonzero": sum(1 for k in d3 if self.r3[k]),
            "d3 differs": [k for k in d3 if self.r3[k] != listed[k][3]],
            "more than they allow": [
                k
                for k in ks
                if self.s[k] > sum(listed[k].values()) + len(unknown[k])
            ],
            "differentials found": sum(self.s[k] for k in ks),
            "differentials listed": sum(sum(listed[k].values()) for k in ks),
        }

    def compare(self) -> dict[str, Any]:
        """Against the published differentials, up to stem 90."""
        ks = [k for k in self.s if k[0] <= KNOWN]
        wrong = [k for k in ks if self.s[k] > self.known[k]]
        d3 = [
            k
            for k in self.sources
            if self.seed < k[0] <= KNOWN
            and k not in self.undecided
            and len(self.e3iwx[k]) == self.E[k].d
        ]
        wrong3 = [k for k in d3 if self.r3[k] != self.e3iwx[k].count("3")]
        low = [n for n in range(1, KNOWN) if self.bound[n] < self.einf[n]]
        return {
            "rank found": sum(self.s[k] for k in ks),
            "rank published": sum(self.known[k] for k in ks),
            "too many": wrong,
            "d3 decided beyond the seeds": len(d3),
            "of these nonzero": sum(1 for k in d3 if self.r3[k]),
            "d3 wrong": wrong3,
            "stems below the published E_infinity": low,
        }


def report(b: Bounds, lwx: Path | None) -> None:
    c = b.compare()
    for k, v in c.items():
        print(f"{k}: {v}")
    if (
        c["too many"]
        or c["d3 wrong"]
        or c["stems below the published E_infinity"]
    ):
        raise SystemExit("contradicts the published differentials")
    if lwx:
        for name, v in b.compare_lwx(lwx).items():
            print(f"Lin-Wang-Xu, {name}: {v}")


def main() -> None:
    ap = argparse.ArgumentParser(
        description=__doc__,
        formatter_class=argparse.RawDescriptionHelpFormatter,
    )
    ap.add_argument("--reference", type=Path, required=True)
    ap.add_argument("--algnov", type=Path)
    ap.add_argument("--seed", type=int, default=KNOWN)
    ap.add_argument(
        "--without",
        nargs="+",
        default=[],
        type=lambda s: tuple(int(x) for x in s.split(",")),
    )
    ap.add_argument("--tmf", type=Path, help="folder of Zenodo 14272279")
    ap.add_argument("--lwx", type=Path, help="folder of Zenodo 14272279")
    ap.add_argument("--write", action="store_true")
    a = ap.parse_args()
    b = Bounds(a.reference, a.seed, a.algnov, without=a.without)
    if a.algnov:
        print(
            "algnov: E_2 as the table over C predicts in {} tridegrees, all {} differentials of the machine table found".format(
                *b.own_checked
            )
        )
    print(
        f"unknowns {b.unknowns}, open parameters {b.parameters}; d_2 checked for weights: {b.d2_checked}"
    )
    print(
        "cofibre of tau: tridegrees to stem 110 that differ from the prediction:",
        len(b.cofibre_differs),
        b.cofibre_differs[:5],
        "highest filtration listed:",
        b.machine_top,
    )
    report(b, a.lwx)
    out = [[n, b.after_d2[n], b.bound[n]] for n in range(KNOWN + 1, b.N)]
    print(" ".join(f"{n}:{x}/{y}" for n, x, y in out))
    if a.without:
        full = {r[0]: r[2] for r in json.loads(OUT.read_text())["rows"]}
        print(
            "higher without these:",
            {n: f"{full[n]} -> {y}" for n, _, y in out if y != full[n]},
        )
    if a.tmf:
        from ext_pages import ThirdPage
        from tmf_map import Tmf

        third = ThirdPage(None, a.tmf, Tmf(a.tmf, LAST))
        t = Bounds(
            a.reference, a.seed, a.algnov, without=a.without, extra=third
        )
        print("with tmf: more in", t.use_tmf(third.unit, a.tmf), "places")
        report(t, a.lwx)
        out = [[*r, t.bound[r[0]]] for r in out]
        print(" ".join(f"{n}:{x}/{y}" for n, _, x, y in out))
    if a.write:
        if a.seed != KNOWN or not a.algnov or not a.tmf or a.without:
            raise SystemExit(
                "--write needs the default seed, --algnov, --tmf and no --without"
            )
        doc = {
            "columns": ["stem", "after_d2", "bound", "bound_with_tmf"],
            "seed": KNOWN,
            "sources": [
                "zenodo:8021736",
                "zenodo:6987157",
                "zenodo:6987227",
                ALGNOV,
                "zenodo:14272279 (tmf and the map S -> tmf)",
            ],
            "rows": out,
        }
        OUT.write_text(json.dumps(doc, separators=(",", ":")) + "\n")


if __name__ == "__main__":
    main()
