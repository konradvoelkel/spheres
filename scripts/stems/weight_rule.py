"""The weight rule: motivic weights exclude differentials in the classical Adams spectral sequence of the sphere at 2.

    uv run python scripts/stems/weight_rule.py LWX algnov-180.csv [--compare] [--test] [--open 116 129] [--ranges]

LWX is the folder of CSV files of Lin, Wang and Xu (Zenodo 14875701); algnov-180.csv is described in data/ext/README.md. The rule and
its proof, and what the results mean: research/stems-second-reading-116-128.md. Written for a second reading, without
the code of the first.

Vectors over F_2 are integers, bit i for basis element i of the place (stem, filtration) in the data set. F^v in the classical Ext is
the image of Ext over C in weight v; it is bounded from below and above by the products with the generators, and not from anything
that a differential says.

--compare  the ranks of h_0 to h_6 on F^v against the products in our Ext over C, which the bounds do not use; E_2 of the cofibre of τ
           computed from Ext over C against algnov; the arrivals in the cofibre of τ that the known differentials force
--test     the rule on every known differential d_r, r >= 3, and with each hypothesis dropped
--open     every undetermined class of the stems: what is excluded, what is left
--ranges   the ranges for the orders, against data/ext/stem-ranges-lwx-2.json
"""

import argparse
import csv
import gzip
import itertools
import json
import sys
from collections import Counter, defaultdict
from collections.abc import Iterable, Iterator
from pathlib import Path

sys.path.insert(1, str(Path(__file__).resolve().parents[1] / "tables"))
import ext_published_ranges as published

ROOT = Path(__file__).resolve().parents[2]
STEMS, FILTRATIONS = 131, 70
TOP = 47  # targets above are the image of J, which nothing hits
CTAU_S, CTAU_R = (
    40,
    15,
)  # the table of the cofibre of τ: Adams-Novikov filtration and length of the differentials
ANY = 999  # longer than every differential

Place = tuple[int, int]
Monomial = tuple[tuple[int, int], ...]
Echelon = dict[int, int]
Row = tuple[int, int | None, int]  # base, diff, level


# --- linear algebra over F_2 ---


def rest(b: Echelon, v: int) -> int:
    """0 exactly if v lies in the span."""
    while v:
        h = v.bit_length() - 1
        if h not in b:
            return v
        v ^= b[h]
    return 0


def normal(b: Echelon, v: int) -> int:
    """The remainder of v, linear in v."""
    for h in sorted(b, reverse=True):
        if v >> h & 1:
            v ^= b[h]
    return v


def echelon(vectors: Iterable[int]) -> Echelon:
    b: Echelon = {}
    for v in vectors:
        if r := rest(b, v):
            b[r.bit_length() - 1] = r
    return b


def span(b: Echelon) -> list[int]:
    return list(b.values())


def kernel(pairs: Iterable[tuple[int, int]]) -> list[int]:
    """For pairs (x, f(x)): a basis of the combinations of the x that f kills."""
    b: dict[int, tuple[int, int]] = {}
    out = []
    for x, y in pairs:
        while y:
            h = y.bit_length() - 1
            if h not in b:
                b[h] = x, y
                break
            x, y = x ^ b[h][0], y ^ b[h][1]
        else:
            out.append(x)
    return out


def meet(a: list[int], b: list[int]) -> list[int]:
    """The intersection of two spans."""
    n = 1 + max((v.bit_length() for v in a + b), default=0)
    k = kernel([(v | v << n, v) for v in a] + [(v << n, v) for v in b])
    return span(echelon(x & (1 << n) - 1 for x in k))


def apply(images: list[int], v: int) -> int:
    out = 0
    for i, y in enumerate(images):
        if v >> i & 1:
            out ^= y
    return out


# --- the tables ---


def table(path: Path) -> list[dict[str, str]]:
    return published.read(path)


def vector(cell: str) -> int:
    return sum(1 << int(i) for i in cell.split(",")) if cell else 0


def monomial(cell: str) -> Monomial:
    w = [int(x) for x in cell.split(",")] if cell else []
    return tuple(zip(w[::2], w[1::2], strict=True))


class Sphere:
    """Ext of the sphere with the basis, the relations and the differentials of the data set."""

    def __init__(self, folder: Path) -> None:
        def read(what: str) -> list[dict[str, str]]:
            return table(folder / f"S0_AdamsE2_{what}.csv")

        self.generators = {
            int(r["id"]): (r["name"], (int(r["stem"]), int(r["s"])))
            for r in read("generators")
        }
        self.basis: dict[Place, dict[int, Monomial]] = defaultdict(dict)
        self.index: dict[Monomial, int] = {}
        for r in read("basis"):
            m, i = monomial(r["mon"]), int(r["index"])
            self.basis[int(r["stem"]), int(r["s"])][i] = m
            self.index[m] = i
        self.relations: dict[int, list[tuple[Monomial, list[Monomial]]]] = (
            defaultdict(list)
        )
        for r in read("relations"):
            if int(r["stem"]) <= STEMS:
                lead, *tail = [monomial(x) for x in r["rel"].split(";")]
                self.relations[lead[0][0]].append((lead, tail))
        self.rows: dict[Place, list[Row]] = defaultdict(list)
        for r in read("ss"):
            diff = None if r["diff"] == "[NULL]" else vector(r["diff"])
            self.rows[int(r["stem"]), int(r["s"])].append(
                (vector(r["base"]), diff, int(r["level"]))
            )
        self.memo: dict[Monomial, int] = {}

    def reduce(self, m: Monomial) -> int:
        if m in self.index:
            return 1 << self.index[m]
        if m in self.memo:
            return self.memo[m]
        have = dict(m)
        for lead, tail in itertools.chain.from_iterable(
            self.relations[g] for g in have
        ):
            if all(have.get(g, 0) >= e for g, e in lead):
                out = 0
                for t in tail:
                    n = Counter(have)
                    n.subtract(dict(lead))
                    n.update(dict(t))
                    out ^= self.reduce(
                        tuple(sorted((g, e) for g, e in n.items() if e))
                    )
                self.memo[m] = out
                return out
        raise KeyError(m)

    def times(self, g: int, k: Place) -> list[int]:
        """The generator g on the basis of the place k."""
        out = []
        for _, m in sorted(self.basis[k].items()):
            n = Counter(dict(m))
            n[g] += 1
            out.append(self.reduce(tuple(sorted(n.items()))))
        return out

    def name(self, k: Place, v: int) -> str:
        def word(m: Monomial) -> str:
            return "".join(
                self.generators[g][0] + (f"^{e}" if e > 1 else "") for g, e in m
            )

        return "+".join(
            word(m) for i, m in sorted(self.basis[k].items()) if v >> i & 1
        )


Motivic = dict[Place, list[tuple[int, int | None, dict[int, str]]]]
Ctau = dict[tuple[int, int, int], tuple[int, dict[int, int], dict[int, int]]]


def read_motivic() -> Motivic:
    """By place: weight, τ-torsion (None: free), products of the generators over F_2[τ]."""
    out: Motivic = defaultdict(list)
    with gzip.open(ROOT / "data/ext/motivic-c-large.csv.gz", "rt") as f:
        for r in csv.DictReader(f):
            t = r["tau_torsion"]
            out[int(r["stem"]), int(r["filtration"])].append(
                (
                    int(r["weight"]),
                    int(t) if t else None,
                    {j: r[f"h{j}"] for j in range(7)},
                )
            )
    return out


def read_ctau(path: Path) -> Ctau:
    """By (stem, filtration, weight): the dimension of E_2, and by length how many differentials leave and arrive."""

    def lengths(cell: str) -> dict[int, int]:
        pairs = (x.split(":") for x in cell.split())
        return {int(r): int(n) for r, n in pairs}

    with path.open() as f:
        return {
            (int(r["stem"]), int(r["f"]), int(r["weight"])): (
                int(r["e2"]),
                lengths(r["sources"]),
                lengths(r["targets"]),
            )
            for r in csv.DictReader(f)
        }


# --- the weights ---


class Weights:
    """Lower and upper bounds for F^v. The dimensions of F^v are known from Ext over C; a bound that has the right dimension is F^v."""

    def __init__(self, sphere: Sphere, motivic: Motivic) -> None:
        self.weights: dict[Place, list[int]] = {}
        self.low: dict[tuple[Place, int], Echelon] = {}
        self.up: dict[tuple[Place, int], Echelon] = {}
        for k, basis in sphere.basis.items():
            if k[0] > STEMS or k[1] > FILTRATIONS:
                continue
            ws = [w for w, t, _ in motivic[k] if t is None]
            if len(ws) != len(basis):
                raise ValueError(f"the two tables of Ext differ at {k}")
            self.weights[k] = ws
            full = [1 << i for i in range(len(basis))]
            for v in set(ws):
                whole = self.dim(k, v) == len(basis)
                self.low[k, v] = echelon(full if whole else [])
                self.up[k, v] = echelon(full)

    def dim(self, k: Place, v: int) -> int:
        return sum(w >= v for w in self.weights[k])

    def at(
        self, bound: dict[tuple[Place, int], Echelon], k: Place, v: int
    ) -> list[int]:
        """The bound for F^v, which is F^w for the smallest weight w >= v of the place."""
        w = min((w for w in self.weights.get(k, []) if w >= v), default=None)
        return [] if w is None else span(bound[k, w])

    def weight(self, k: Place, x: int) -> int:
        """A weight that x certainly has a lift to."""
        return max(
            w for w in set(self.weights[k]) if not rest(self.low[k, w], x)
        )

    def _add(self, k: Place, v: int, x: int) -> bool:
        top = min((w for w in self.weights[k] if w >= v), default=None)
        if top is None:
            raise ValueError(f"a class of weight {v} where there is none: {k}")
        new = False
        for w in set(self.weights[k]):
            if w <= top and (r := rest(self.low[k, w], x)):
                self.low[k, w][r.bit_length() - 1] = r
                new = True
        return new

    def _cut(self, k: Place, v: int, space: list[int]) -> bool:
        new = False
        for w in set(self.weights[k]):
            if w >= v:
                m = meet(span(self.up[k, w]), space)
                if len(m) < len(self.up[k, w]):
                    self.up[k, w] = echelon(m)
                    new = True
        return new

    def _product(self, k: Place, t: Place, images: list[int], dw: int) -> bool:
        """x in F^v gives gx in F^(v + dw): forward for the lower bounds, backward for the upper ones."""
        new = False
        for v in set(self.weights[k]):
            for x in span(self.low[k, v]):
                if y := apply(images, x):
                    new |= self._add(t, v + dw, y)
            up = echelon(self.at(self.up, t, v + dw))
            inside = kernel(
                (1 << i, normal(up, y)) for i, y in enumerate(images)
            )
            if len(inside) < len(images):
                new |= self._cut(k, v, inside)
        return new

    def _settle(self) -> bool:
        new = False
        for (k, v), low in self.low.items():
            n, up = self.dim(k, v), self.up[k, v]
            if not len(low) <= n <= len(up):
                raise ValueError(f"the bounds contradict each other at {k}")
            if len(low) == n < len(up):
                new |= self._cut(k, v, span(low))
            elif len(up) == n > len(low):
                for x in span(up):
                    new |= self._add(k, v, x)
        return new

    def close(self, sphere: Sphere, last: int = 60) -> None:
        """Products with all generators up to the stem `last`, until nothing changes."""
        products = {
            (g, k): (t, sphere.times(g, k))
            for g, (_, p) in sphere.generators.items()
            if p[0] <= last and p in self.weights
            for k in self.weights
            if (t := (k[0] + p[0], k[1] + p[1])) in self.weights
        }
        new = True
        while new:
            new = False
            for (g, k), (t, images) in products.items():
                own = 1 << sphere.index[((g, 1),)]
                dw = self.weight(sphere.generators[g][1], own)
                new |= self._product(k, t, images, dw)
            new |= self._settle()


# --- the rule ---


class Rule:
    """`good`: a weight in which some class over the given one lives to E_r. `target`: where its d_r then lies."""

    def __init__(
        self, sphere: Sphere, motivic: Motivic, ctau: Ctau, weights: Weights
    ) -> None:
        self.sphere, self.motivic = sphere, motivic
        self.ctau, self.weights = ctau, weights
        self.torsion = self.boundaries = self.cofibre = True  # for the controls
        self.cache: dict[tuple[Place, int, int, bool], tuple[int, bool]] = {}
        # by target: length, value, place of the source, source
        self.hits: dict[Place, list[tuple[int, int, Place, int]]] = defaultdict(
            list
        )
        for (n, s), rows in sphere.rows.items():
            for b, d, level in rows:
                if level > 9000 and d is not None:
                    r = 10000 - level
                    self.hits[n - 1, s + r].append((r, d, (n, s), b))

    def undetermined(self, k: Place) -> list[tuple[int, int]]:
        return [
            (b, 10000 - level)
            for b, d, level in self.sphere.rows.get(k, [])
            if d is None and level > 9000
        ]

    def sums(self, k: Place) -> list[tuple[int, int]]:
        """All sums of undetermined rows of a place, each with its first open page."""
        rows = self.undetermined(k)
        out = []
        for n in range(1, len(rows) + 1):
            for c in itertools.combinations(rows, n):
                x = 0
                for b, _ in c:
                    x ^= b
                out.append((x, min(r for _, r in c)))
        return out

    def candidates(self, k: Place) -> list[int]:
        """Permanent, undetermined, or recorded as hit without a source."""
        return [
            b for b, d, _ in self.sphere.rows.get(k, []) if d is None
        ]  # a row that supports or receives a known differential has a `diff`

    def known(self, k: Place, r: int) -> list[int]:
        """What known differentials shorter than r hit."""
        return [d for m, d, _, _ in self.hits.get(k, []) if m < r]

    # the cofibre of τ
    def _cell(
        self, k: Place, v: int
    ) -> tuple[int, dict[int, int], dict[int, int]] | None:
        """None: outside the table."""
        if 2 * v - k[0] > CTAU_S:
            return None
        return self.ctau.get((*k, v), (0, {}, {}))

    def divisible(self, k: Place, t: Place, v: int, r: int, low: bool) -> bool:
        """Lemma 2 of the note: the value of d_r in weight v is τ times a class of Ext. `low`: the lift is itself such a multiple."""
        here, there = self._cell(k, v), self._cell(t, v)
        if not self.cofibre or there is None:
            return False
        if sum(there[1].values()) == there[0]:
            return True
        quiet = low or (here is not None and r <= CTAU_R and r not in here[1])
        return quiet and not any(m < r for m in there[2])

    # the loss of weight
    def _order(self, t: Place, v: int, divisible: bool) -> int:
        """The largest order of a τ-torsion class of weight v at t."""
        return max(
            (
                o - (w - v)
                for w, o, _ in self.motivic.get(t, [])
                if o is not None and w >= v + divisible and o > w - v
            ),
            default=0,
        )

    def _sources(self, t: Place, v: int, m: int) -> list[int]:
        """Good weights of the sources of the boundaries of B_m that can have weight v."""
        known = [h for h in self.hits.get(t, []) if h[0] < m]
        doubtful = [
            (r, (t[0] + 1, t[1] - r), b)
            for r in range(2, m)
            for b, first in self.sums((t[0] + 1, t[1] - r))
            if first <= r
        ]
        # an undetermined differential may hit a candidate, also with a class added that is hit later
        extra = self.candidates(t) if doubtful else []
        if doubtful:
            extra = extra + [h[1] for h in self.hits.get(t, []) if h[0] >= m]
        space = self.weights.at(self.weights.up, t, v)
        out = []
        for r, d, k, b in known:
            shorter = [h[1] for h in known if h[0] <= r] + extra
            possible = meet(space, shorter)
            others = [x for x in shorter if x != d]
            if len(meet(possible, others)) < len(possible):
                out.append(self.good(k, b, r)[0])
        values = [h[1] for h in known]
        if len(meet(space, values)) < len(meet(space, values + extra)):
            out += [self.good(k, b, r, True)[0] for r, k, b in doubtful]
        return out

    def _step(self, k: Place, m: int, v: int, low: bool) -> tuple[int, bool]:
        """The class has d_m = 0 classically: a weight in which this holds over C (Lemma 1)."""
        t = k[0] - 1, k[1] + m
        while self.boundaries:
            q = min(self._sources(t, v, m), default=v)
            if q >= v:
                break
            v, low = q, True
        if self.torsion:
            loss = self._order(t, v, self.divisible(k, t, v, m, low))
            if loss:
                v, low = v - loss, True
        return v, low

    def good(
        self, k: Place, x: int, r: int, undetermined: bool = False
    ) -> tuple[int, bool]:
        """(v, low): a class of weight v over x lives to E_r; low: it is τ times a class. An undetermined x may need a correction by
        rows of the same place with a known differential."""
        key = k, x, r, undetermined
        if key not in self.cache:
            if r == 2:
                out = self.weights.weight(k, x), False
            else:
                v, low = self.good(k, x, r - 1, undetermined)
                if undetermined and r - 1 >= dict(self.sums(k))[x]:
                    for b, d, level in self.sphere.rows[k]:
                        if d is not None and level == 10001 - r:
                            w, also = self.good(k, b, r - 1)
                            low = (low or w < v) and (also or v < w)
                            v = min(v, w)
                out = self._step(k, r - 1, v, low)
            self.cache[key] = out
        return self.cache[key]

    def target(
        self, k: Place, x: int, r: int, undetermined: bool = False
    ) -> tuple[list[int], int]:
        """(U, v): d_r(x) lies in U + B_r, where U contains F^v."""
        v, low = self.good(k, x, r, undetermined)
        t = k[0] - 1, k[1] + r
        v += self.divisible(k, t, v, r, low)
        return self.weights.at(self.weights.up, t, v), v

    def excluded(self, k: Place, r: int) -> bool:
        """No sum of undetermined rows of the place can support a d_r. What a known differential of any length hits is no value:
        its source would lose that differential."""
        t = k[0] - 1, k[1] + r
        hit = self.known(t, ANY)
        for x, first in self.sums(k):
            if first <= r:
                space = self.target(k, x, r, True)[0]
                inside = meet(space, self.candidates(t) + hit)
                if len(meet(inside, hit)) < len(inside):
                    return False
        return True


# --- what the options print ---


def determined(rule: Rule) -> Iterator[tuple[Place, int, int, int]]:
    """Every known d_r, r >= 3: place, source, value, r."""
    for k, rows in sorted(rule.sphere.rows.items()):
        if 0 < k[0] < STEMS and k[1] < TOP:
            for b, d, level in rows:
                if 9000 < level <= 9997 and d is not None:
                    yield k, b, d, 10000 - level


def wrong(rule: Rule, more: int = 0) -> list[Place]:
    """The known differentials that the rule forbids; `more` is added to the weight of the target."""
    out = []
    for k, b, d, r in determined(rule):
        t = k[0] - 1, k[1] + r
        space, v = rule.target(k, b, r)
        if more:
            v = rule.good(k, b, r)[0] + more
            space = rule.weights.at(rule.weights.up, t, v)
        if rest(echelon(space + rule.known(t, r)), d):
            out.append(k)
    return out


def test(rule: Rule) -> None:
    print("known d_r, r >= 3:", len(list(determined(rule))))
    print("forbidden by the rule:", len(wrong(rule)))
    print("with one more weight always:", len(wrong(rule, 1)))
    for what in ("torsion", "boundaries"):
        setattr(rule, what, False)
        rule.cache.clear()
        print(f"without the loss from {what}:", len(wrong(rule)))
        setattr(rule, what, True)
        rule.cache.clear()


def products_agree(rule: Rule) -> tuple[int, int]:
    """Ranks of h_j on F^v in the two tables of Ext: how many agree, how many differ."""
    numbers = {n: g for g, (n, _) in rule.sphere.generators.items()}
    count = [0, 0]
    for k, ws in rule.weights.weights.items():
        for j in range(7):
            t = k[0] + (1 << j) - 1, k[1] + 1
            cells = [(w, h[j]) for w, o, h in rule.motivic[k] if o is None]
            if t[0] > STEMS or t[1] > FILTRATIONS or ("?" in str(cells)):
                continue
            free = [
                i for i, x in enumerate(rule.motivic.get(t, [])) if x[1] is None
            ]
            images = (
                rule.sphere.times(numbers[f"h_{j}"], k)
                if t in rule.sphere.basis
                else [0] * len(ws)
            )
            for v in set(ws):
                low = span(rule.weights.low[k, v])
                if len(low) < rule.weights.dim(k, v):
                    continue
                ours = []
                for w, cell in cells:
                    y = 0
                    for term in filter(None, cell.split("+")):
                        i = int(term.split("*")[-1])
                        y ^= 1 << i if i in free else 0
                    ours += [y] if w >= v else []
                same = len(echelon(ours)) == len(
                    echelon(apply(images, x) for x in low)
                )
                count[not same] += 1
    return count[0], count[1]


def compare(rule: Rule) -> None:
    print("ranks of h_0 to h_6 that agree and differ:", *products_agree(rule))
    places = differ = 0
    for n, s in itertools.product(range(1, STEMS + 1), range(60)):
        for w in range((n + 1) // 2, (n + CTAU_S) // 2 + 1):
            if s - (2 * w - n) > max(w, 40):
                continue
            e2 = sum(g == w for g, _, _ in rule.motivic.get((n, s), []))
            e2 += sum(
                o is not None and g - o == w
                for g, o, _ in rule.motivic.get((n - 1, s + 1), [])
            )
            there = rule.ctau.get((n, s, w), (0, {}, {}))[0]
            places += bool(e2 or there)
            differ += e2 != there
    print("E_2 of the cofibre of τ, places and differences:", places, differ)
    for first, last in ((1, 90), (91, 120), (121, STEMS - 1)):
        forced = missing = 0
        for k, b, d, r in determined(rule):
            t = k[0] - 1, k[1] + r
            v = rule.good(k, b, r)[0]
            above = rule.weights.at(rule.weights.up, t, v + 1)
            if first <= k[0] <= last and rest(
                echelon(above + rule.known(t, r)), d
            ):
                forced += 1
                cell = rule.ctau.get((*t, v), (0, {}, {}))
                missing += not any(m <= r for m in cell[2])
        print(
            f"stems {first} to {last}: arrivals in the cofibre of τ that are forced: {forced}, missing: {missing}"
        )


def show_open(rule: Rule, first: int, last: int) -> None:
    for k in sorted(rule.sphere.rows):
        rows = rule.undetermined(k)
        if not (first <= k[0] <= last and k[1] < TOP and rows):
            continue
        start = min(r for _, r in rows)
        lengths = [
            r
            for r in range(start, TOP - k[1])
            if rule.candidates((k[0] - 1, k[1] + r))
        ]
        out = [r for r in lengths if rule.excluded(k, r)]
        names = [f"{rule.sphere.name(k, b)} (from d{r})" for b, r in rows]
        print(
            k,
            *names,
            "excluded",
            out,
            "left",
            [r for r in lengths if r not in out],
        )


def flow(edges: list[list[Place]], capacity: dict[Place, int]) -> int:
    """The largest number of sources that can hit something, each once."""
    used: dict[Place, list[int]] = defaultdict(list)

    def place(i: int, seen: set[Place]) -> bool:
        for t in edges[i]:
            if t in seen:
                continue
            seen.add(t)
            if len(used[t]) < capacity[t]:
                used[t].append(i)
                return True
            for j in list(used[t]):
                if place(j, seen):
                    used[t].remove(j)
                    used[t].append(i)
                    return True
        return False

    return sum(place(i, set()) for i in range(len(edges)))


def ranges(
    rule: Rule,
    seen: published.Seen,
    use: bool = True,
    dead: dict[Place, int] | None = None,
) -> dict[int, tuple[int, int]]:
    """Both ends for the stems 91 to 128, as in ext_published_ranges.py, whose settled classes are used; `use`: with the rule; `dead`:
    more undetermined classes that die, with the length."""
    settled = published.SETTLED | (dead or {})
    permanent: dict[int, list[Place]] = defaultdict(list)
    undecided: dict[int, list[tuple[Place, int]]] = defaultdict(list)
    lost: dict[int, list[Place]] = defaultdict(list)
    for k, rows in rule.sphere.rows.items():
        for b, d, level in rows:
            base = ",".join(str(i) for i in range(b.bit_length()) if b >> i & 1)
            if d is not None:
                continue
            if level == 9000 or (*k, base) in published.PERMANENT:
                permanent[k[0]].append(k)
            elif level > 9000:
                undecided[k[0]].append((k, 10000 - level))
            else:
                lost[k[0]].append(k)

    def capacity(n: int) -> dict[Place, int]:
        c = Counter(permanent[n])
        return {k: seen.free(*k, m) for k, m in c.items()}

    def reach(k: Place, first: int, t: Place) -> bool:
        r = t[1] - k[1]
        return r >= first and not (use and rule.excluded(k, r))

    for n in range(91, STEMS - 1):
        goals = {k for k, m in capacity(n - 1).items() if m} | set(lost[n - 1])
        goals |= {k for k, _ in undecided[n - 1]}
        for e in list(undecided[n]):
            if e[0] not in settled and not any(reach(*e, t) for t in goals):
                undecided[n].remove(e)
                permanent[n].append(e[0])
    out = {}
    for n in range(91, STEMS - 2):
        room, gone = capacity(n), 0
        for k, _ in undecided[n + 1]:
            t = n, k[1] + settled.get(k, 0)
            if k in settled and room.get(t, 0):
                room[t] -= 1
                gone += 1
        sources = [e for e in undecided[n + 1] if e[0] not in settled]
        edges = [[t for t in room if room[t] and reach(*e, t)] for e in sources]
        hit = min(flow(edges, room), len(sources) - len(lost[n]))
        own = sum(k not in settled for k, _ in undecided[n])
        low = len(permanent[n]) - gone
        out[n] = (
            max(low - hit, published.direct(n), published.STATED.get(n, 0)),
            low + own - len(lost[n - 1]),
        )
    return out


def show_ranges(rule: Rule, folder: Path) -> None:
    rows = table(folder / "S0_AdamsE2_ss.csv")
    seen = published.Seen(published.seen_by_tmf(folder, rows))
    plain, ruled = ranges(rule, seen, use=False), ranges(rule, seen)
    printed = {
        n: (a, b) for n, a, b in json.loads(published.OUT.read_text())["rows"]
    }
    print(
        "without the rule, different from the file (without the stems whose ranges rest on the rule):",
        {
            n: x
            for n, x in plain.items()
            if x != printed[n] and n not in (116, 119, 120, 127, 128)
        },
    )
    print("with the rule:", {n: x for n, x in ruled.items() if x != plain[n]})
    two = ranges(rule, seen, dead={(113, 10): 6, (121, 16): 4})
    print(
        "and with d_6(x_{113,10}), d_4(d_0x_{107,12}) not zero:",
        {n: x for n, x in two.items() if x != ruled[n]},
    )


def main() -> None:
    ap = argparse.ArgumentParser(
        description=__doc__,
        formatter_class=argparse.RawDescriptionHelpFormatter,
    )
    ap.add_argument("lwx", type=Path)
    ap.add_argument("algnov", type=Path)
    ap.add_argument("--compare", action="store_true")
    ap.add_argument("--test", action="store_true")
    ap.add_argument("--open", type=int, nargs=2, metavar=("FIRST", "LAST"))
    ap.add_argument("--ranges", action="store_true")
    args = ap.parse_args()
    sphere, motivic = Sphere(args.lwx), read_motivic()
    weights = Weights(sphere, motivic)
    weights.close(sphere)
    rule = Rule(sphere, motivic, read_ctau(args.algnov), weights)
    if args.compare:
        compare(rule)
    if args.test:
        test(rule)
    if args.open:
        show_open(rule, *args.open)
    if args.ranges:
        show_ranges(rule, args.lwx)


if __name__ == "__main__":
    main()
