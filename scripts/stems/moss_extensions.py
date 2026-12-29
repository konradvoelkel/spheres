"""Condition (2) of Moss's theorem, alpha beta = 0 and beta gamma = 0 in homotopy, for the brackets in use.

    uv run python scripts/stems/moss_extensions.py --tables DIR --cofibre DIR --complexes DIR --products DIR --facts OUT/facts.csv.gz
        --max-stem 96 [--reference DIR]

The condition: Moss, Math. Z. 115 (1970), Theorem 1.2, p. 285; over C: Isaksen, Wang and Xu (arXiv 2001.04511v3) Theorem 2.16 (2)
and Belmont and Kong (arXiv 2112.08689v2) Theorem 1.1. It asks for one choice of alpha, beta and gamma, detected by a, b and c, with
both products zero (IWX, Remark 2.17). a b = 0 on E_r is condition (1), checked by `moss.py`; then alpha beta lies above the
filtration of a b. A pair is settled here by one of

    room     E_infinity is zero above that filtration in the stem and weight of alpha beta: for every choice
    lift     y is h = 2, eta, nu or tau, and a lift of x to the top cell of the cofibre of h is a permanent cycle: there is an alpha
             detected by x with h alpha = 0, by the long exact sequence
    factor   x = g x' with permanent cycles, and (x', y) is settled: alpha = gamma alpha'
    chart    y is h = 2, eta or nu and the classical chart of IWX (`--reference`) has no hidden h extension on x, nor do their tables
             17, 20 and 23 list a possible one: there is a classical alpha with h alpha = 0. Over C this also needs that no class of
             E_infinity above alpha beta is tau-torsion in its weight, and that every class above a in its stem exists in the weight of a.
             A marked input: without `--reference` it is not used

    local    every class of E_infinity above alpha beta is P^k h_1^m or P^k h_1^m c_0, which are not zero after inverting eta, and
             alpha or beta can be chosen to be zero after inverting eta. Then so is alpha beta, hence it is zero. After inverting eta
             over C the homotopy is F_2[eta^+-1, sigma, mu_9]/(sigma^2) (Andrews and Miller, arXiv 1710.08018v1, section 1.1), with
             nothing in the coweights (stem - weight) 1 and 2 mod 4; h_1 is an isomorphism on Ext^(s,f) for f >= s/2 + 2 (Guillou
             and Isaksen, arXiv 1501.02872v1, Theorem 1.1)

A choice made for one pair must not clash with one for the other. "fails" comes only from a hidden extension on the chart, which is
nonzero for every alpha detected by x; nothing computed here shows that of a product.
Nothing here checks conditions (1) and (3) or the Massey product.
"""

from __future__ import annotations

import csv
import itertools
import json
import re
from collections import Counter
from collections.abc import Iterator
from dataclasses import dataclass
from pathlib import Path

from massey_brackets import ATLAS, ROWS
from moss import FAILS, HOLDS, OPEN, Class, Classes, Moss, loaded
from moss_blind_test import OTHERS, TABLE_10
from spectra_engine import INF, plus
from spectra_tables import Data, arguments

NAMES = Path(__file__).parents[2] / "data" / "ext" / "names-c-2.json"
# h as a class of Ext: the cofibre of h and its map to the top cell
CONES = {"h0": "q C2", "h1": "q Ceta", "h2": "q Cnu", "t": "p"}
FACTORS = ("h0", "h1", "h2", "h3", "t")

# (stem, filtration) of the sources of the possible hidden extensions that IWX (v3) have not resolved, tables 17, 20 and 23
POSSIBLE = {
    "h0": {(59, 7), (72, 7), (79, 11), (85, 5), (86, 6), (86, 7)},
    "h1": {
        (66, 6),
        (66, 12),
        (67, 6),
        (81, 3),
        (81, 5),
        (81, 8),
        (86, 6),
        (86, 7),
        (87, 5),
        (87, 6),
        (87, 9),
        (88, 8),
    },
    "h2": {(70, 5), (75, 6), (81, 12), (85, 5), (86, 11), (87, 5), (87, 7)},
}
# h: its stem, filtration and weight
H = {"h0": (0, 1, 0), "h1": (1, 1, 1), "h2": (3, 1, 2)}
CHART_LAST = 90


def bare(name: str) -> str:
    """The name in the classical chart: without the power of tau."""
    return re.sub(r"^t(\^\d+)? ", "", name)


class Charts:
    """E_infinity on the charts of IWX: classical with its hidden extensions, and over C with weights and tau-torsion."""

    def __init__(self, folder: Path) -> None:
        def read(kind: str) -> list[dict[str, str]]:
            path = folder / f"Adams-{kind}-Einfty.csv"
            with path.open(encoding="utf-8") as fh:
                return list(csv.DictReader(fh))

        self.classical = {
            (r["name"], int(r["stem"]), int(r["Adams filtration"])): r
            for r in read("classical")
        }
        # (name without its power of tau, stem) -> the largest weight of a tau-free class of that name over C
        self.top: dict[tuple[str, int], int] = {}
        # (stem, filtration) -> (weight, tau-torsion; 0 for none)
        self.motivic: dict[tuple[int, int], list[tuple[int, int]]] = {}
        for r in read("motivic"):
            at = int(r["stem"]), int(r["Adams filtration"])
            found = int(r["weight"]), int(r["tautorsion"] or 0)
            self.motivic.setdefault(at, []).append(found)
            if not found[1]:
                key = bare(r["name"]), at[0]
                self.top[key] = max(found[0], self.top.get(key, found[0]))

    def above(self, stem: int, low: int) -> Iterator[tuple[int, int]]:
        for (n, f), found in self.motivic.items():
            if n == stem and f > low:
                yield from found

    def extension(
        self, names: list[str], degree: tuple[int, int, int], h: str
    ) -> str:
        """HOLDS: some alpha detected by the sum of `names` has h alpha = 0. FAILS: none has. Else OPEN."""
        n, f, w = degree
        if n > CHART_LAST or (n, f) in POSSIBLE[h]:
            return OPEN
        rows = []
        for name in names:
            row = self.classical.get((bare(name), n, f))
            if row is None:
                return OPEN
            rows.append(row)
        stem, filtration, weight = H[h]
        if any(row[f"{h}info"] == "h" for row in rows):
            # nonzero over C only if the target exists in the weight of the product
            top = self.top.get((rows[0][f"{h}target"], n + stem))
            certain = len(rows) == 1 and top is not None and top >= w + weight
            return FAILS if certain else OPEN
        # a classical correction of alpha must exist in the weight of a
        if any(not torsion and top < w for top, torsion in self.above(n, f)):
            return OPEN
        for top, torsion in self.above(n + stem, f + filtration):
            if torsion and top - torsion < w + weight <= top:
                return OPEN
        return HOLDS


@dataclass(frozen=True)
class Evidence:
    """alpha beta = 0 is proved. `chosen`, `fixed`: which of the two names had to be chosen, or taken as the standard element."""

    how: str
    chosen: frozenset[int] = frozenset()
    fixed: frozenset[int] = frozenset()


class Extensions:
    def __init__(
        self, moss: Moss, classes: Classes, charts: Charts | None = None
    ) -> None:
        self.moss, self.classes, self.charts = moss, classes, charts
        self.data = classes.data
        rows = json.loads(NAMES.read_text(encoding="utf-8"))["rows"]
        self.basis: dict[tuple[int, int], list[tuple[int, str]]] = {}
        for n, f, i, name in rows:
            self.basis.setdefault((n, f), []).append((i, name))
        self.standard = {
            name: classes.read("t" if name == "t" else name)
            for name in {*CONES, *FACTORS}
        }

    def left(
        self, a: Class, b: Class
    ) -> list[tuple[int, int, int, int]] | None:
        """The classes of E_infinity above alpha beta that are not proved to be zero: (stem, filtration, raised weight, vector).

        None: not known.
        """
        (n, f, w), _ = a
        (m, g, v), _ = b
        stem, low, weight = n + m, f + g, w + v
        if stem > self.moss.last or stem == 0:
            return None
        out: list[tuple[int, int, int, int]] = []
        for h in range(low + 1, stem + 3):
            raised = self.moss.weight(stem, weight)
            if raised is None:
                break  # nothing of this weight in the stem
            deg = stem, h, raised
            size = self.moss.s.dim(deg)
            if size is None:
                return None
            out.extend(
                (*deg, x)
                for x in range(1, 1 << size)
                if self.moss.s.end(deg, x) == INF
                and self.moss.zero(deg, x, INF) != HOLDS
            )
        return out

    def room(self, a: Class, b: Class) -> Iterator[Evidence]:
        survivors = self.left(a, b)
        if survivors is None:
            return
        (n, f, w), _ = a
        (m, g, v), _ = b
        where = f"above filtration {f + g} in ({n + m}, {w + v})"
        if not survivors:
            yield Evidence(f"room: nothing {where}")
            return
        if not all(
            raised == w + v and self.local((s, h, raised), x)
            for s, h, raised, x in survivors
        ):
            return
        for i, x in enumerate((a, b)):
            found = self.quiet(x)
            if found:
                yield Evidence(
                    f"local: only eta-local classes {where}, and {'alpha' if i == 0 else 'beta'} of this pair is zero there",
                    frozenset((i,)) if found == "chosen" else frozenset(),
                )

    def local(self, deg: tuple[int, int, int], x: int) -> bool:
        """Is x one of P^k h_1^m, P^k h_1^m c_0, with a multiple by h_1 above the vanishing line that is not zero in Ext?"""
        n, f, w = deg
        coweight = n - w
        if not (
            (f == w and coweight % 4 == 0 and n >= 2 * coweight)
            or (f == w - 2 and coweight % 4 == 3 and n >= 2 * coweight + 2)
        ):
            return False
        h1 = self.standard["h1"]
        element: Class = deg, x
        while 2 * element[0][1] < element[0][0] + 4:
            product = self.classes.times(h1, element)
            if not product:
                return False
            element = plus(element[0], h1[0]), product
        return True

    def quiet(self, x: Class) -> str | None:
        """Why some alpha detected by x is zero after inverting eta: `always` for every alpha, `chosen` for a chosen one."""
        (n, f, w), _ = x
        coweight = n - w
        if coweight % 4 in (1, 2):
            return "always"
        # subtract the class P^k h1^m or P^k h1^m c0 of the stem and weight of alpha, which must lie above x
        k = coweight // 4
        m, above = (n - 8 * k, 4 * k + n - 8 * k)
        if coweight % 4 == 3:
            m, above = n - 8 * k - 8, 4 * k + 3 + n - 8 * k - 8
        return "chosen" if m >= 0 and above > f else None

    def lift(self, x: Class, name: str) -> bool:
        """Is there a permanent cycle in the cofibre of h over x?"""
        (n, f, w), vector = x
        v = self.moss.weight(n, w)
        if not vector or n > self.moss.last or v is None:
            return False
        vector, deg = self.moss.raised((n, f, w), vector, v), (n, f, v)
        q = self.moss.engine.map_named(CONES[name])
        if q is None:
            return False
        source = plus(deg, q.shift, -1)
        return any(
            q.source.life(source, y) == INF for y in q.over(deg).get(vector, ())
        )

    def vanishes(self, a: Class, b: Class) -> bool:
        """Is a b zero in E_infinity? The rules room, local and chart need it; a lift and a factor do not."""
        product = self.classes.times(a, b)
        if product is None:
            return False
        return (
            not product
            or self.moss.zero(plus(a[0], b[0]), product, INF) == HOLDS
        )

    def names_of(self, x: Class) -> list[str] | None:
        """The names of the basis elements of which x is the sum."""
        (n, f, w), vector = x
        weight = self.data.ext.weight
        found: dict[int, str] = {}
        for i, name in self.basis.get((n, f), []):
            g = n, f, i
            if g in weight and weight[g] >= w:
                element = g, weight[g] - w
                if element in self.data.ext.index:  # not yet zero in weight w
                    found[self.data.index(element, (n, f, w))] = name
        bits = [b for b in range(vector.bit_length()) if vector >> b & 1]
        if not bits or any(b not in found for b in bits):
            return None
        return [found[b] for b in bits]

    def chart(self, x: Class, h: str) -> str:
        if self.charts is None:
            return OPEN
        names = self.names_of(x)
        if names is None:
            return OPEN
        return self.charts.extension(names, x[0], h)

    def divisions(self, x: Class) -> Iterator[tuple[str, Class]]:
        """x = g x' with g in FACTORS and x' a permanent cycle."""
        deg, vector = x
        for name in FACTORS:
            g = self.standard[name]
            rest = plus(deg, g[0], -1)
            if rest[1] < 0 or rest[0] <= 0 or not vector:
                continue
            size = self.moss.s.dim(rest)
            if size is None:
                continue
            for y in range(1, 1 << size):
                if (
                    self.classes.times(g, (rest, y)) == vector
                    and self.moss.permanent(rest, y) == HOLDS
                ):
                    yield name, (rest, y)

    def ways(
        self, xs: tuple[Class, Class], names: tuple[str, str], depth: int = 1
    ) -> Iterator[Evidence]:
        """All proofs that alpha beta = 0 for some choice."""
        zero = self.vanishes(*xs)
        found = list(self.room(*xs)) if zero else []
        yield from found
        if any(not e.chosen for e in found):
            return
        for i in (0, 1):
            h = names[1 - i]
            if h in CONES and self.lift(xs[i], h):
                yield Evidence(
                    f"lift of {names[i]} to the cofibre of {h}",
                    frozenset((i,)),
                    frozenset((1 - i,)),
                )
        for i in (0, 1):
            h = names[1 - i]
            if zero and h in H and self.chart(xs[i], h) == HOLDS:
                yield Evidence(
                    f"chart: no hidden {h} extension on {names[i]}",
                    frozenset((i,)),
                    frozenset((1 - i,)),
                )
        if not depth:
            return
        for i in (0, 1):
            for g, rest in self.divisions(xs[i]):
                pair = (rest, xs[1]) if i == 0 else (xs[0], rest)
                word = self.word(rest)
                named = (word, names[1]) if i == 0 else (names[0], word)
                for e in self.ways(pair, named, depth - 1):
                    yield Evidence(
                        f"{names[i]} = {g} {word}; {e.how}",
                        e.chosen | {i},
                        e.fixed,
                    )

    def word(self, x: Class) -> str:
        """A name for x, for the report."""
        for name, got in self.classes.names.items():
            if got == x:
                return name
        deg, vector = x
        return f"(vector {vector} at {deg})"

    def refuted(
        self, xs: tuple[Class, Class], names: tuple[str, str]
    ) -> str | None:
        for i in (0, 1):
            h = names[1 - i]
            if h in H and self.chart(xs[i], h) == FAILS:
                return (
                    f"the chart of IWX has a hidden {h} extension on {names[i]}"
                )
        return None

    def check(self, entries: tuple[str, str, str]) -> tuple[str, str]:
        """The verdict on condition (2) and how."""
        try:
            a, b, c = (self.classes.read(x) for x in entries)
        except KeyError as error:
            return OPEN, f"a name is not read: {error}"
        if not (a[1] and b[1] and c[1]):
            return OPEN, "an entry is zero in Ext"
        x, y, z = entries
        for xs, names in (((a, b), (x, y)), ((b, c), (y, z))):
            where = self.refuted(xs, names)
            if where:
                return FAILS, f"{names[0]} {names[1]} is not zero: {where}"
        first = list(self.ways((a, b), (x, y)))
        second = list(self.ways((b, c), (y, z)))
        for one, two in itertools.product(first, second):
            if compatible(
                one, two, x == z and one.how == two.how.replace(z, x)
            ):
                return HOLDS, f"a b: {one.how}. b c: {two.how}"
        if first and second:
            return (
                OPEN,
                "each product is zero for some choice, but no choice of beta serves both",
            )
        missing = [
            t for t, ways in (("a b", first), ("b c", second)) if not ways
        ]
        return OPEN, f"not shown: {' and '.join(missing)} is zero in homotopy"


def compatible(one: Evidence, two: Evidence, mirrored: bool) -> bool:
    """b is entry 1 of the first pair and entry 0 of the second; chosen for one, it must not be chosen or taken as standard for the other."""
    if mirrored:
        return True
    in_one = 1 in one.chosen, 1 in one.fixed
    in_two = 0 in two.chosen, 0 in two.fixed
    return not ((in_one[0] and any(in_two)) or (in_two[0] and any(in_one)))


def against_charts(check: Extensions, charts: Charts) -> dict[str, object]:
    """Every hidden extension by 2, eta or nu on the chart: the rules that compute must not say that the product is zero."""
    computed = Extensions(check.moss, check.classes)
    count = Counter[str]()
    wrong = []
    for (name, n, f), row in sorted(charts.classical.items()):
        for h in H:
            if row[f"{h}info"] != "h" or n > min(CHART_LAST, check.moss.last):
                continue
            top = charts.top.get((name, n))
            found = None
            for k in ("", "t ", "t^2 ", "t^3 "):
                got = check.classes.names.get(k + name)
                if (
                    got
                    and got[0][:2] == (n, f)
                    and computed.moss.permanent(*got) == HOLDS
                ):
                    found = k + name, got
                    break
            if not found or top is None:
                count["the class is not found as a permanent cycle"] += 1
                continue
            text, x = found
            target = charts.top.get((row[f"{h}target"], n + H[h][0]))
            if target is None or target < x[0][2] + H[h][2]:
                count[
                    "the target has a smaller weight over C: no statement"
                ] += 1
                continue
            ways = list(computed.ways((x, check.standard[h]), (text, h)))
            count["proved zero" if ways else "not proved zero"] += 1
            wrong += [f"{text} times {h}: {w.how}" for w in ways]
    return {"count": count, "proved zero": wrong}


def in_use() -> dict[tuple[str, str, str], list[str]]:
    """The threefold brackets that the atlas or a check of ours uses, with where."""
    out: dict[tuple[str, str, str], list[str]] = {}

    def add(entries: tuple[str, ...], where: str) -> None:
        if len(entries) == 3:
            out.setdefault((entries[0], entries[1], entries[2]), []).append(
                where
            )

    for r in ATLAS:
        add(r[1], "atlas")
    for r in ROWS:
        add(r[1], f"Table 10, {r[0]}")
    for n, w, text, _ in TABLE_10:
        add(tuple(text.split(", ")), f"Table 10, ({n}, {w})")
    for where, _, _, text, _, _ in OTHERS:
        add(tuple(text.split(", ")), where)
    return out


def main() -> None:
    ap = arguments()
    ap.description = __doc__
    ap.add_argument("--facts", type=Path, required=True)
    ap.add_argument(
        "--blind",
        action="store_true",
        help="test the computing rules against the hidden extensions of the chart",
    )
    ap.add_argument(
        "--reference", type=Path, help="the charts of IWX (Zenodo 6987157)"
    )
    args = ap.parse_args()
    if args.complexes is None:
        ap.error("--complexes: the cofibres of 2, eta and nu")
    args.groups = args.classical = None
    args.classical_d2, args.duality, args.product = None, None, 0
    data = Data(args)
    moss, words = loaded(data, args.facts)
    classes = Classes(data, words, NAMES)
    charts = Charts(args.reference) if args.reference else None
    check = Extensions(moss, classes, charts)
    if args.blind:
        if charts is None:
            ap.error("--blind needs --reference")
        print(json.dumps(against_charts(check, charts), indent=1))
        return
    count = Counter[str]()
    for entries, where in in_use().items():
        verdict, how = check.check(entries)
        count[verdict] += 1
        print(f"{verdict}: <{', '.join(entries)}> [{'; '.join(where)}]: {how}")
    print(json.dumps(count, indent=1))


if __name__ == "__main__":
    main()
