"""Rule M: differentials of the sphere from the cofibres of 2, eta and nu modulo tau.

    uv run python scripts/stems/complex_transport.py --cofibre DIR --complexes DIR [--products DIR [--duality own|orders]] [--groups FILE --groups-cofibre DIR] [--classical FILE] [--out DIR]

The ledger of `cofibre_transport.py` with one more rule. --complexes has a folder for each of C2, Ceta, Cnu as written by
`scripts/cofibre_tables.py` of algnov; --products adds rule P (`product_transport.py`), and one of the two is enough; the other arguments are those of `cofibre_transport.py`. --duality adds rule F, products
in the small complexes (`duality_transport.py`), and needs both. --groups adds rule E (`hidden_extensions.py`): x is not a permanent cycle if its product with 2, eta or nu would not be zero and nothing
can detect it. Such a class dies, on one of the pages that are left.

Let M be the cofibre of a map detected by h, q: M -> top cell, j: S/tau -> M/tau the bottom cell. Let e in Ext(S) with h e = 0
and z in Ext(M) with q(z) = e; zb is its reduction in Ext(M/tau). All these maps commute with the differentials.

RULE. If z survives to E_r(M), then W = d_r(z) reduces to d_r(zb) on E_r(M/tau), and d_r(e) = q(W). So d_r(e) lies in
A_r = {q(W) : W mod tau in d_r(zb) + B_r}, B_r the targets of shorter differentials of M/tau, up to targets of shorter differentials
of S. This is a statement about e that survives to E_r; if A_r is empty, e dies before. Here w = q(W) has h w = 0 and i(w) = top(W mod tau); and if that is zero, W mod tau = j(v), then w = tau w' with h w' = p(v).

z survives to E_(r+1)(M) if d_r(zb) = 0, d_r(e) = 0 and there is no nonzero j(u), u in Ext(S) modulo h, that reduces into B_r. This
has to be checked: zb may survive where z does not.

Which zb. For e = tau e' it is j(y) with p(y) = h e', up to j(i(Ext S)). Else zb lies over i(e), and it is known only up to j(Ext(S/tau)),
while the reductions of lifts of e are one coset of j(i(Ext S)). A statement is kept only if it holds for each coset that is possible.

The proof is ours and nobody has refereed it. What is not known is never read as zero: `Unknown` ends the study of a class with one
complex. Classes with stem + shift of the top cell above the range of the tables are left out.
"""

from __future__ import annotations

import csv
import re
from collections import Counter, defaultdict
from collections.abc import Iterable, Sequence
from functools import cache
from pathlib import Path

import cofibre_transport as ct
from cofibre_transport import Cofibre, Elt, Ext, Maps, Space, Trideg, Verdict
from duality_transport import ORDERS, Duality
from hidden_extensions import Homotopy
from product_transport import Products
from proof_trace import (
    Ids,
    Ledger,
    Remembered,
    begin,
    end,
    fresh,
    note_ids,
    reads,
)

# the index of h, and the stem and the weight of the top cell
COMPLEXES = {"C2": (0, 1, 0), "Ceta": (1, 2, 1), "Cnu": (2, 4, 2)}
H_STEM, H_WEIGHT = (0, 1, 3), (0, 1, 2)
# what a verdict of these rules rests on
SOURCES = {
    "F": "products in the small complexes",
    "K": "targets that are permanent cycles",
    "M": "small complexes",
    "O": "products in the small complexes, with the order of theta_j,",
    "P": "products",
}
CAP = 12  # no space of more than 2^12 elements is listed

LIST = 8  # rule K looks at every element of a group of at most 2^8

type Values = dict[int, set[int]]  # page -> the possible values of d_page


class Unknown(Exception):
    """The tables do not say."""


def span(vectors: Iterable[int]) -> Space:
    out = Space()
    for v in vectors:
        if v:
            out.add(v)
    return out


def elements(vectors: Iterable[int]) -> set[int]:
    basis = list(span(vectors).rows.values())
    if len(basis) > CAP:
        raise Unknown("a space too large to list")
    out = {0}
    for b in basis:
        out |= {b ^ x for x in out}
    return out


def solve(columns: Sequence[int], want: int) -> list[int]:
    found = ct.solve_f2(list(columns), want)
    if found is None:
        raise Unknown("a space too large to list")
    return found


def apply(columns: Sequence[int], v: int) -> int:
    out = 0
    for b in ct.bits(v):
        out ^= columns[b]
    return out


class Sphere:
    """Ext of S and of S/tau with the maps h, tau, i and p as columns over the bases of `Ext` and `Cofibre`."""

    def __init__(self, ext: Ext, co: Cofibre, maps: Maps) -> None:
        self.ext, self.co, self.maps = ext, co, maps
        self.rules = ct.Rules(ext, co, maps)
        self.hidden = ct.HiddenTau(self.rules, {}, 0)
        self.listed: set[Trideg] = set()  # where every class is in the basis
        self.h = cache(self._h)
        self.i = cache(self._i)
        self.p = cache(self._p)
        self.tau = cache(self._tau)
        self.targets = Remembered(self._targets, lambda: self.hidden.out)
        self.proved = Remembered(self._proved, lambda: self.hidden.out)

    def know(self, out: dict[Elt, Verdict], max_stem: int) -> None:
        """Use these verdicts for what hits what in the sphere."""
        self.hidden = ct.HiddenTau(self.rules, out, max_stem)
        self.targets.cache_clear()
        self.proved.cache_clear()

    def basis(self, deg: Trideg) -> list[Elt]:
        if deg not in self.listed:
            self.hidden.complete(deg)
            self.listed.add(deg)
        return self.ext.basis.get(deg, [])

    def _h(self, h: int, deg: Trideg) -> list[int]:
        to = (deg[0] + H_STEM[h], deg[1] + 1, deg[2] + H_WEIGHT[h])
        self.basis(to)
        out = []
        for g, j in self.basis(deg):
            terms = self.ext.products.get((h, g))
            if terms is None or any(
                t not in self.ext.torsion for t, _ in terms
            ):
                raise Unknown("a product in Ext of the sphere")
            v = 0
            for t, k in terms:
                order = self.ext.torsion[t]
                if order is None or j + k < order:
                    v ^= 1 << self.ext.index[t, j + k][1]
            out.append(v)
        return out

    def _i(self, deg: Trideg) -> list[int]:
        out = []
        for g, j in self.basis(deg):
            if not j and g not in self.maps.bottom:
                raise Unknown("the map i")
            out.append(0 if j else self.maps.bottom[g][1])
        return out

    def _p(self, deg: Trideg) -> list[int]:
        self.basis((deg[0] - 1, deg[1] + 1, deg[2] + 1))
        out = []
        for index in self.co.basis.get(deg, ()):
            name = f"{deg[0]}.{deg[1]}.{deg[2]}.{index}"
            if name in self.maps.undetermined_top:
                raise Unknown("the map p")
            out.append(self.maps.top[name][1] if name in self.maps.top else 0)
        return out

    def _tau(self, deg: Trideg) -> list[int]:
        return [
            self.hidden.tau(deg, 1 << b, 1)[1]
            for b in range(len(self.basis(deg)))
        ]

    def _targets(self, deg: Trideg, page: int) -> Space:
        """A space that contains every target at `deg` of a differential shorter than `page`.

        It is the whole group if a source is not decided far enough. So it can show that a value is not zero on E_page, never
        that it is zero: that needs `proved`.
        """
        whole = span(1 << b for b in range(len(self.basis(deg))))
        if not len(whole):
            return whole
        out = []
        for r in range(2, page):
            src = (deg[0] + 1, deg[1] - r, deg[2])
            if src[1] < 0 or not self.ext.nonzero(src):
                continue
            shorter = 0
            for e in self.basis(src):
                got = self.hidden.before(e, r + 1)
                if got is None:
                    return whole
                if got[0] == r:
                    out.append(got[1])
                shorter += 0 < got[0] < r
            if shorter > 1:
                return whole  # a sum of two of them may live longer than both
        return span(out)

    def _proved(self, deg: Trideg, page: int) -> Space:
        """Classes at `deg` that are zero on E_page, because a known shorter differential hits them."""
        out = []
        for r in range(2, page):
            src = (deg[0] + 1, deg[1] - r, deg[2])
            if src[1] < 0 or not self.ext.nonzero(src):
                continue
            for e in self.basis(src):
                got = self.hidden.before(e, r + 1)
                if got is not None and got[0] == r:
                    out.append(got[1])
        return span(out)

    def may_be_permanent(self, deg: Trideg, v: int) -> bool:
        """False only if v is proved to support a differential: the first known d_q of the sum is not zero on E_q."""
        basis = self.basis(deg)
        for q in range(2, deg[0] + 2):
            total = 0
            for b in ct.bits(v):
                got = self.hidden.before(basis[b], q + 1)
                if got is None or 0 < got[0] < q:
                    return True  # not known, or two of them cancelled on an earlier page
                total ^= got[1]
            if total:
                return total in self.targets(
                    (deg[0] - 1, deg[1] + q, deg[2]), q
                )
        return True

    def candidates(
        self, e: Elt, deg: Trideg, page: int, given: set[int] | None
    ) -> set[int] | None:
        """The values of d_page(e) among `given` that are cycles; None if there are too many classes to list.

        A target is a permanent cycle. If i(e) is one in the cofibre, then i(d_r e) = 0 on E_r there.
        """
        to = (deg[0] - 1, deg[1] + page, deg[2])
        size = len(self.basis(to))
        if given is None and size > LIST:
            return None
        found = set(range(1 << size)) if given is None else given
        proved = self.proved(to, page)
        found = {
            v for v in found if v in proved or self.may_be_permanent(to, v)
        }
        image = self.rules.i_of(e)
        if image is not None and ct.proved_permanent(self.co, *image):
            try:
                columns, zero = self.i(to), self.co.may_be_hit(to, page)
            except Unknown:
                return found
            found = {v for v in found if apply(columns, v) in zero}
        return found


class Complex:
    """Ext(M/tau), its differentials and the two cell maps, and the rule for one complex."""

    letter, unknown = "M", Unknown

    def __init__(self, folder: Path, name: str, sphere: Sphere) -> None:
        self.name, self.s = name, sphere
        self.h, self.stem, self.weight = COMPLEXES[name]
        self.basis: dict[Trideg, list[str]] = defaultdict(list)
        place: dict[tuple[Trideg, str], int] = {}
        for deg, r in rows(folder / name / "classes.csv"):
            place[deg, r["index"]] = len(self.basis[deg])
            self.basis[deg].append(r["index"])

        def vec(deg: Trideg, cell: str) -> int | None:
            if cell == "?":
                return None
            return sum(
                1 << place[deg, x] for x in cell.split("+") if cell != "-"
            )

        self.top: dict[Trideg, dict[int, int | None]] = defaultdict(dict)
        self.bottom: dict[Trideg, dict[str, int | None]] = defaultdict(dict)
        # (source, page, target); page 0 for a class on which every differential vanishes
        self.rows: dict[Trideg, list[tuple[int, int, int]]] = defaultdict(list)
        self.hit: dict[Trideg, list[tuple[int, int]]] = defaultdict(list)
        self.open: set[Trideg] = set()  # not every differential is known
        # the last page up to which the differentials are known, if there is one
        self.through: dict[Trideg, int] = {}
        read_top = sphere.co.vec
        assert read_top is not None
        for deg, r in rows(folder / name / "top.csv"):
            self.top[deg][place[deg, r["class"]]] = read_top(
                self.top_cell(deg), r["image"]
            )
        for deg, r in rows(folder / name / "bottom.csv"):
            self.bottom[deg][r["generator"]] = vec(deg, r["image"])
        reach = max(n for n, _, _ in sphere.co.basis)
        tables = 0
        for deg, r in rows(folder / name / "degrees.csv"):
            tables = max(tables, deg[0])
            # "h1": h_1 times classes before, and known
            if r["differentials"] not in ("complete", "h1"):
                self.open.add(deg)
        for deg, r in rows(folder / name / "differentials.csv"):
            page = int(r["page"])
            to = (deg[0] - 1, deg[1] + page, deg[2])
            src, tgt = vec(deg, r["source"]), vec(to, r["target"])
            if not src or not tgt:
                self.open.add(deg)
                continue
            self.rows[deg].append((src, page, tgt))
            self.hit[to].append((page, tgt))
        for deg, r in rows(folder / name / "permanent.csv"):
            v = vec(deg, r["class"])
            if not v:
                self.open.add(deg)
                continue
            self.rows[deg].append((v, 0, 0))
            if r["zero_through"] != "all":
                last = int(r["zero_through"])
                self.through[deg] = min(last, self.through.get(deg, last))
        for deg, names in self.basis.items():
            if len(span(r[0] for r in self.rows.get(deg, ()))) < len(names):
                self.open.add(deg)
        # above this stem an absent degree says nothing
        self.last = min(reach, tables)
        # a target may be missing where a source is not complete
        self.unsure = {(n - 1, w) for n, _, w in self.open}
        # and beyond the last page where they are known only so far
        self.sure: dict[tuple[int, int], int] = {}
        for (n, _, w), last in self.through.items():
            self.sure[n - 1, w] = min(last, self.sure.get((n - 1, w), last))

    def top_cell(self, deg: Trideg) -> Trideg:
        return (deg[0] - self.stem, deg[1], deg[2] - self.weight)

    def top_columns(self, deg: Trideg) -> list[int]:
        return known(
            (self.top[deg].get(k) for k in range(len(self.basis.get(deg, ())))),
            "the map to the top cell",
        )

    def bottom_columns(self, deg: Trideg) -> list[int]:
        return known(
            (self.bottom[deg].get(k) for k in self.s.co.basis.get(deg, ())),
            "the map from the bottom cell",
        )

    def boundaries(self, deg: Trideg, page: int) -> set[int]:
        line = deg[0], deg[2]
        if line in self.unsure or page - 1 > self.sure.get(line, page):
            raise Unknown("a differential of the complex")
        return elements(v for r, v in self.hit.get(deg, ()) if r < page)

    def first(self, deg: Trideg, x: int) -> tuple[int, int]:
        """The first page with a differential on x, and its value; (0, 0) if there is none up to `through`."""
        if deg in self.open:
            raise Unknown("a differential of the complex")
        listed = self.rows.get(deg, [])
        found = solve([r[0] for r in listed], x)
        if not found:
            raise Unknown("a class outside the table of differentials")
        used = [listed[k] for k in ct.bits(found[0]) if listed[k][1]]
        if not used:
            return 0, 0
        page = min(r for _, r, _ in used)
        value = 0
        for _, r, v in used:
            value ^= v if r == page else 0
        return page, value

    def values(self, value: int, deg: Trideg, page: int) -> set[int]:
        """A_page: the q(W) for W in Ext(M) at `deg` with W mod tau in value + B_page."""
        s, to = self.s, self.top_cell(deg)
        above = (to[0], to[1], to[2] + 1)
        out: set[int] = set()
        for b in self.boundaries(deg, page):
            x = value ^ b
            top = apply(self.top_columns(deg), x)
            if top:
                if s.basis(to):
                    h = s.h(self.h, to)
                    out |= {w for w in solve(s.i(to), top) if not apply(h, w)}
                continue
            lifts = solve(self.bottom_columns(deg), x)
            for want in {apply(s.p(deg), v) for v in lifts}:
                out |= {
                    apply(s.tau(above), w)
                    for w in solve(s.h(self.h, above), want)
                }
        return out

    def survives(self, deg: Trideg, page: int) -> bool:
        """Is d_page(z) = 0 once its reduction and its image on the top cell are zero? `deg` is the degree of d_page(z)."""
        s, to = self.s, self.top_cell(deg)
        if s.ext.nonzero(to) and not ct.no_earlier_boundary(s.ext, to, page):
            return False
        n = len(s.basis(deg))
        if n > CAP:
            raise Unknown("a space too large to list")
        if not n:
            return True
        below = (
            deg[0] - H_STEM[self.h],
            deg[1] - 1,
            deg[2] - H_WEIGHT[self.h],
        )
        multiples = span(s.h(self.h, below))
        hit = self.boundaries(deg, page)
        j, i = self.bottom_columns(deg), s.i(deg)
        return all(
            u in multiples or apply(j, apply(i, u)) not in hit
            for u in range(1, 1 << n)
        )

    def lifts(self, e: Elt, deg: Trideg, up: Trideg) -> list[int]:
        """One reduction of a lift of e for each coset of j(i(Ext S)) that may be the right one."""
        s, (g, k) = self.s, e
        j = self.bottom_columns(up)
        if k:
            over = (deg[0], deg[1], deg[2] + 1)
            s.basis(over)
            want = s.h(self.h, over)[s.ext.index[g, k - 1][1]]
            ys = solve(s.p(up), want)
            if not ys:
                raise Unknown("a preimage under p")
            return [apply(j, ys[0])]
        found = solve(self.top_columns(up), s.i(deg)[s.ext.index[e][1]])
        if not found:
            raise Unknown("a lift to the complex")
        seen = span(apply(j, v) for v in s.i(up))
        more = [v for v in j if v and seen.add(v)]
        return [found[0] ^ v for v in elements(more)]

    def study(self, e: Elt, pages: Sequence[int]) -> Values | None:
        """The possible values of d_r(e) for each page r the rule speaks about, None if h e != 0 or out of range."""
        s, g = self.s, e[0]
        deg = (g[0], g[1], s.ext.weight[g] - e[1])
        s.basis(deg)
        up = (deg[0] + self.stem, deg[1], deg[2] + self.weight)
        if up[0] > self.last or s.h(self.h, deg)[s.ext.index[e][1]]:
            return None
        same = elements(apply(self.bottom_columns(up), v) for v in s.i(up))
        cases: list[Values] = []
        for start in self.lifts(e, deg, up):
            case = self.one_coset({start ^ u for u in same}, deg, up, pages)
            if case is not None:
                cases.append(case)
        if not cases:
            raise ArithmeticError(f"{self.name}: no lift of {e} is possible")
        return {
            r: set().union(*(c[r] for c in cases))
            for r in pages
            if all(r in c for c in cases)
        }

    def one_coset(
        self, coset: set[int], deg: Trideg, up: Trideg, pages: Sequence[int]
    ) -> Values | None:
        """Every member is the reduction of a lift, so all their statements hold; None if they exclude each other.

        The values on page r are those possible if e survives to E_r. None at all means that e dies before.
        """
        out: Values = {}
        for z in sorted(coset):
            last, value = self.first(up, z)
            for r in range(2, max(pages, default=1) + 1):
                to = (deg[0] - 1, deg[1] + r, deg[2])
                here = (up[0] - 1, up[1] + r, up[2])
                got = self.values(value if r == last else 0, here, r)
                if got and all(x in self.s.proved(to, r) for x in got):
                    got = {0}
                else:
                    hit = elements(self.s.targets(to, r).rows.values())
                    got = {x ^ t for x in got for t in hit}
                out[r] = out[r] & got if r in out else got
                if not out[r]:
                    break  # e does not live to this page
                if r == last or r == self.through.get(up):
                    break
                if not self.survives(here, r):
                    break
        for r in sorted(out):
            if not out[r]:
                return None
            shorter = self.s.proved((deg[0] - 1, deg[1] + r, deg[2]), r)
            if any(v not in shorter for v in out[r]):
                break  # e may die here, so an empty later page excludes nothing
        return out


def known(values: Iterable[int | None], what: str) -> list[int]:
    out = []
    for v in values:
        if v is None:
            raise Unknown(what)
        out.append(v)
    return out


def rows(path: Path) -> Iterable[tuple[Trideg, dict[str, str]]]:
    with path.open() as fh:
        for r in csv.DictReader(fh):
            yield (int(r["stem"]), int(r["filtration"]), int(r["weight"])), r


class RuleM:
    """The rule for all complexes, as `cofibre_transport.transport` calls it."""

    def __init__(
        self,
        folder: Path | None,
        ext: Ext,
        co: Cofibre,
        maps: Maps,
        products: Path | None = None,
        last_stem: int = 0,
        groups: tuple[Path, Path] | None = None,
        duality: str | None = None,
    ) -> None:
        self.sphere = Sphere(ext, co, maps)
        self.homotopy = Homotopy(*groups) if groups else None
        self.mortal: dict[
            Elt, str
        ] = {}  # open, and not a permanent cycle: rule E
        self.complexes: list[Complex | Products | Duality] = []
        if folder:
            small = [Complex(folder, n, self.sphere) for n in COMPLEXES]
            self.complexes += small
        if products:
            table = Products(products, self.sphere, last_stem)
            self.complexes.append(table)
            if folder and duality:
                orders = ORDERS if duality == "orders" else None
                self.complexes.append(Duality(small, table, orders))
        self.spoke: set[str] = set()
        self.tally: Counter[str] = Counter()
        self.checked = False

    def values(self, e: Elt, pages: Sequence[int]) -> Values:
        """The possible values of d_r(e), all complexes and the products together."""
        out: Values = {}
        deg = (e[0][0], e[0][1], self.sphere.ext.weight[e[0]] - e[1])
        self.spoke = set()
        ledger = self.sphere.hidden.out
        for m in self.complexes:
            outer, old = begin(ledger), dict(out)
            try:
                got = m.study(e, pages)
            except Unknown as why:
                self.tally[f"not known: {why}"] += 1
                end(ledger, outer, False)
                continue
            if got:
                self.spoke.add(m.letter)
            for r, values in (got or {}).items():
                out[r] = out[r] & values if r in out else values
            end(ledger, outer, bool(got) and out != old)
        for r in pages:
            to = (deg[0] - 1, deg[1] + r, deg[2])
            if self.sphere.ext.nonzero(to):
                outer = begin(ledger)
                values_left = self.sphere.candidates(e, deg, r, out.get(r))
                end(ledger, outer, values_left != out.get(r))
                if values_left is not None:
                    out[r] = values_left
        return out

    def decide(self, e: Elt, old: Verdict) -> Verdict | None:
        ext, g = self.sphere.ext, e[0]
        deg = (g[0], g[1], ext.weight[g] - e[1])
        pages = (
            list(range(2, deg[0] + 2))
            if old.pages in ("", "all")
            else [int(p) for p in old.pages.split(",")]
        )
        values, left = self.values(e, pages), []
        rule = (
            "".join(sorted(self.spoke)) or "K"
        )  # M, P, F together, or rule K alone
        for r in pages:
            to = (deg[0] - 1, deg[1] + r, deg[2])
            if not ext.nonzero(to):
                continue
            if r not in values:
                left.append(r)
                continue
            hit = self.sphere.targets(to, r)
            rest = {hit.reduce(v) for v in values[r]}
            if not rest:
                if left:
                    break  # it dies on one of these pages
                raise ArithmeticError(f"{e}: no value of d_{r} is possible")
            if 0 not in rest:
                if left:
                    # a shorter one is possible; in any case none is longer
                    left.append(r)
                    break
                if len(rest) > 1 or len(hit) > len(self.sphere.proved(to, r)):
                    return Verdict("dies", rule, f"d_{r}(x) is not zero")
                name = ct.describe(ext, to, rest.pop())
                return Verdict("dies", rule, f"d_{r}(x) = {name}")
            if any(v not in self.sphere.proved(to, r) for v in values[r]):
                left.append(r)
        if e in self.mortal and len(left) < 2:
            if not left:
                raise ArithmeticError(
                    f"{e}: no differential is left, yet {self.mortal[e]}"
                )
            return self.only_page(e, deg, left[0], values.get(left[0]))
        if not left and rule:
            return Verdict(
                "survives",
                rule,
                f"{' and '.join(SOURCES[x] for x in rule)} leave no differential",
            )
        if not left or left == pages:
            return None
        return Verdict("open", old.rule, old.detail, ",".join(map(str, left)))

    def name(self, e: Elt, old: Verdict) -> Verdict | None:
        """Which differential a class supports that is known to support one, None if that is not determined.

        If it is one of d_2, ..., d_q and only one of these can be nonzero, with one possible value, that is the one.
        """
        found = re.search(
            r"some d_r with r <= (\d+)|\bd_(\d+) and no shorter|^d_(\d+)\(x\) is not zero",
            old.detail,
        )
        if found is None:
            return None
        at_most, *exact = (int(x) if x else 0 for x in found.groups())
        pages = list(range(2, at_most + 1)) if at_most else [max(exact)]
        why = f"known to die: {old.detail}"
        ext, g = self.sphere.ext, e[0]
        deg = (g[0], g[1], ext.weight[g] - e[1])
        values, left = self.values(e, pages), []
        spoke = "".join(sorted(self.spoke)) or "K"
        for r in pages:
            to = (deg[0] - 1, deg[1] + r, deg[2])
            proved = self.sphere.proved(to, r)
            if ext.nonzero(to) and (
                r not in values or any(v not in proved for v in values[r])
            ):
                left.append(r)
        if not left:
            raise ArithmeticError(f"{e}: no differential is left, yet {why}")
        if len(left) > 1:
            return None
        verdict = self.only_page(e, deg, left[0], values.get(left[0]), why)
        if ct.parse_differential(ext, verdict) is None:
            return None
        rule = "+".join(dict.fromkeys([*old.rule.split("+"), spoke]))
        return Verdict("dies", rule, verdict.detail)

    def only_page(
        self,
        e: Elt,
        deg: Trideg,
        r: int,
        values: set[int] | None,
        why: str = "",
    ) -> Verdict:
        """d_r(e) is not zero, r the only page left; its value, if one is left too."""
        s, to = self.sphere, (deg[0] - 1, deg[1] + r, deg[2])
        hit, proved = s.targets(to, r), s.proved(to, r)
        why = why or self.mortal[e]
        if values is None:
            return Verdict("dies", "E", f"d_{r}(x) is not zero")
        rest = {hit.reduce(v) for v in values if v not in proved}
        if not rest:
            raise ArithmeticError(f"{e}: no value of d_{r} is left, yet {why}")
        if len(rest) > 1 or len(hit) > len(proved):
            return Verdict("dies", "E", f"d_{r}(x) is not zero")
        return Verdict(
            "dies", "E", f"d_{r}(x) = {ct.describe(s.ext, to, rest.pop())}"
        )

    def extensions(self, out: dict[Elt, Verdict], max_stem: int) -> int:
        """Rule E on the ledger as it stands; the number of classes about which it says something new."""
        if self.homotopy is None:
            return 0
        dead, cycles = self.homotopy.study(out, set(self.mortal))
        new, read = 0, self.homotopy.read
        for e, why in dead.items():
            if e in out and out[e].status == "open" and e not in self.mortal:
                self.mortal[e], new = why, new + 1
                if isinstance(out, Ledger):
                    fresh(out)
                    note_ids(out, read[e])
                    out.remark(e, Verdict("dies", "E", why))
        for e, why in cycles.items():
            if e in out and out[e].status == "open" and e[0][0] <= max_stem:
                fresh(out)
                note_ids(out, read[e])
                if e in self.mortal:
                    self.contradiction(out, e, f"{why}, yet {self.mortal[e]}")
                    continue
                out[e], new = Verdict("survives", "E", why), new + 1
        return new

    @staticmethod
    def contradiction(out: dict[Elt, Verdict], e: Elt, text: str) -> None:
        """A ledger keeps it, with what it rests on, and goes on."""
        if not isinstance(out, Ledger):
            raise ArithmeticError(f"{e}: {text}")
        out.dispute(e, text)

    def finish(self, out: dict[Elt, Verdict]) -> None:
        """A class that is not a permanent cycle dies, also where the page is not known; `pages` has those that are left."""
        for e, why in self.mortal.items():
            old = out[e]
            fresh(out, e, by="E")
            if old.status == "open":
                out[e] = Verdict("dies", "E", why, old.pages)
            elif old.status != "dies":
                self.contradiction(out, e, f"{old.detail}, yet {why}")

    def know(self, out: dict[Elt, Verdict], max_stem: int) -> None:
        self.sphere.know(out, max_stem)
        for m in self.complexes:
            if not isinstance(m, Complex):
                m.learn(out, max_stem)

    def apply(self, out: dict[Elt, Verdict], max_stem: int) -> int:
        """Decide what is open; the number of classes decided. The first time the rule is checked on what is known."""
        if not self.checked:
            self.checked = True
            count, wrong = self.check(out, max_stem)
            if wrong and not isinstance(out, Ledger):
                raise ArithmeticError("; ".join(wrong[:20]))
            self.tally.clear()
            self.tally.update({f"check, {k}": n for k, n in count.items()})
        self.know(out, max_stem)
        new, named = {}, {}
        read: dict[Elt, tuple[Ids, str]] = {}
        for e, old in out.items():
            if old.status not in ("open", "dies") or not (
                1 <= e[0][0] <= max_stem
            ):
                continue
            fresh(out, e)
            try:
                if old.status == "dies":
                    if found := self.name(e, old):
                        named[e] = found
                        read[e] = reads(out), "".join(sorted(self.spoke))
                    continue
                verdict = self.decide(e, old)
            except ArithmeticError as why:
                if not isinstance(out, Ledger):
                    raise
                out.dispute(e, str(why))
                continue
            if verdict is not None:
                new[e] = verdict
                read[e] = reads(out), "".join(sorted(self.spoke))
                self.tally[
                    "fewer pages"
                    if verdict.status == "open"
                    else verdict.status
                ] += 1
        self.tally["death, now with its target"] += len(named)
        for e, verdict in (new | named).items():
            ids, spoke = read[e]
            by = spoke or "K"
            fresh(out, by=f"E+{by}" if e in self.mortal else by)
            note_ids(out, ids)
            out[e] = verdict
        extensions = self.extensions(out, max_stem)
        self.tally["rule E"] += extensions
        return (
            sum(v.status != "open" for v in new.values())
            + len(named)
            + extensions
        )

    def check(
        self, out: dict[Elt, Verdict], max_stem: int
    ) -> tuple[Counter[str], list[str]]:
        """The rule on classes that other rules have decided: what it says, and every disagreement."""
        self.know(out, max_stem)
        ext, count, wrong = self.sphere.ext, Counter[str](), []
        for e, v in out.items():
            if v.status not in ("dies", "survives") or set(v.rule) <= set(
                SOURCES
            ):
                continue
            if not 1 <= e[0][0] <= max_stem:
                continue
            found = (
                ct.parse_differential(ext, v) if v.status == "dies" else None
            )
            if v.status == "dies" and found is None:
                continue
            pages = [found[0]] if found else list(range(2, e[0][0] + 2))
            deg = (e[0][0] - 1, e[0][1], ext.weight[e[0]] - e[1])
            fresh(out, e)
            for r, values in self.values(e, pages).items():
                hit = self.sphere.targets((deg[0], deg[1] + r, deg[2]), r)
                rest = {hit.reduce(x) for x in values}
                want = hit.reduce(found[2]) if found else 0
                kind = "differentials" if found else "zero on a page"
                if want not in rest:
                    wrong.append(f"{e} d_{r}: {v.detail}")
                    if isinstance(out, Ledger):
                        out.dispute(
                            e,
                            f"d_{r}: {v.detail}, against rule "
                            f"{''.join(sorted(self.spoke)) or 'K'}",
                        )
                count[
                    f"{kind}: "
                    + (
                        "wrong"
                        if want not in rest
                        else "the value"
                        if len(rest) == 1
                        else "among several"
                    )
                ] += 1
        return count, wrong


if __name__ == "__main__":
    ct.main(RuleM)
