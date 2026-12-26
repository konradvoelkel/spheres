"""The unit map of tmf on Ext at the prime 2, and what it says about the differentials of the sphere.

The map Ext_A -> Ext_A(2) is a map of rings and, on every page, of spectral sequences: phi(d_r x) = d_r(phi x). The input is
the data set of Lin, Wang and Xu (Zenodo 14272279), four of its files about tmf and the map, and its basis for the sphere (`S0_AdamsE2_basis.csv`): the ring Ext_A(2) (generators
and relations, a Groebner basis), the images of the generators of Ext_A, and the differentials of tmf. Their differentials
of the sphere are not read.

`Tmf` checks what it reads: every differential of d_2 against the Leibniz rule. `UnitMap` carries phi to the basis of Ext_A that
`ext_bounds.py` uses (Zenodo 8021736), without choosing an isomorphism of the two rings: a generator is identified only where
its bidegree leaves no choice or the choice does not change the image, and products do the rest. Every class that is a product in
several ways is a check.
"""

from __future__ import annotations

import csv
from collections import defaultdict
from collections.abc import Callable, Iterator
from pathlib import Path
from typing import Any

from ext_bounds import Bideg, bits

type Monomial = tuple[
    int, ...
]  # the generators in increasing order, with repetition
type Polynomial = frozenset[Monomial]
ZERO: Polynomial = frozenset()


def read(path: Path) -> list[dict[str, str]]:
    with path.open(encoding="utf-16") as fh:
        return list(csv.DictReader(fh))


def monomial(text: str) -> Monomial:
    """`0,2,2,1` is h_0^2 h_2."""
    a = [int(x) for x in text.split(",")] if text else []
    return tuple(
        g for g, e in zip(a[::2], a[1::2], strict=True) for _ in range(e)
    )


def polynomial(text: str) -> Polynomial:
    return frozenset(monomial(m) for m in text.split(";")) if text else ZERO


class Ring:
    """F_2[generators] modulo a Groebner basis; the first monomial of a relation is the leading one."""

    def __init__(self, degrees: list[Bideg], relations: list[str]) -> None:
        self.degrees = degrees
        self.rules: dict[int, list[tuple[Monomial, Polynomial]]] = defaultdict(
            list
        )
        for text in relations:
            lead, _, rest = text.partition(";")
            m = monomial(lead)
            self.rules[m[0]].append((m, polynomial(rest)))
        self.normal: dict[Monomial, Polynomial] = {(): frozenset({()})}

    def degree(self, m: Monomial) -> Bideg:
        return sum(self.degrees[g][0] for g in m), sum(
            self.degrees[g][1] for g in m
        )

    @staticmethod
    def divide(m: Monomial, d: Monomial) -> Monomial | None:
        rest = list(m)
        for g in d:
            if g not in rest:
                return None
            rest.remove(g)
        return tuple(rest)

    def is_normal(self, m: Monomial) -> bool:
        return all(
            self.divide(m, lead) is None
            for g in set(m)
            for lead, _ in self.rules[g]
        )

    def reduce(self, m: Monomial) -> Polynomial:
        if m not in self.normal:
            out: Polynomial = frozenset({m})
            for g in set(m):
                for lead, rest in self.rules[g]:
                    q = self.divide(m, lead)
                    if q is not None:
                        out = ZERO
                        for t in rest:
                            out ^= self.reduce(tuple(sorted(q + t)))
                        break
                else:
                    continue
                break
            self.normal[m] = out
        return self.normal[m]

    def times(self, a: Polynomial, b: Polynomial) -> Polynomial:
        out = ZERO
        for x in a:
            for y in b:
                out ^= self.reduce(tuple(sorted(x + y)))
        return out


class Tmf:
    """Ext_A(2) with a basis in each bidegree, and the differentials of tmf."""

    def __init__(self, folder: Path, last: int) -> None:
        gens = read(folder / "tmf_AdamsE2_generators.csv")
        self.ring = Ring(
            [(int(g["stem"]), int(g["s"])) for g in gens],
            [r["rel"] for r in read(folder / "tmf_AdamsE2_relations.csv")],
        )
        self.last = last
        # one basis vector per row: (vector, page it is hit on or None, page of its own differential or None, target)
        self.rows: dict[
            Bideg, list[tuple[int, int | None, int | None, int | None]]
        ] = defaultdict(list)
        self.basis: dict[Bideg, list[Monomial]] = defaultdict(list)
        table = read(folder / "tmf_AdamsE2_ss.csv")
        top: dict[int, int] = defaultdict(int)
        for r in table:
            top[int(r["stem"])] = max(top[int(r["stem"])], int(r["s"]))
        self.top = top
        for m in self.monomials(last, max(top.values())):
            self.basis[self.ring.degree(m)].append(m)
        for ms in self.basis.values():
            ms.sort(
                reverse=True
            )  # their order; it holds in all bidegrees of the sphere, whose basis they list
        self.index = {
            m: i for ms in self.basis.values() for i, m in enumerate(ms)
        }
        for r in table:
            k, level = (int(r["stem"]), int(r["s"])), int(r["level"])
            if k[0] > last:
                continue
            v = self.bits_of(r["base"])
            d = None if r["diff"] == "[NULL]" else self.bits_of(r["diff"])
            if level < 5000:
                self.rows[k].append((v, level, None, None))
            else:
                self.rows[k].append(
                    (v, None, None if level == 9000 else 10000 - level, d)
                )
        self.check()

    @staticmethod
    def bits_of(text: str) -> int:
        return sum(1 << int(i) for i in text.split(",")) if text else 0

    def monomials(self, last: int, high: int) -> Iterator[Monomial]:
        """The monomials that no leading monomial divides, to stem `last` and filtration `high`."""
        todo: list[Monomial] = [()]
        while todo:
            m = todo.pop()
            yield m
            for g in range(m[-1] if m else 0, len(self.ring.degrees)):
                new = (*m, g)
                n, f = self.ring.degree(new)
                if n <= last and f <= high and self.ring.is_normal(new):
                    todo.append(new)

    def vector(self, p: Polynomial) -> int:
        return sum(1 << self.index[m] for m in p)

    def poly(self, k: Bideg, v: int) -> Polynomial:
        return frozenset(self.basis[k][i] for i in bits(v))

    def differential(self, k: Bideg, v: int, r: int) -> int | None:
        """d_r(v), up to targets of shorter differentials; None if the table does not say. v must live to E_r."""
        pivots: dict[int, tuple[int, int]] = {}
        for i, row in enumerate(self.rows[k]):
            x, c = row[0], 1 << i
            while x and x.bit_length() in pivots:
                a = pivots[x.bit_length()]
                x, c = x ^ a[0], c ^ a[1]
            pivots[x.bit_length()] = (x, c)
        c = 0
        while v:
            if v.bit_length() not in pivots:
                return None
            a = pivots[v.bit_length()]
            v, c = v ^ a[0], c ^ a[1]
        out = 0
        for i in bits(c):
            _, _, page, d = self.rows[k][i]
            if page is None:
                continue
            if page < r:
                raise ArithmeticError(
                    f"a class of tmf at {k} does not live to E_{r}"
                )
            if page == r:
                if d is None:
                    return None
                out ^= d
        return out

    def first(
        self, k: Bideg, v: int, r: int, last: int = 30
    ) -> tuple[int, int] | None:
        """The first page from r on with d(v) != 0, and the value; None if there is none or it is not known."""
        for q in range(r, last):
            low = self.shorter((k[0] - 1, k[1] + q), q)
            d = self.differential(k, v, q)
            if d is None:
                return None
            if low.reduce(d):
                return q, d
        return None

    def shorter(self, k: Bideg, r: int) -> Echelon:
        """The span of the targets of d_q, q < r."""
        out = Echelon()
        for v, hit, _, _ in self.rows.get(k, ()):
            if hit is not None and hit < r:
                out.add(v)
        return out

    def check(self) -> None:
        """The basis has the size of the table, and d_2 obeys the Leibniz rule on products with every generator."""
        for k, ms in self.basis.items():
            if k[1] <= self.top[k[0]] and len(self.rows[k]) != len(ms):
                raise ArithmeticError(
                    f"tmf at {k}: {len(ms)} monomials, {len(self.rows[k])} rows"
                )
        self.checked = 0
        d2 = {}
        for g, k in enumerate(self.ring.degrees):
            v = (
                self.differential(k, 1 << self.index[(g,)], 2)
                if k[0] <= self.last
                else None
            )
            if v is not None:
                d2[g] = self.poly((k[0] - 1, k[1] + 2), v)
        for m, i in self.index.items():
            if len(m) < 2 or any(g not in d2 for g in m):
                continue
            k = self.ring.degree(m)
            want = ZERO
            for j, g in enumerate(m):
                want ^= self.ring.times(frozenset({m[:j] + m[j + 1 :]}), d2[g])
            t = k[0] - 1, k[1] + 2
            if t[1] > self.top[t[0]]:
                continue
            if self.differential(k, 1 << i, 2) != self.vector(want):
                raise ArithmeticError(
                    f"d_2 of tmf at {k} breaks the Leibniz rule"
                )
            self.checked += 1


class Echelon:
    """Vectors with a value attached, in echelon form."""

    def __init__(self) -> None:
        self.rows: dict[int, tuple[int, Polynomial]] = {}

    def split(self, v: int, value: Polynomial = ZERO) -> tuple[int, Polynomial]:
        rest = 0
        while v:
            row = self.rows.get(v.bit_length())
            if row is None:
                rest |= 1 << (v.bit_length() - 1)
                v ^= 1 << (v.bit_length() - 1)
            else:
                v, value = v ^ row[0], value ^ row[1]
        return rest, value

    def reduce(self, v: int) -> int:
        return self.split(v)[0]

    def add(self, v: int, value: Polynomial = ZERO) -> bool:
        rest, value = self.split(v, value)
        if rest:
            self.rows[rest.bit_length()] = (rest, value)
        elif value:
            raise ArithmeticError("the unit map is not well defined on a class")
        return bool(rest)

    def __len__(self) -> int:
        return len(self.rows)


class UnitMap:
    """phi: Ext_A -> Ext_A(2) in the basis of `ext_bounds.Bounds`, where it is known."""

    def __init__(self, b: Any, folder: Path, tmf: Tmf) -> None:
        self.b, self.tmf = b, tmf
        raw = {r["id"]: r["map"] for r in read(folder / "map_S0_to_tmf.csv")}
        images = {g: polynomial(m) for g, m in raw.items()}
        if "[NULL]" in raw.values():
            raise ValueError("a generator without an image in tmf")
        self.generators = {int(g): m for g, m in raw.items()}
        new: dict[Bideg, list[Polynomial]] = defaultdict(list)
        for g in read(folder / "S0_AdamsE2_generators.csv"):
            value = ZERO
            for m in images[g["id"]]:
                value ^= tmf.ring.reduce(m)
            new[int(g["stem"]), int(g["s"])].append(value)
        self.at: dict[Bideg, Echelon] = defaultdict(Echelon)
        self.at[0, 0].add(1, frozenset({()}))
        gens: list[tuple[Bideg, int, Polynomial]] = []
        for k in sorted(b.dim, key=lambda k: (k[0] + k[1], k[0])):
            if (
                k == (0, 0)
                or not b.dim[k]
                or k[0] > tmf.last
                or k[1] > b_filtration(b)
            ):
                continue
            here = self.at[k]
            for a, x, value in gens:
                c = k[0] - a[0], k[1] - a[1]
                if c != (0, 0) and c in self.at and len(here) <= b.dim[k]:
                    for y, other in list(self.at[c].rows.values()):
                        v = b.mul2(a, x, c, y)
                        here.add(v, tmf.ring.times(value, other))
            missing = b.dim[k] - len(here)
            if missing and missing == len(new[k]):
                same = not any(value for _, value in here.rows.values())
                if same and (missing == 1 or not any(new[k])):
                    i = 0
                    while len(here) < b.dim[k]:
                        if here.reduce(1 << i):
                            gens.append((k, 1 << i, new[k].pop()))
                            here.add(1 << i, gens[-1][2])
                        i += 1

    def of(self, k: Bideg, v: int) -> int | None:
        """phi(v) in the basis of tmf, None where it is not known."""
        if k[0] > self.tmf.last:
            return None
        if not self.tmf.basis.get(k):
            return 0
        rest, value = self.at[k].split(v) if k in self.at else (v, ZERO)
        return None if rest else self.tmf.vector(value)

    def permanent(self, k: Bideg) -> Echelon:
        """A space that contains the permanent cycles of tmf at k: see `stopped`."""
        permanent = Echelon()
        rows = self.tmf.rows.get(k, ())
        unknown = min(
            (page for _, _, page, target in rows if page and target is None),
            default=None,
        )
        for v, hit, page, target in rows:
            if (
                hit is not None
                or page is None
                or target is None
                or (unknown is not None and page >= unknown)
            ):
                permanent.add(v)
        return permanent

    def stopped(self, k: Bideg) -> int:
        """A lower bound for dim E_2 - dim(permanent cycles) at k: the rank of (d_2, phi) on the classes with a known image,
        phi taken modulo a space that contains the permanent cycles of tmf: the classes without a known differential, and
        if one of them is undetermined from E_q on, also the sources on E_q and later, since the sum may be permanent."""
        permanent = self.permanent(k)
        size = len(self.tmf.basis.get(k, ()))
        if len(permanent) == size or k not in self.at:
            return 0
        d2 = self.b.d2.get(k, {})
        rank = Echelon()
        for x, value in self.at[k].rows.values():
            d = 0
            for i in bits(x):
                d ^= d2.get(i, 0)
            rank.add(permanent.reduce(self.tmf.vector(value)) | d << size)
        return len(rank)

    def stopped_in_their_basis(self, folder: Path) -> dict[Bideg, int]:
        """The same rank in the basis of the data set itself, where phi is known on every class: a rank does not depend on the
        basis, so nothing has to be identified. Their table lists d_2 up to stem + filtration 176; beyond, phi alone counts."""
        images = [ZERO] * (1 + max(self.generators))
        for g, text in self.generators.items():
            for m in polynomial(text):
                images[g] ^= self.tmf.ring.reduce(m)
        power: dict[tuple[int, int], Polynomial] = {}

        def raised(g: int, e: int) -> Polynomial:
            if (g, e) not in power:
                power[g, e] = (
                    images[g]
                    if e == 1
                    else self.tmf.ring.times(raised(g, e - 1), images[g])
                )
            return power[g, e]

        values: dict[Bideg, list[tuple[int, int, Polynomial]]] = defaultdict(
            list
        )
        for r in read(folder / "S0_AdamsE2_basis.csv"):
            k = int(r["stem"]), int(r["s"])
            if not self.tmf.basis.get(k) or not 0 < k[0] <= self.tmf.last:
                continue
            word = [int(x) for x in r["mon"].split(",")]
            value: Polynomial = frozenset({()})
            for g, e in zip(word[::2], word[1::2], strict=True):
                value = self.tmf.ring.times(value, raised(g, e))
                if not value:
                    break
            d2 = r["d2"]
            values[k].append(
                (
                    int(r["index"]),
                    0
                    if d2 in ("", "[NULL]")
                    else sum(1 << int(i) for i in d2.split(",")),
                    value,
                )
            )
        out = {}
        for k, classes in values.items():
            permanent, size = self.permanent(k), len(self.tmf.basis[k])
            rank = Echelon()
            for _, d, value in classes:
                rank.add(permanent.reduce(self.tmf.vector(value)) | d << size)
            out[k] = len(rank)
        return out

    def equations(
        self,
        r: int,
        page: Any,
        state: Callable[[Bideg], str],
        lift: Callable[[Bideg, int], int],
        var: dict[tuple[Bideg, int, int], int],
        one: int,
        equation: Callable[[int], None],
        seen: set[Bideg],
    ) -> int:
        """phi(d_r x) = d_r(phi x) for the classes x of a page; and where tmf has a longer differential on phi x that the
        page of the sphere cannot follow, d_r(x) != 0. Returns the number of equations; `seen` collects the sources."""
        count = 0
        for k, q in page.items():
            t = k[0] - 1, k[1] + r
            if (k, 0, 0) not in var:
                continue
            values = [self.of(t, lift(t, 1 << j)) for j in range(page[t].d)]
            low = self.tmf.shorter(t, r)
            for i in range(q.d):
                x = self.of(k, lift(k, 1 << i))
                if x is None:
                    continue
                d = self.tmf.differential(k, x, r)
                if d is not None and None not in values:
                    d = low.reduce(d)
                    reduced = [low.reduce(v or 0) for v in values]
                    for c in range(max([d, *reduced]).bit_length()):
                        row = one if d >> c & 1 else 0
                        for j, v in enumerate(reduced):
                            row ^= (v >> c & 1) << var[k, i, j]
                        equation(row)
                        count += 1
                        seen.add(k)
                if page[t].d == 1 and self.must_stop(
                    k, x, r, page, state, lift
                ):
                    equation(1 << var[k, i, 0] | one)
                    count += 1
                    seen.add(k)
        return count

    def must_stop(
        self,
        k: Bideg,
        x: int,
        r: int,
        page: Any,
        state: Callable[[Bideg], str],
        lift: Callable[[Bideg, int], int],
    ) -> bool:
        """tmf has d_q(phi x) != 0 for some q > r, no class of the sphere maps to the value, and there is no page between."""
        found = self.tmf.first(k, x, r)
        if found is None or found[0] == r:
            return False
        q, d = found
        if any(state((k[0] - 1, k[1] + p)) != "zero" for p in range(r + 1, q)):
            return False
        t = k[0] - 1, k[1] + q
        if state(t) == "unknown":
            return False
        span = self.tmf.shorter(t, q)
        for j in range(page[t].d if state(t) == "known" else 0):
            v = self.of(t, lift(t, 1 << j))
            if v is None:
                return False
            span.add(v)
        return bool(span.reduce(d))


def b_filtration(b: Any) -> int:
    """The filtrations in which the products of `Bounds` are loaded."""
    import ext_bounds

    return ext_bounds.FMAX
