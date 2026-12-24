"""Rule F: products y a where neither factor need be a permanent cycle, from the cofibres of 2, eta and nu.

It is used by `complex_transport.py --complexes DIR --products DIR --duality`. It replaces the Toda brackets <alpha, 2, theta_j>, which the
literature takes one by one, by one statement without a condition on crossing differentials.

Let M be the cofibre of a map detected by h, j: S -> M its bottom cell, q: M -> top cell. The dual of M is M again, up to a shift, and
the dual of j is q. So the evaluation M ^ DM -> S pairs the Adams spectral sequences, E_r(M) x E_r(M) -> E_r(S), with

    <j(y), z> = y q(z)     and     d_r <u, z> = <d_r u, z> + <u, d_r z>.

RULE. Let h a = 0 in Ext, and let z in Ext(M) have q(z) = a.
F1. If j(y) and z survive to E_r(M), then y a survives to E_r(S). If both are permanent cycles, so is y a.
F2. If moreover d_r(j(y)) = 0, and d_r(a) = t in Ext, not only up to targets of shorter differentials, then d_r(y a) = y t.
    For q(d_r z) = t, so d_r(z) = z' with <j(y), z'> = y t. In particular d_r(y a) = 0 if d_r(a) = 0, also where d_r(z) is not zero.

y itself may support a differential: d_2(h_6) = h_0 h_5^2, but j(h_6) is a permanent cycle of the cofibre of 2, as 2 theta_5 = 0.

How far j(y) and z survive is read off the cofibre of h modulo tau, as in rule M (`Complex.survives`). ORDERS are the three classes for
which this is a published theorem instead; they are used only on request. The proof is ours and nobody has refereed it:
`research/stems-procedure.md`, section 5.
"""

from __future__ import annotations

from collections import defaultdict
from collections.abc import Mapping, Sequence
from typing import TYPE_CHECKING

import cofibre_transport as ct
from cofibre_transport import Elt, Trideg, Verdict
from product_transport import TAU
from proof_trace import Ids, begin, end, note_ids

if TYPE_CHECKING:
    from complex_transport import Complex, Values
    from product_transport import Products

FOREVER = 10**6
# (complex, y) with j(y) a permanent cycle because 2 theta = 0, theta the class that h_(j-1)^2 detects: an element of the homotopy of
# the cofibre over theta has filtration at most 1, as h_0 h_(j-1)^2 is not zero in Ext, and there h_j is the only class.
ORDERS: dict[tuple[str, Elt], str] = {
    ("C2", ((15, 1, 0), 0)): "2 sigma^2 = 0",
    ("C2", ((31, 1, 0), 0)): "2 theta_4 = 0",
    ("C2", ((63, 1, 0), 0)): "2 theta_5 = 0",
}

# how far the lift z of a survives: d_r(y a) is known to be 0 for r <= the first number; then a page r and t with d_r(y a) = y t
type Life = tuple[int, tuple[int, int] | None]


class Duality:
    """Rule F in the form `RuleM` asks of a small complex."""

    name = "duality"

    def __init__(
        self,
        complexes: Sequence[Complex],
        products: Products,
        orders: Mapping[tuple[str, Elt], str] | None = None,
    ) -> None:
        self.complexes, self.products = complexes, products
        self.s, self.orders = products.s, dict(orders or {})
        self.letter = "O" if self.orders else "F"
        self.lives: dict[tuple[str, Elt], tuple[Life, Ids]] = {}
        self.ends: dict[tuple[str, Elt], int] = {}
        self.pairs: dict[
            Trideg, list[tuple[int, int, Life, str | None, Ids]]
        ] = {}

    def learn(self, out: dict[Elt, Verdict], max_stem: int) -> None:
        """Every product y a of the table, with the page to which rule F speaks about it. After `Products.learn`."""
        self.lives, self.ends = {}, {}
        self.pairs = defaultdict(list)
        cycle = {e for e, v in out.items() if v.status == "survives"}
        for f, (g, _) in self.products.factors.items():
            if f == TAU:
                continue
            for e in out:
                got = self.products.times(f, e)
                if got is None or not got[1] or got[0][0] > max_stem:
                    continue
                for y, a, by in ((g, e, f), (e, g, None)):
                    if y in cycle:  # rule P
                        continue
                    for m in self.complexes:
                        last = self.end(m, y)
                        if last < 2:
                            continue
                        life = self.life(m, a)
                        if life[0] >= 2 or life[1]:
                            ids = self.lives[m.name, a][1]
                            self.pairs[got[0]].append(
                                (got[1], last, life, by, ids)
                            )

    def end(self, m: Complex, y: Elt) -> int:
        """The last page r with d_r(j(y)) = 0 proved, all shorter ones being zero too."""
        key = m.name, y
        if key not in self.ends:
            try:
                self.ends[key] = self._end(m, y)
            except m.unknown:
                self.ends[key] = 0
        return self.ends[key]

    def _end(self, m: Complex, y: Elt) -> int:
        deg = self.products.degree(y)
        self.s.basis(deg)
        if not 1 < deg[0] <= m.last:
            return 0
        below = self.s.i(deg)[self.s.ext.index[y][1]]
        x = apply(m.bottom_columns(deg), below)
        dies, _ = m.first(deg, x)
        if (m.name, y) in self.orders:
            if dies:
                raise ArithmeticError(
                    f"{m.name}: {y} supports a d_{dies}, yet {self.orders[m.name, y]}"
                )
            return FOREVER
        for r in range(2, deg[0] + 3):
            if r in (dies, m.through.get(deg, -2) + 1):
                return r - 1
            if not m.survives((deg[0] - 1, deg[1] + r, deg[2]), r):
                return r - 1
        return FOREVER

    def life(self, m: Complex, a: Elt) -> Life:
        key = m.name, a
        if key not in self.lives:
            out = self.s.hidden.out
            outer = begin(out)
            try:
                life = self._life(m, a)
            except m.unknown:
                life = 0, None
            self.lives[key] = life, end(out, outer, False)
        return self.lives[key][0]

    def _life(self, m: Complex, a: Elt) -> Life:
        """The longest life of a lift, for the worst of the cosets of reductions that are possible."""
        s = self.s
        deg = self.products.degree(a)
        s.basis(deg)
        up = deg[0] + m.stem, deg[1], deg[2] + m.weight
        if up[0] > m.last or s.h(m.h, deg)[s.ext.index[a][1]]:
            return 0, None
        same = {apply(m.bottom_columns(up), v) for v in s.i(up)}
        span = ct.Space()
        for v in same:
            span.add(v)
        members = {0}
        for row in span.rows.values():
            members |= {x ^ row for x in members}
        found = [
            max(
                (self.one_lift(m, a, deg, up, start ^ u) for u in members),
                key=lambda x: (x[0], x[1] is not None),
            )
            for start in m.lifts(a, deg, up)
        ]
        worst = min(x[0] for x in found)
        after = {x[1] for x in found}
        return worst, after.pop() if len(after) == 1 else None

    def one_lift(
        self, m: Complex, a: Elt, deg: Trideg, up: Trideg, z: int
    ) -> Life:
        """The lift of a whose reduction is z."""
        s = self.s
        dies, _ = m.first(up, z)
        for r in range(2, up[0] + 3):
            to = deg[0] - 1, deg[1] + r, deg[2]
            got = s.hidden.before(a, r + 1)
            if got is None:
                return r - 1, None
            if s.ext.nonzero(to) and not ct.no_earlier_boundary(s.ext, to, r):
                return r - 1, None  # d_r(a) is known up to such targets only
            if got[0]:
                return r - 1, (r, got[1])
            if r in (dies, m.through.get(up, -2) + 1):
                return r, None
            if not m.survives((up[0] - 1, up[1] + r, up[2]), r):
                return r, None
        return FOREVER, None

    def study(self, e: Elt, pages: Sequence[int]) -> Values | None:
        """d_r(e) for e = y a + c with c a permanent cycle."""
        deg = self.products.degree(e)
        self.s.basis(deg)
        x = 1 << self.s.ext.index[e][1]
        out: Values = {}
        ledger = self.s.hidden.out
        for v, stop, (last, then), factor, ids in self.pairs.get(deg, ()):
            outer, old = begin(ledger), dict(out)
            if self.products.permanent(deg, v ^ x):
                note_ids(ledger, ids)
                for r in pages:
                    if r <= min(stop, last):
                        narrow(out, r, {0})
                if then and then[0] in pages and then[0] <= stop and factor:
                    self.next(deg, then, factor, out)
            end(ledger, outer, out != old)
        return out or None

    def next(
        self, deg: Trideg, then: tuple[int, int], y: str, out: Values
    ) -> None:
        """F2, y being one of the factors of the table."""
        r, t = then
        f = self.products.factors[y][1]
        to = deg[0] - 1, deg[1] + r, deg[2]
        low = to[0] - f[0], to[1] - f[1], to[2] - f[2]
        value = self.products.times_vector(y, low, t)
        if value is None or not self.products.complete(to):
            return
        if value in self.s.proved(to, r):
            narrow(out, r, {0})
            return
        rows = list(self.s.targets(to, r).rows.values())
        if len(rows) <= CAP:
            values = {value}
            for row in rows:
                values |= {u ^ row for u in values}
            narrow(out, r, values)


CAP = 10


def apply(columns: Sequence[int], v: int) -> int:
    out = 0
    for b in ct.bits(v):
        out ^= columns[b]
    return out


def narrow(out: Values, page: int, values: set[int]) -> None:
    out[page] = out[page] & values if page in out else values
