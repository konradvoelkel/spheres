"""What the last page of the Adams spectral sequence over R at the prime 2 (`ext_motivic_r_adams.py`) says about the groups. The argument is ours and
unrefereed; Claude has read it twice with the task to refute it. The numbered proofs, the tests against other sources and fourteen groups worked out by hand
are in `proofs/ext-r-groups.md`. It uses Belmont and Isaksen (arXiv 2001.03606v1): Table 14 as the complete list of the hidden extensions by rho to
coweight 11 (Proposition 9.1; its completeness is also tested here, by the orders over C), single rows of Tables 10, 11, 15 and 16, Remark 2.2 and
Corollary 3.5. That Tables 15 and 16 are complete is not used. Table 16 leaves out a multiple by rho of a row; `Bounds.hidden` adds it.

**What is computed.** M is the 2-completed group in a coweight c and stem s, finite, with the Adams filtration F^p; gr of a subgroup is a subspace
of E_infinity. For each n three subspaces are kept in each cell:

    U_n, contained in gr(2^n M);   V_n, containing gr(2^n M);   L_n, contained in gr(M[2^n]), the elements killed by 2^n.

No lifts are chosen, so nothing depends on a choice. For M with cyclic summands of the exponents k_i, the sum of max(0, k_i - n) is dim gr(2^n M),
so at least dim U_n, at most dim V_n and at most dim E_infinity - dim L_n (`groups`). The group is forced if one list of exponents is left.

**The rules.** 2 = h + rho eta, rho h = 0, h eta = 0. A class v is visible twice as (h_0 + rho h_1) v; "of order 2^n" means that some lift is killed
by 2^n. A lift of v minus a lift of 2-power order of the same class lies in higher filtration.

 1. Visible multiples (`visible`). If v is in U_n and w = (h_0 + rho h_1) v is not 0, then w is in U_(n+1). If v is in L_n, w is in L_(n-1). Table
    15 gives more of U_1 where rho eta times the lift has higher filtration than h times it.
 2. Filtration (`filtration`, `by_filtration`). An element of 2^n M is 2a with a in 2^(n-1) M. If the class of a, in filtration f, is not visible
    twice, then 2a is in F^(f+2); if moreover the class has a lift in 2^(n-1) M of order 2, that one can be subtracted. In the same way 2^n times a
    lift of v lies in F^(f+n+1) if v is not visible 2^n times. If V_n consists there of 2^n-multiples of elements of F^(f+1), these can be
    subtracted, one filtration after the other, and v is in L_n.
 3. Ideals (`ideal`, `products`). 2^n M and M[2^n] are ideals in the ring of all stable groups, and their product is 0. So if u is in gr(2^n M),
    then g u lies in V_n of the other cell for each class g, and g u = 0 if g is in L_n. If v is in L_n, so is g v. The same for hidden products by
    rho.
 4. Factors (`factors`). 2^n (g x) = g (2^n x). If 2^n x is in F^p, the product is in F^(p + f(g)). For g = rho, its class lies in the image of V_n,
    which `image` bounds with Table 14. In particular 2 rho^k x = rho^(k+1) eta x is a multiple of rho^(k+1).
 5. Classes killed by eta (`killed_by_eta`). Let (h_0 + rho h_1)^n v = 0. If eta x = 0, then 2^n x = h^n x, and rho and eta kill this element. So its class is killed by rho and
    h_1. eta x = 0 for some lift x of v if x = nu y or x = h y; if h_1 v = 0 and each class y of filtration >= f(v) + 2 in the stem of eta x with
    h_0 y = 0 is h_1 times a class of filtration > f(v) (h eta x = 0, and these multiples can be subtracted); and for the multiples by rho of
    the group in coweight 9, stem 19 (`eta_kills_19`): there eta x is in F^5, nu eta x = 0 and h_2 is injective on the filtration 5 of the stem 20,
    so eta x is in F^6 = {0, e}; e maps to 4 kappa-bar over C, and nu e to 4 nu kappa-bar, which is not 0 (see c). This contains Lemma 9.10 of Belmont and Isaksen.
 6. Real points (`killed_by_rho`, `real`). Real realization is a ring map Phi from the coweight c to the classical stem c with Phi(rho) = 1, so
    Phi(h) = 0. On constant elements it is the identity: rho^(c-1) times these is a group T of the order of the classical stem in the stem 1. For
    the coweights 6 and 8 to 11 the bound of `image` for rho^(c-1) M has the same order. So it is T, Phi is injective on it, and Phi is not 0 on an
    element of the stem s >= c whose class has a part that rho^(s-1) does not kill. Such a part of 2^n M belongs to 2^n times the classical stem. An
    element with Phi = 0 has a class that rho^(s-1) kills. Where fewer classes are left by rho^(s-1) than the cyclic classical stem needs (coweight
    11 from the stem 28, in the further stems of `ext_motivic_r_long.py`), Phi is not known to be onto, and the rule says only that Phi(2^n M) = 0
    once 2^n kills that stem.
 7. Cancellation (`cancel`). If h x and rho eta x are both the only element that is not 0 in the filtrations above x, then 2x = 0.
 8. rho^2 tau eta = 0 (`rho_squared`; Table 10 has the bracket <rho^2, tau eta, nu>). If rho^i eta^n z has the class th_1 y, Phi vanishes on both,
    and no class with Phi = 0 lies in higher filtration, then rho^i eta^n z = tau eta y', and 2^n rho^j z = rho^(j+n) eta^n z = 0 for j + n >= i +
    2.

**Single cells**, coweight 11 (`single`):

 a. Stem 23. Th_4 c_0 detects sigma times tau eta_4 (Table 11), and by the rules above 2 kills the whole group of tau eta_4 (stem 16, coweight 8).
 b. The class rho h_3 g in the stem 26 with a lift y. 8 rho^k y = rho^(k+3) eta^3 y, and eta^3 y is in F^8 of the stem 29. In the stem 26 the only
    class in the filtrations 8 to 13 is P^2 h_1^2 c_0. It is not the class of a multiple of rho: over C it is not 0 on the last page (in stem 27, weight 15,
    nothing has filtration <= 11), and multiples of rho are 0 over C. So rho^3 eta^3 y is in F^14 there, and rho^5 eta^3 y in F^14 of the stem 24, which is 0.
 c. Stem 19, x in <rho, h, y>, y = tau^2 sigma-bar (Table 10), of the class t^3 c_1. Here h y = 0 for every lift y: rho h y = 0, and rho is
    injective on the stem 19 of coweight 10. Then h x is in <h, rho, h> y, and <h, rho, h> lies in the stem 0 of coweight 1, where everything is a
    multiple of rho (Corollary 3.8: the cokernel of rho is the kernel of a map of Z_2 onto Z_2). So h kills the indeterminacy too. So 2x = rho t with t = eta x + m y, m in the stem 1 of coweight 1, where m becomes a
    multiple of tau eta over C. Over C, t becomes a multiple of eta in the stem 20, and eta pi_19 = 0 classically: else it would contain 4
    kappa-bar, but nu eta = 0 and 4 nu kappa-bar is not 0 (Isaksen, Wang and Xu, arXiv 2001.04511v3, Lemma 6.6). This holds over C in the weight 9 too,
    whose group of order 8 is mapped injectively to the classical one. So t = rho t' (Corollary 3.5), and 2x = rho^2 t'. The bound of `image` for rho^2 M leaves
    no class in the filtration 5 on which Phi vanishes. The other classes of the filtrations 3 and 4 have lifts of order 2, so this holds for all 2z
    in M.
 d. The same x. Phi is onto (6: rho^18 M is T), and a multiple of a lift of rho^8 h_3 g, in the filtration 5, can be subtracted so that Phi(x) = 0.
    Let KO be the C_2-equivariant real K-theory, 2-completed, and F the fibre of psi^3 - 1 on it. By Bott periodicity (8 sigma is spin, and -1 lifts
    to an element of order 2) pi_(20,8) KO = pi_12 KO (x) RO(C_2) is the lattice of the pairs (a, b), a = b modulo 2, of values at 1 and at the
    involution; psi^3 is (3^10, 3^6) on it, the second since it can be read off after restriction along S^12 -> S^(12 + 8 sigma), where the Euler
    class has the value 16 at the involution. pi_(19,8) KO = pi_11 KO (x) RO(C_2) = 0. As 3^10 - 1 and 3^6 - 1 are 8 times odd numbers, pi_(19,8) F
    = (Z/8)^2. Let e be the unit map over C_2. The class t^2 P^2 h_2 has a lift d, with Phi(d) = 0 since T has nothing in filtration 9. It generates
    the image of J in pi_19 over C, so e(d) = (a, b) with a and b odd. h acts by (2, 0), so e(rho eta d) = (0, 2b). Both have the order 8, and e is
    injective on the group V that they generate, V = (Z/8)^2. V is all that has Phi = 0 and filtration at least 9: both have the order 2^6. So x can
    be changed by V to have e(x) = 0. By c and Phi(2x) = 0, 2x is in V, and e(2x) = 0, so 2x = 0.
"""

from __future__ import annotations

from collections.abc import Callable, Iterable, Iterator
from functools import partial
from itertools import count

import ext_motivic_r as R
import ext_motivic_r_adams as A

Cell = tuple[int, int]  # coweight, stem
Space = tuple[int, ...]  # a basis of a subspace of a degree of E_infinity
Graded = dict[int, Space]  # by filtration
Levels = dict[Cell, list[Graded]]

N = 7  # the largest exponent that is looked at
# the 2-primary classical stems as exponents
CLASSICAL = {
    4: [],
    5: [],
    6: [1],
    7: [4],
    8: [1, 1],
    9: [1, 1, 1],
    10: [1],
    11: [3],
}
# the class of tau eta: th_1, which rho^2 kills, and not th_1 + rho^2 h_2
TAU_ETA = ((1, 1, 1), 1)
# the coweights 1 to 3 serve as factors only
CELLS: list[Cell] = [
    *((c, s) for c in (1, 2, 3) for s in range(1, 15)),
    *((c, s) for c, stems in A.CELLS.items() for s in stems),
]


def span(vectors: Iterable[int]) -> Space:
    return tuple(A.echelon(vectors).values())


def elements(basis: Space) -> list[int]:
    out = [0]
    for v in basis:
        out += [x ^ v for x in out]
    return out


def meet(a: Space, b: Space) -> Space:
    other = set(elements(b))
    return span(x for x in elements(a) if x in other)


def inside(v: int, a: Space) -> bool:
    return not A.rest(v, A.echelon(a))


def partitions(n: int, largest: int) -> Iterator[tuple[int, ...]]:
    if n == 0:
        yield ()
    for k in range(min(n, largest), 0, -1):
        for rest in partitions(n - k, k):
            yield (k, *rest)


class Multiplier:
    """A class g and its products with the basis of a degree: `rows` in coordinates of the degree `to`."""

    def __init__(
        self, g: tuple[A.Degree, int], to: A.Degree, rows: Space
    ) -> None:
        self.g, self.to, self.rows = g, to, rows

    def times(self, v: int) -> int:
        out = 0
        for i in R.bits(v):
            out ^= self.rows[i]
        return out


def multipliers(
    adams: A.Adams, page: A.Page
) -> dict[A.Degree, list[Multiplier]]:
    """By degree: the products with rho^m times the generators of E_infinity as an algebra over F2[rho], in the cells of `CELLS`."""
    known, out = set(CELLS), {}
    generators = [
        (d, v)
        for d, v in adams.indecomposable(page, adams.module(page))
        if d[0] <= max(A.CELLS)
    ]
    for c, s in CELLS:
        for f in range(1, A.LAST + 1):
            d, some = (c, s, f), []
            for e, g in generators:
                t = A.plus(d, e)
                if (
                    t[0] > max(A.CELLS)
                    or t[2] > A.LAST
                    or t[1] + t[2] > A.TOTAL
                ):
                    continue
                rows = [adams.times(g, e, x, d) for x in page.at(d)[1]]
                for m in count():
                    to = (t[0], t[1] - m, t[2])
                    now = [
                        page.coordinates(adams.rho(y, t, m), to) for y in rows
                    ]
                    if to[1] < 1 or not any(now):
                        break
                    if to[:2] in known:
                        q = (e[0], e[1] - m, e[2])
                        name = (
                            page.coordinates(adams.rho(g, e, m), q)
                            if q[1] >= 0
                            else 0
                        )
                        some.append(Multiplier((q, name), to, tuple(now)))
            out[d] = some
    return out


class Bounds:
    def __init__(
        self,
        groups: A.Groups,
        multiply: dict[A.Degree, list[Multiplier]],
    ) -> None:
        self.page, self.multiply = groups, multiply
        self.size: dict[Cell, dict[int, int]] = {
            (c, s): {
                f: n
                for f in range(1, A.LAST + 1)
                if (n := groups.size((c, s, f)))
            }
            for c, s in CELLS
        }
        self.order = {x: sum(n.values()) for x, n in self.size.items()}
        self.sources = {by: self.hidden(by) for by in groups.hidden}
        self.points = {x: self.killed_by_rho(x) for x in CELLS}
        self.U, self.V, self.L = (self.start(k) for k in (0, 1, 2))
        self.check_eta_19()
        self.changed = True
        while self.changed:
            self.changed = False
            for x in CELLS:
                for n in range(1, N + 1):
                    self.visible(x, n)
                    self.filtration(x, n)
                    self.real(x, n)
                    self.ideal(x, n)
                    self.products(x, n)
                    self.by_filtration(x, n)
                    self.killed_by_eta(x, n)
            for x in CELLS:
                for n in range(1, N + 1):
                    self.factors(x, n)
            for x in CELLS:
                self.count(x)
            self.cancel()
            self.rho_squared()
            self.single()
        # `groups` looks at the exponents to N only: 2^N kills every group
        assert all(
            not any(self.V[x][N].values())
            or all(len(self.L[x][N][f]) == n for f, n in self.size[x].items())
            for x in CELLS
        )

    def hidden(self, by: str) -> dict[A.Degree, tuple[int, A.Degree, int]]:
        """The rows of a table of hidden extensions by the degree of the source, with their multiples by rho^k."""
        out: dict[A.Degree, tuple[int, A.Degree, int]] = {}
        for d, t, y, x in self.page.hidden[by]:
            while x and y:
                assert out.setdefault(d, (x, t, y)) == (x, t, y)
                x, y = self.page.act("rho", x, d), self.page.act("rho", y, t)
                d, t = A.plus(d, A.SHIFT["rho"]), A.plus(t, A.SHIFT["rho"])
        return out

    def start(self, kind: int) -> Levels:
        """U, V or L with nothing known: U_0 and V_n are everything, U_n for n > 0 and L_n are 0."""
        return {
            x: [
                {
                    f: self.full(x, f) if kind == 1 or n == kind == 0 else ()
                    for f in self.size[x]
                }
                for n in range(N + 1)
            ]
            for x in CELLS
        }

    # E_infinity

    def full(self, x: Cell, f: int) -> Space:
        return tuple(1 << i for i in range(self.size[x].get(f, 0)))

    def act(self, by: str, v: int, x: Cell, f: int) -> int:
        return self.page.act(by, v, (*x, f)) if v else 0

    def double(self, v: int, x: Cell, f: int, n: int = 1) -> int:
        """(h_0 + rho h_1)^n v."""
        above = (x[0], x[1] + 1)
        for q in range(f, f + n):
            eta = self.act("eta", v, x, q)
            v = self.act("h", v, x, q) ^ self.act("rho", eta, above, q + 1)
        return v

    def doubles(self, x: Cell, n: int, p: int) -> Graded:
        """The visible 2^n-multiples of classes of filtration >= p."""
        return {
            f + n: span(self.double(v, x, f, n) for v in self.full(x, f))
            for f in self.size[x]
            if f >= p
        }

    def whole(self, x: Cell, p: int) -> dict[int, list[int]]:
        """gr(rho F^p M), in the stem below: visible products and targets of Table 14 (by descending induction on the filtration)."""
        out: dict[int, list[int]] = {}
        for f in self.size[x]:
            if f >= p:
                some = [self.act("rho", v, x, f) for v in self.full(x, f)]
                out.setdefault(f, []).extend(some)
                if hit := self.sources["rho"].get((*x, f)):
                    out.setdefault(hit[1][2], []).append(hit[2])
        return out

    def image(self, x: Cell, some: Graded) -> Graded:
        """Contains gr(rho A) if gr(A) lies in `some`. If rho kills a class v of A, then rho a is rho times an element of higher filtration of M, or the class
        is a source of Table 14."""
        out: dict[int, list[int]] = {}
        lost = None
        for f in sorted(some):
            visible = [self.act("rho", v, x, f) for v in some[f]]
            out.setdefault(f, []).extend(visible)
            if lost is None and len(span(visible)) < len(some[f]):
                lost = f
        if lost is not None:
            for f, vectors in self.whole(x, lost + 1).items():
                out.setdefault(f, []).extend(vectors)
            if hit := self.sources["rho"].get((*x, lost)):
                out.setdefault(hit[1][2], []).append(hit[2])
        return {f: span(v) for f, v in out.items() if any(v)}

    # changes

    def order_divides(self, x: Cell, n: int, f: int, v: int) -> None:
        """v is in L_n."""
        if not v or inside(v, self.L[x][n][f]):
            return
        self.changed = True
        for m in range(n, N + 1):
            self.L[x][m][f] = span([*self.L[x][m][f], v])
        if w := self.double(v, x, f):
            assert n > 1, "twice this class is visible"
            self.order_divides(x, n - 1, f + 1, w)

    def restrict(self, x: Cell, n: int, f: int, some: Space) -> None:
        """gr(2^n M) lies in `some` in the filtration f."""
        new = meet(self.V[x][n][f], some)
        if len(new) < len(self.V[x][n][f]):
            self.changed = True
            for m in range(n, N + 1):
                self.V[x][m][f] = meet(self.V[x][m][f], new)

    def multiple(self, x: Cell, n: int, f: int, v: int) -> None:
        """v is in U_n."""
        if v and not inside(v, self.U[x][n][f]):
            self.changed = True
            self.U[x][n][f] = span([*self.U[x][n][f], v])

    # rules 1 and 2

    def visible(self, x: Cell, n: int) -> None:
        for f in self.size[x]:
            for v in self.U[x][n - 1][f]:
                if w := self.double(v, x, f):
                    self.multiple(x, n, f + 1, w)
            above = (x[0], x[1] + 1)
            hit = self.sources["h"].get((*x, f)) if n == 1 else None
            if not hit or above not in self.size:
                continue
            v, t, y = hit
            # eta times the lift is in F^(f+2), so rho eta times it in rho F^(f+2)
            if not self.act("eta", v, x, f) and all(
                g > t[2] or not any(w)
                for g, w in self.whole(above, f + 2).items()
            ):
                self.multiple(x, 1, t[2], y)

    def filtration(self, x: Cell, n: int) -> None:
        size, V, L = self.size[x], self.V[x], self.L[x]
        two = {
            f + n - 1: span(self.double(v, x, f, n - 1) for v in L[n][f])
            for f in size
        }  # classes with a lift in 2^(n-1) M of order 2
        low, more = 99, {}
        for f in sorted(size):
            lost = [
                v
                for v in elements(V[n - 1][f])
                if not self.double(v, x, f) and not inside(v, two.get(f, ()))
            ]
            if not lost:
                continue
            if all(inside(v, L[1][f]) for v in lost):
                # a lift of order 2 can be subtracted, but it is not in 2^(n-1) M: what is left is twice an element of F^(f+1)
                more = self.doubles(x, 1, f + 1)
                low = min(
                    (
                        g + 2
                        for g in size
                        if g > f
                        and not all(
                            inside(v, L[1][g])
                            for v in self.not_visible(x, g, 1)
                        )
                    ),
                    default=99,
                )
            else:
                low = f + 2
            break
        for f in size:
            if f < low:
                old = [
                    self.double(v, x, f - 1) for v in V[n - 1].get(f - 1, ())
                ]
                self.restrict(x, n, f, span([*old, *more.get(f, ())]))

    def not_visible(self, x: Cell, f: int, n: int) -> Space:
        """The classes with (h_0 + rho h_1)^n v = 0."""
        return tuple(
            A.kernel(self.size[x][f], lambda v: self.double(v, x, f, n))
        )

    def by_filtration(self, x: Cell, n: int) -> None:
        for f in sorted(self.size[x], reverse=True):
            everything = {g: self.full(x, g) for g in self.size[x] if g > f + n}
            if self.absorbed(x, n, f, everything):
                for v in self.not_visible(x, f, n):
                    self.order_divides(x, n, f, v)

    def absorbed(self, x: Cell, n: int, f: int, some: Graded) -> bool:
        """2^n times a lift of a class in filtration f has its class in `some`: whether 2^n-multiples of F^(f+1) can always be subtracted until
        nothing is left. After the first one only V_n bounds what is left."""
        have, first = self.doubles(x, n, f + 1), True
        for g in sorted(self.size[x]):
            left = self.V[x][n][g]
            if first:
                left = meet(left, some.get(g, ()))
            if left:
                first = False
                if len(meet(left, have.get(g, ()))) < len(left):
                    return False
        return True

    # rules 3 and 4

    def ideal(self, x: Cell, n: int) -> None:
        for f in self.size[x]:
            keep = elements(self.V[x][n][f])
            if len(keep) == 1:
                continue
            for m in self.multiply[(*x, f)]:
                target = (
                    ()
                    if self.is_killed(m, n)
                    else self.V[m.to[:2]][n].get(m.to[2], ())
                )
                keep = [u for u in keep if inside(m.times(u), target)]
            for by in ("rho", "eta"):
                t = A.plus((*x, f), A.SHIFT[by])
                if t[:2] in self.size and t[2] <= A.LAST:
                    target = self.V[t[:2]][n].get(t[2], ())
                    keep = [
                        u for u in keep if inside(self.act(by, u, x, f), target)
                    ]
            if self.hidden_product(x, n, f):
                source = self.sources["rho"][*x, f][0]
                keep = [u for u in keep if u != source]
            self.restrict(x, n, f, span(keep))

    def is_killed(self, m: Multiplier, n: int) -> bool:
        """Whether some lift of the multiplier is killed by 2^n."""
        (c, s, f), g = m.g
        if not g or (c, s) not in self.size:
            return False
        return inside(g, self.L[c, s][n][f])

    def hidden_product(self, x: Cell, n: int, f: int) -> bool:
        """Whether Table 14 excludes its source in this degree from gr(2^n M): for each lift, rho times it has a class outside of V_n. The lift
        differs from the one with the printed product by an element of F^(f+1)."""
        hit, below = self.sources["rho"].get((*x, f)), (x[0], x[1] - 1)
        if not hit or below not in self.size:
            return False
        more = {g: span(v) for g, v in self.whole(x, f + 1).items()}
        V, (_, t, y) = self.V[below][n], hit
        if any(meet(w, V.get(g, ())) for g, w in more.items() if g < t[2]):
            return False
        return not any(
            inside(y ^ w, V[t[2]]) for w in elements(more.get(t[2], ()))
        )

    def products(self, x: Cell, n: int) -> None:
        for f in self.size[x]:
            for m in self.multiply[(*x, f)]:
                some = (
                    self.full(x, f) if self.is_killed(m, n) else self.L[x][n][f]
                )
                for v in some:
                    self.order_divides(m.to[:2], n, m.to[2], m.times(v))
            for by in ("rho", "eta"):
                t = A.plus((*x, f), A.SHIFT[by])
                if t[:2] in self.size and t[2] <= A.LAST:
                    for v in self.L[x][n][f]:
                        self.order_divides(
                            t[:2], n, t[2], self.act(by, v, x, f)
                        )

    def factors(self, x: Cell, n: int) -> None:
        below = (x[0], x[1] - 1)
        for f in self.size[x]:
            for i, v in enumerate(self.full(x, f)):
                p = f + n + (not self.double(v, x, f, n))
                some = {g: w for g, w in self.V[x][n].items() if g >= p and w}
                if (
                    below in self.size
                    and (w := self.act("rho", v, x, f))
                    and self.absorbed(below, n, f, self.image(x, some))
                ):
                    self.order_divides(below, n, f, w)
                for m in self.multiply[(*x, f)]:
                    y, g = m.to[:2], m.to[2]
                    if not m.rows[i] or inside(m.rows[i], self.L[y][n][g]):
                        continue
                    low = min(some, default=99) + g - f
                    high = {
                        q: self.full(y, q) for q in self.size[y] if q >= low
                    }
                    if self.absorbed(y, n, g, high):
                        self.order_divides(y, n, g, m.rows[i])

    # rule 5

    def killed_by_eta(self, x: Cell, n: int) -> None:
        for f in self.size[x]:
            some = list(self.kernel_of_eta(x, f)) if f < A.LAST else []
            for m in self.multiply.get((x[0] - 1, x[1] - 3, f - 1), ()):
                if m.g[0] == A.NAMES["h2"][:3]:
                    some += m.rows
            if all(
                not meet(self.V[x][n][g], self.killed_by_both(x, g))
                for g in self.size[x]
                if g > f + n
            ):
                for v in meet(span(some), self.not_visible(x, f, n)):
                    self.order_divides(x, n, f, v)

    def kernel_of_eta(self, x: Cell, f: int) -> Space:
        """Classes with a lift that eta kills, without Table 16."""
        visible = A.kernel(self.size[x][f], lambda v: self.act("eta", v, x, f))
        if not visible or self.no_target_of_eta(x, f):
            return tuple(visible)
        # eta h = 0
        some = [self.act("h", v, x, f - 1) for v in self.full(x, f - 1)]
        if x[0] == 9 and x[1] <= 19:
            some += self.eta_kills_19(x, f)
        return meet(tuple(visible), span(some))

    def no_target_of_eta(self, x: Cell, f: int) -> bool:
        """Whether eta times a lift can be made 0 if h_1 kills the class: what is left is killed by h_0, and h_1 F^(f+1) can be subtracted."""
        above = (x[0], x[1] + 1)

        def h(g: int, v: int) -> int:
            return self.act("h", v, above, g)

        for g in range(f + 2, A.LAST + 1):
            left = A.kernel(self.page.size((*above, g)), partial(h, g))
            some = (
                [self.act("eta", v, x, g - 1) for v in self.full(x, g - 1)]
                if g - 1 > f
                else []
            )
            if not all(inside(v, span(some)) for v in left):
                return False
        return True

    def check_eta_19(self) -> None:
        """What rule 5 uses in coweight 9, stem 19."""
        top, above = (9, 19), (9, 20)
        there = {g: self.page.size((*above, g)) for g in range(5, A.LAST + 1)}
        assert min(self.size[top]) == 3
        assert {g for g, n in there.items() if n} == {5, 6}
        assert there[6] == 1
        assert not any(self.act("eta", v, top, 3) for v in self.full(top, 3))
        assert any(
            len(span(m.rows)) == there[5]
            for m in self.multiply[9, 20, 5]
            if m.g[0] == A.NAMES["h2"][:3]
        )

    def eta_kills_19(self, x: Cell, f: int) -> list[int]:
        """rho^k times the classes in coweight 9, stem 19."""
        top = (9, 19)
        if f not in self.size[top]:
            return []
        some = list(self.full(top, f))
        for s in range(19, x[1], -1):
            some = [self.act("rho", v, (9, s), f) for v in some]
        return some

    def killed_by_both(self, x: Cell, f: int) -> Space:
        """Contains the classes of the elements that rho and eta kill and on which Phi vanishes."""
        return span(
            u
            for u in elements(self.points[x][f])
            if not self.act("rho", u, x, f)
            and (f == A.LAST or not self.act("eta", u, x, f))
        )

    # rule 6

    def killed_by_rho(self, x: Cell) -> Graded:
        """The classes on whose lifts Phi can vanish; everything where the rule says nothing."""
        everything = {f: self.full(x, f) for f in self.size[x]}
        c, stem = x
        if stem < c or not self.reaches_the_points(c):
            return everything

        def power(f: int) -> Callable[[int], int]:
            def times(v: int) -> int:
                for s in range(stem, 1, -1):
                    v = self.act("rho", v, (c, s), f)
                return v

            return times

        return {
            f: tuple(A.kernel(self.size[x][f], power(f))) for f in self.size[x]
        }

    def reaches_the_points(self, c: int) -> bool:
        """Whether gr(rho^(c-1) M), M in the stem c, is bounded by the order of the classical stem."""
        if not CLASSICAL.get(c):
            return False
        some = {f: self.full((c, c), f) for f in self.size[c, c]}
        for s in range(c, 1, -1):
            some = self.image((c, s), some)
        return sum(map(len, some.values())) == sum(CLASSICAL[c])

    def real(self, x: Cell, n: int) -> None:
        """The classical stems with this rule are cyclic or killed by 2."""
        seen = [
            f
            for f in sorted(self.size[x])
            for _ in range(self.size[x][f] - len(self.points[x][f]))
        ]
        if not seen:
            return
        cyclic = len(CLASSICAL[x[0]]) == 1
        if cyclic and len(seen) != sum(CLASSICAL[x[0]]):
            # Phi is not onto by counting: a class that rho^(s-1) kills may have a lift with Phi != 0, so the filtrations of the image are not known.
            # Only that Phi is 0 on 2^n M, when 2^n kills the classical stem, is left.
            assert len(seen) < sum(CLASSICAL[x[0]])
            if n < sum(CLASSICAL[x[0]]):
                return
        for f in self.size[x]:
            if f not in (seen[n:] if cyclic else []):
                self.restrict(x, n, f, self.points[x][f])

    # rules 7 and 8, and counting

    def cancel(self) -> None:
        for d, (v, t, y) in self.sources["h"].items():
            x, above = d[:2], (d[0], d[1] + 1)
            hit = self.sources["eta"].get(d)
            if x not in self.size or not hit or hit[0] != v:
                continue
            _, u, w = hit
            here = {g: n for g, n in self.size[x].items() if g > d[2]}
            there = {g: n for g, n in self.size[above].items() if g > d[2] + 1}
            if (
                here == {t[2]: 1}
                and there == {u[2]: 1}
                and self.act("rho", w, above, u[2]) == y
            ):
                self.order_divides(x, 1, d[2], v)

    def rho_squared(self) -> None:
        for (c, s), size in self.size.items():
            if c not in CLASSICAL:
                continue
            for f in size:
                for z in self.full((c, s), f):
                    # 2^n Phi(z) = 0
                    for n in range(max(CLASSICAL[c], default=1), 4):
                        self.by_tau_eta(c, s, f, z, n)

    def by_tau_eta(self, c: int, s: int, f: int, z: int, n: int) -> None:
        v = z
        for q in range(n):
            v = self.act("eta", v, (c, s + q), f + q)
        for i in range(s + n - 1):
            x = (c, s + n - i)
            if not v:
                return
            if x in self.size and self.is_tau_eta(x, f + n, v):
                w = z
                for j in range(1, s):
                    w = self.act("rho", w, (c, s - j + 1), f)
                    if w and j + n >= i + 2:
                        self.order_divides((c, s - j), n, f, w)
                return
            v = self.act("rho", v, x, f + n)

    def is_tau_eta(self, x: Cell, f: int, v: int) -> bool:
        if any(self.points[x][g] for g in self.size[x] if g > f):
            return False
        rows = [
            row
            for m in self.multiply.get((x[0] - 1, x[1] - 1, f - 1), ())
            if m.g == TAU_ETA
            for row in m.rows
        ]
        return inside(v, span(rows))

    def groups(self, x: Cell) -> list[tuple[int, ...]]:
        """All groups that the bounds allow, as the exponents of the cyclic summands."""

        def dim(some: Graded) -> int:
            return sum(map(len, some.values()))

        order = self.order[x]
        low = [dim(some) for some in self.U[x]]
        high = [
            min(dim(v), order - dim(k))
            for v, k in zip(self.V[x], self.L[x], strict=True)
        ]
        return [
            p
            for p in partitions(order, N)
            if all(
                low[n] <= sum(max(0, k - n) for k in p) <= high[n]
                for n in range(1, N + 1)
            )
        ]

    def count(self, x: Cell) -> None:
        """What the groups that are left say about the subspaces."""
        left = self.groups(x)
        assert left, "no group is left"
        for n in range(1, N + 1):
            most = max(sum(max(0, k - n) for k in p) for p in left)
            if most == sum(map(len, self.U[x][n].values())):
                for f in self.size[x]:
                    self.restrict(x, n, f, self.U[x][n][f])
            if most == 0:
                for f in self.size[x]:
                    for v in self.full(x, f):
                        self.order_divides(x, n, f, v)

    # single cells

    def single(self) -> None:
        # a
        assert self.page.size((11, 23, 4)) == 1
        two = self.L[8, 16][1]
        if all(len(two[f]) == n for f, n in self.size[8, 16].items()):
            self.order_divides((11, 23), 1, 4, 1)
        # b
        assert {f for f in range(8, 14) if self.page.size((11, 26, f))} == {13}
        assert self.page.size((11, 26, 5)) == 1  # rho h_3 g
        v = 1
        for s in range(26, 14, -1):
            v = self.act("rho", v, (11, s), 5)
            if (11, s - 1) in self.size:
                self.order_divides((11, s - 1), 3, 5, v)
        # c: the other classes in the filtrations 3 and 4 have lifts of order 2
        x = (11, 19)
        L, V = self.L[x][1], self.V[x][1]
        if len(L[4]) < self.size[x][4] or len(L[3]) < self.size[x][3] - 1:
            return
        some = {f: self.full((11, 21), f) for f in self.size[11, 21]}
        some = self.image((11, 20), self.image((11, 21), some))
        self.restrict(x, 1, 5, some[5])
        # d
        low = [f for f in V if f < 9 and meet(V[f], self.points[x][f])]
        above = [len(self.points[x][f]) for f in self.size[x] if f >= 9]
        if not low and sum(above) == 6:
            for v in self.full(x, 3):
                self.order_divides(x, 1, 3, v)
