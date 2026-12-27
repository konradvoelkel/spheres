"""Formulas from works of Vladimir Voevodsky, as the essays and the corrections page state them.

The motivic Steenrod squares act on H**(B mu_2^n) = F2[tau, rho][u_i, v_i]/(u_i^2 = tau v_i + rho u_i).
A monomial is (a, b, ((e_1, m_1), ...)) for tau^a rho^b prod u_i^e_i v_i^m_i; an element is a set of monomials.
"""

from functools import cache
from itertools import product
from math import comb

Mono = tuple[int, int, tuple[tuple[int, int], ...]]
Elt = frozenset[Mono]

N = 5
ONE: Mono = (0, 0, ((0, 0),) * N)


def mono_mul(x: Mono, y: Mono) -> Elt:
    out: set[tuple[int, int, tuple[tuple[int, int], ...]]] = {
        (x[0] + y[0], x[1] + y[1], ())
    }
    for (e, m), (f, n) in zip(x[2], y[2], strict=True):
        new: set[tuple[int, int, tuple[tuple[int, int], ...]]] = set()
        for a, b, r in out:
            if e + f == 2:
                new ^= {(a + 1, b, (*r, (0, m + n + 1)))}
                new ^= {(a, b + 1, (*r, (1, m + n)))}
            else:
                new ^= {(a, b, (*r, (e + f, m + n)))}
        out = new
    return frozenset(out)


def mul(x: Elt, y: Elt) -> Elt:
    out: Elt = frozenset()
    for s, t in product(x, y):
        out ^= mono_mul(s, t)
    return out


TAU: Elt = frozenset({(1, 0, ONE[2])})
RHO: Elt = frozenset({(0, 1, ONE[2])})


def letter(i: int, e: int, m: int) -> Mono:
    return (0, 0, tuple((e, m) if j == i else (0, 0) for j in range(N)))


def split(x: Mono) -> tuple[Mono, Mono] | None:
    """One generator and the rest, or None for 1."""
    a, b, r = x
    if a:
        return (1, 0, ONE[2]), (a - 1, b, r)
    if b:
        return (0, 1, ONE[2]), (a, b - 1, r)
    for i, (e, m) in enumerate(r):
        if e or m:
            rest = tuple(
                (0, m) if e and j == i else (e, m - 1) if j == i else q
                for j, q in enumerate(r)
            )
            return letter(i, 1, 0) if e else letter(i, 0, 1), (a, b, rest)
    return None


def on_generator(k: int, g: Mono) -> Elt:
    if k == 0:
        return frozenset({g})
    if g[0]:
        return RHO if k == 1 else frozenset()
    if g[1]:
        return frozenset()
    i = next(j for j, q in enumerate(g[2]) if q != (0, 0))
    if g[2][i] == (1, 0):
        return frozenset({letter(i, 0, 1)}) if k == 1 else frozenset()
    return frozenset({letter(i, 0, 2)}) if k == 2 else frozenset()


@cache
def sq_mono(k: int, x: Mono) -> Elt:
    if k < 0:
        return frozenset()
    s = split(x)
    if s is None:
        return frozenset({x}) if k == 0 else frozenset()
    g, y = s
    out: Elt = frozenset()
    for r in range(min(k, 2) + 1):
        left = on_generator(r, g)
        if not left:
            continue
        term = mul(left, sq_mono(k - r, y))
        if k % 2 == 0 and r % 2 == 1:
            term = mul(TAU, term)
        out ^= term
        if k % 2 == 1 and r % 2 == 1:  # rho * Sq^r Sq^(k-1-r), both odd
            out ^= mul(RHO, mul(left, sq_mono(k - 1 - r, y)))
    return out


def sq(k: int, x: Elt) -> Elt:
    out: Elt = frozenset()
    for m in x:
        out ^= sq_mono(k, m)
    return out


def binom(n: int, k: int) -> int:
    return comb(n, k) % 2 if 0 <= k <= n else 0


def adem(a: int, b: int, x: Elt) -> Elt:
    """Sq^a Sq^b x by the corrected Theorem 10.2."""
    out: Elt = frozenset()
    for j in range(a // 2 + 1):
        if binom(b - 1 - j, a - 2 * j):
            t = sq(a + b - j, sq(j, x))
            if a % 2 == 0 and b % 2 == 0 and j % 2 == 1:
                t = mul(TAU, t)
            out ^= t
        if (a + b) % 2 == 1 and j % 2 == 1:
            c = (
                binom(b - 1 - j, a - 2 * j)
                if a % 2 == 0
                else binom(b - 1 - j, a - 1 - 2 * j)
            )
            if c:
                out ^= mul(RHO, sq(a + b - j - 1, sq(j, x)))
    return out


TESTS: list[Elt] = [
    frozenset(
        {
            (
                0,
                0,
                tuple(
                    (1, 0) if i < n else (0, 1) if i < n + m else (0, 0)
                    for i in range(N)
                ),
            )
        }
    )
    for n in range(N + 1)
    for m in range(N + 1 - n)
]


def test_corrected_adem_relations() -> None:
    for b in range(1, 9):
        for a in range(1, min(2 * b, 10 - b)):
            for x in TESTS:
                assert sq(a, sq(b, x)) == adem(a, b, x), (a, b)


def test_rho_term_is_needed() -> None:
    """Sq^2 Sq^3 = Sq^5 + Sq^4 Sq^1 + rho Sq^3 Sq^1, and the term with rho is not 0."""
    seen = False
    for x in TESTS:
        r = mul(RHO, sq(3, sq(1, x)))
        assert sq(2, sq(3, x)) == sq(5, x) ^ sq(4, sq(1, x)) ^ r
        seen |= bool(r)
    assert seen


def test_degrees_of_the_printed_term() -> None:
    """Printed: rho Sq^(a+b+j) Sq^(j-1) and rho Sq^(a+b+j-1) Sq^j; the degree a+b fits only for j = 0."""
    for a, b, j in product(range(1, 9), range(1, 9), range(5)):
        assert (1 + (a + b + j) + (j - 1) == a + b) == (j == 0)
        assert (1 + (a + b + j - 1) + j == a + b) == (j == 0)


def test_q2_is_no_commutator() -> None:
    """Sq^4 Q_1 + Q_1 Sq^4 = Q_2 + rho Q_0 Q_1 Sq^2, with Q_i u = v^(2^i), Q_i v = 0, derivations up to rho."""

    def q1(x: Elt) -> Elt:
        return sq(1, sq(2, x)) ^ sq(2, sq(1, x))

    def q2(x: Elt) -> Elt:
        return sq(4, sq(2, x)) ^ sq(2, sq(4, x))

    seen = False
    for x in TESTS:
        comm = sq(4, q1(x)) ^ q1(sq(4, x))
        rest = comm ^ mul(RHO, sq(1, q1(sq(2, x))))
        # Q_2 = [Q_0, q_2] with q_2 = [Sq^4, Sq^2]
        assert rest == sq(1, q2(x)) ^ q2(sq(1, x))
        seen |= comm != rest
    assert seen
