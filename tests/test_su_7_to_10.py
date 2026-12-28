"""The 3-primary groups of SU(6) to SU(10) in the degrees 31 to 36, a second time: from exact sequences and one number per
even degree, without the K-theory of stunted projective spaces (`su_6_to_10_degrees_31_36_odd_part`). For pi_35 and pi_36
of SU(7) and SU(8) this is a check and no second proof: it takes for granted that the part Y of pi_36 is cyclic."""

from __future__ import annotations

from functools import cache
from math import factorial, prod

from test_harris_splittings import groups


@cache
def stirling(k: int, j: int) -> int:
    if k == j:
        return 1
    if j < 1 or j > k:
        return 0
    return j * stirling(k - 1, j) + stirling(k - 1, j - 1)


def exponent(p: int, x: int) -> int:
    e = 0
    while x % p == 0:
        x, e = x // p, e + 1
    return e


def largest(p: int, n: int, k: int) -> int:
    """The exponent of the largest cyclic summand of pi_{2k}(SU(n)) at p."""
    return min(
        exponent(p, factorial(j) * stirling(k, j)) for j in range(n, k + 1)
    )


def at_3(atlas: str, n: int, i: int) -> list[int]:
    """The orders of the 3-primary cyclic summands, largest first."""
    es = [k for p, k in groups()[atlas, n, i].elements() if p == 3]
    return sorted((3**k for k in es), reverse=True)


def rest(n: int, i: int) -> list[int]:
    """What SU(n) has beyond Sp(n // 2): the factor X, Y, Z or W of Harris's splitting."""
    out = at_3("classical_su", n, i)
    for x in at_3("classical_sp", n // 2, i):
        out.remove(x)
    return out


def test_the_number_in_every_even_degree() -> None:
    checked = 0
    for (atlas, n, i), g in groups().items():
        if atlas != "classical_su" or i % 2 or not 6 <= 2 * n <= i:
            continue
        for p in (3, 5, 7, 11, 13):
            got = max((k for q, k in g.elements() if q == p), default=0)
            assert got == largest(p, n, i // 2), (n, i, p)
            checked += 1
    assert checked >= 500, checked


def test_the_exact_sequences_give_the_groups() -> None:
    def sphere(n: int, i: int) -> int:
        return prod(at_3("classical_unstable", n, i))

    x = {i: rest(5, i) for i in range(31, 37)}
    w = {i: rest(11, i) for i in range(31, 37)}
    z = {i: rest(9, i) for i in (31, 32)} | {i: rest(10, i) for i in (33, 34)}
    y: dict[int, list[int]] = {}
    # degrees 33 and 34: everything around is 0
    assert x[33] == x[34] == z[33] == z[34] == []
    assert sphere(17, 34) == sphere(17, 35) == 1
    y[33] = y[34] = []
    # degree 32: a subgroup of a cyclic group, with the largest cyclic summand
    assert len(z[32]) == 1
    assert sphere(17, 33) == 1
    y[32] = [3 ** largest(3, 7, 16)]
    # pi_32(Y) -> pi_32(Z) -> pi_32(S^17) -> pi_31(Y) -> pi_31(Z) -> pi_31(S^17) = 0; pi_31(X) is cyclic and onto pi_31(Y)
    assert sphere(17, 31) == sphere(13, 31) == 1
    assert len(x[31]) == 1
    y[31] = [y[32][0] * sphere(17, 32) * z[31][0] // z[32][0]]
    # degree 36: subgroups of the cyclic group pi_36(W)
    assert len(w[36]) == 1
    assert sphere(21, 37) == sphere(21, 35) == sphere(13, 37) == 1
    z[36] = [3 ** largest(3, 9, 18)]
    z[35] = [z[36][0] * sphere(21, 36) * prod(w[35]) // w[36][0]]
    # assumed: pi_36(Y) is cyclic; the sequences alone also allow the orders 81 for pi_36(Y) and 9 for pi_35(Y)
    y[36] = [3 ** largest(3, 7, 18)]
    order = y[36][0] * prod(x[35]) // (prod(x[36]) * sphere(13, 36))
    assert order == 3
    y[35] = [order]
    for i in range(31, 37):
        for n in (7, 8):
            assert rest(n, i) == y[i], (n, i)
        for n in (9, 10):
            assert rest(n, i) == z[i], (n, i)
        assert rest(6, i) == x[i], i
