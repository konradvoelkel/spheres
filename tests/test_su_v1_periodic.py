"""The 2-primary groups of SU(n) and of odd spheres against their v1-periodic groups: Bendersky and Davis, Amer. J. Math.
114 (1992), and Mahowald, Ann. of Math. 116 (1982)."""

from __future__ import annotations

from collections import Counter
from functools import cache
from math import comb, factorial

from conftest import real_table
from test_symplectic_v1_periodic import nu, two_parts


def a(k: int, j: int) -> int:
    return sum((-1) ** (i + j) * comb(j, i) * i**k for i in range(j + 1))


@cache
def e(k: int, n: int) -> int:
    """The least nu(a(k, j)) for n <= j <= k. As j! divides a(k, j), the search can stop early."""
    best = nu(a(k, n))
    for j in range(n + 1, k + 1):
        if nu(factorial(j)) >= best:
            break
        best = min(best, nu(a(k, j)))
    return best


def d(k: int, n: int) -> int:
    """Theorem 1.1 b), p. 466, for n > 2."""
    if n % 2:
        return 0
    jump = e(k, n) - e(k, n - 1)
    return int(
        ((k - n) % 4 == 1 and jump == 3)
        or ((k - n) % 4 == 2 and jump == 1)
        or (
            k % 4 == 1
            and n % 4 == 2
            and nu(k - n + 1) >= n - 3
            and jump == n - 1
        )
    )


def printed(k: int, n: int) -> int:
    """Proposition 5.5, pp. 492 and 493."""

    def v(m: int) -> int:
        return nu(m) if m else 99

    return {
        1: 0,
        2: 1,
        3: min(2, 1 + v(k)),
        4: 4 if k % 4 == 3 else 3,
        5: min(4, 2 + v(k - 3)) if k % 2 else min(6, 2 + v(k - 12)),
        6: min(8, 3 + v(k - 13)) if k % 2 else min(6, 3 + v(k - 4)),
        7: min(8, 3 + v(k - 13)) if k % 2 else min(8, 5 + v(k - 6)),
    }[n]


def largest_e(n: int) -> int:
    """The largest e(k, n) over all large k: a search over the residues r of k modulo 2^s. For odd i the residue fixes i^k
    modulo 2^(s+2), and the even i do not count. A residue is done when some a(k, j) is not 0 modulo 2^(s+2)."""
    todo, best = [(0, 1), (1, 1)], 0
    while todo:
        r, s = todo.pop()
        assert s < 40
        q = 2 ** (s + 2)
        rest = (
            sum(comb(j, i) * pow(i, r, q) for i in range(1, j + 1, 2)) % q
            for j in range(n, n + 12)
        )
        found = [nu(x) for x in rest if x]
        if found:
            best = max(best, min(found))
        else:
            todo += [(r, s + 1), (r + 2**s, s + 1)]
    return best


def test_the_formulas_of_the_paper() -> None:
    for n in range(1, 8):
        for k in range(n, 200):
            assert e(k, n) == printed(k, n), (k, n)
    # the k with d(k, n) = 1: p. 493 has these, without the 13 modulo 32 for n = 6
    assert {k % 4 for k in range(4, 200) if d(k, 4)} == {2}
    assert all(
        d(k, 6) == (k % 16 in (0, 4, 8) or k % 32 == 13) for k in range(6, 300)
    )


def test_the_table_of_exponents() -> None:
    """The table on p. 493, for n = 3 to 17, with two corrections (erratum bendersky_davis_1992_exponents).
    The last three take ten seconds each; run once, they agree."""
    table = [2, 4, 6, 8, 8, 11, 12, 14, 15, 15, 18, 22, 22, 23, 24]
    ours = [largest_e(n) for n in range(3, 15)]
    assert [n for n, x in enumerate(ours, 3) if x != table[n - 3]] == [14]
    assert ours[14 - 3] == 21 == e(2061, 14) and d(2061, 14) == 0
    assert max(e(k, 14) for k in range(14, 30)) <= 21  # the small k
    # n = 6: the value 8 is taken only where d = 1
    assert max(e(k, 6) - d(k, 6) for k in range(6, 300)) == 7


def two_primary(atlas: str) -> dict[tuple[int, int], list[int]]:
    """The finite groups the atlas has at 2, integral or completed, by (n, i): the orders of the cyclic summands at 2."""
    out = {}
    for (name, key, _), slot in real_table().items():
        if name != atlas:
            continue
        (_, n), _, (_, i) = key
        for pick in slot["pick"].values():
            c = slot["cands"][pick]
            loc = c.localization
            at_2 = loc and loc["kind"] == "completion" and loc.get("at") == 2
            if (
                c.status == "proved"
                and (loc is None or at_2)
                and all(
                    t.startswith(("Z/", "(Z/")) or t == "0"
                    for t in c.plain.split(" + ")
                )
            ):
                out[n, i] = two_parts(c.plain)
    return out


def test_the_cyclic_summand_of_su() -> None:
    """pi_{2k}(SU(n)) for k >= n > 2. No theorem says it for a single group: the periodic group is a summand of some later
    one, and Proposition 5.2 names no bound. But it holds in all we have."""
    have = {
        (n, i // 2): g
        for (n, i), g in two_primary("classical_su").items()
        if 2 < n <= 12 and i % 2 == 0 and i >= 2 * n
    }
    assert len(have) >= 64
    wrong = {
        x: g
        for x, g in have.items()
        if 2 ** (e(*x[::-1]) - d(*x[::-1])) not in g
    }
    assert wrong == {}


def sphere(j: int, n: int) -> list[int]:
    """v1^{-1}pi_{2n+1+j}(S^{2n+1}), Proposition 2.2 a), pp. 468 and 469: the orders of the cyclic summands."""
    eps, r = int(n % 4 in (1, 2)), j % 8
    out = [2] * {0: 1, 1: 2, 2: 1}.get(r, 0)
    out += [2] * {0: 2, 1: 1, 7: 1}.get((j - 4 * eps) % 8, 0)
    if r in (2, 3):
        out.append(2 ** min(n + eps, 3))
    if r in (6, 7):
        out.append(2 ** min(n - eps, 1 + nu(j + 8 - r)))
    return sorted((x for x in out if x > 1), reverse=True)


def test_odd_spheres() -> None:
    """Mahowald's Theorem 1.5 (p. 68) says that pi_{2n+1+j}(S^{2n+1}) maps onto J_j(P^{2n}) for j >= 2n+1, j not 6 modulo 8,
    and in the other degrees from 2n+8+2i on, where 2^i is the 2-part of j+2. For j >= 2n+2 the target is the periodic
    group. The printed range is too large (erratum mahowald_1982_theorem_1_5_range); from j = 2n+3 on every group we have
    is large enough."""
    seen, summand, small = 0, 0, set()
    for (m, i), g in two_primary("classical_unstable").items():
        n, j = m // 2, i - m
        if m % 2 == 0 or m < 3 or j < 2 * n + 2:
            continue
        if j % 8 == 6 and j < 2 * n + 8 + 2 * nu(j + 2):
            continue
        h = sphere(j, n)
        seen += 1
        summand += not Counter(h) - Counter(g)
        if len(g) < len(h) or any(x < y for x, y in zip(g, h, strict=False)):
            small.add((m, j))
    assert small == {(3, 4), (11, 12), (55, 56)}
    # all three are cases that Theorem 7.10 (p. 99) excludes: j = 2n+2, and j is 4 modulo 8, or 0 modulo 8 and not a power of 2
    assert all(
        j == m + 1 and (j % 8 == 4 or (j % 8 == 0 and j & (j - 1)))
        for m, j in small
    )
    assert seen >= 300 and summand >= seen - 10
