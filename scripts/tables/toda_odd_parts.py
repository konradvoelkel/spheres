"""The p-primary parts of the odd spheres, p odd, from Toda's Theorem 11.1.

H. Toda, On iterated suspensions II, J. Math. Kyoto Univ. 5 (1966), 209-250:
for m >= 1 and k < 2p^2(p-1) - 3 the p-component of pi_{2m+1+k}(S^{2m+1}) is
A(m,k) + B(m,k) + U_1(m,k) + ... + U_4(m,k), with the summands of (11.3),
(11.4) and (11.6) to (11.9). `summands` lists them, clause by clause.

    uv run python scripts/tables/toda_odd_parts.py P FIRST LAST

prints the cells n, k, group for odd n from 3 to min(k + 2, 35).
"""

import argparse
from collections.abc import Iterator


def limit(p: int) -> int:
    """Toda's theorem holds for the stems below this one."""
    return 2 * p * p * (p - 1) - 3


def stable(p: int, m: int, k: int) -> Iterator[tuple[str, int]]:
    """(11.3) and (11.4): the summands that suspend into the stable group."""
    q = 2 * (p - 1)
    if (k + 1) % q == 0:
        r = (k + 1) // q
        if r % p:
            yield f"α_{r}", p
        elif r // p < p:
            yield f"α'_{r}", p * p if m >= 2 else p
    for r in range(k):
        for s in range(1, p):
            low = p - 1 if r else p if s == 1 else p + 1
            if k == ((r + s) * p + s - 1) * q - 2 * (r + 1) and m >= low:
                yield f"β_1^{r}β_{s}", p
            low = 1 if r or s == 1 else 2
            if k == ((r + s) * p + s) * q - 2 * (r + 1) - 1 and m >= low:
                yield f"α_1β_1^{r}β_{s}", p


def higher_types(p: int, m: int, k: int) -> Iterator[tuple[str, int]]:
    """(11.6) to (11.8): U_4, U_3 and U_2."""
    q = 2 * (p - 1)
    for ell in range(k):
        j = m - ell * p
        for s in range(2, p - ell):
            if ell and k == ((s + ell) * p + s - 1) * q - 3 and 0 <= j <= p:
                yield f"u_4({ell},β_{s})", p
        for r in range(k):
            for s in range(1, p):
                total = (r + s + ell) * p + s
                if (
                    ell
                    and (r or s == 1)
                    and k == (total - 1) * q - 2 * (r + 1) - 1
                    and 0 <= j <= p - 2
                ):
                    yield f"u_3({ell},β_1^{r}β_{s})", p
                if r and k == total * q - 2 * (r + 1) and 1 <= j <= p - 1:
                    yield f"ū_3({ell},β_1^{r}β_{s})", p
    if (k + 2) % (p * q) == 0:
        s = (k + 2) // (p * q)
        if 2 <= m < s * p - 1 or (m == p - 1 and s == 1):
            yield f"γ_{s}", p * p
        elif m == 1 or (m == s * p - 1 and s >= 2):
            yield f"γ_{s}", p


def first_type(p: int, m: int, k: int) -> Iterator[tuple[str, int]]:
    """(11.9): U_1, the images of p_*."""
    q = 2 * (p - 1)
    if (k + 2) % q == 0:
        r = (k + 2) // q
        if r - m == p * p - p and m < p - 1:
            yield f"p_*Q̄(α_{r - m - 1})", p
            yield f"p_*Q(β_1^{p - 1})", p
        if m < r and r % p and r - m != p * p - p:
            yield f"p_*Q̄(α_{r - m - 1})" if m < r - 1 else "p_*Q(ι)", p
    for r in range(k):
        for s in range(1, p):
            total = ((r + s) * p + s + m) * q
            if m == 1 and r == 0 and s >= 2:
                continue
            if (
                k == total - 2 * (r + 2)
                and (m + 1) % p
                and (r, s) != (p - 2, 1)
            ):
                yield f"p_*Q(β_1^{r}β_{s})", p
            if k == total - 2 * (r + 1) - 1 and m % p:
                yield f"p_*Q̄(β_1^{r}β_{s})", p
    if (k + 4) % ((p + 1) * q) == 0 and 2 <= m < (k + 4) // ((p + 1) * q):
        yield "the last clause of (11.9)", p


def summands(p: int, n: int, k: int) -> list[tuple[str, int]]:
    """The generators of the p-part of pi_{n+k}(S^n), n >= 3 odd, with their
    orders."""
    if n < 3 or n % 2 == 0 or not 0 < k < limit(p):
        raise ValueError(f"outside Toda's theorem: p={p}, n={n}, k={k}")
    m = (n - 1) // 2
    return [*stable(p, m, k), *higher_types(p, m, k), *first_type(p, m, k)]


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("p", type=int)
    ap.add_argument("first", type=int)
    ap.add_argument("last", type=int)
    args = ap.parse_args()
    for k in range(args.first, args.last + 1):
        for n in range(3, min(k + 2, 35) + 1, 2):
            if found := summands(args.p, n, k):
                orders = " + ".join(f"Z/{q}" for _, q in found)
                print(n, k, orders, ", ".join(g for g, _ in found))


if __name__ == "__main__":
    main()
