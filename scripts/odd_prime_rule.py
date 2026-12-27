"""The homotopy sheaves of the split groups away from small primes, read off from the degrees of the group.

Theorem R of `research/motivic-groups-odd-primes.md` §1, evaluated: the output is the content of the tables
`*_away_from_*` of the motivic groups and of S^{3,2} in `data/atlas.yaml` (`tests/test_odd_prime_rule.py`). The groups are
split, simple (or Spin_4) and simply connected. Values hold away from 6 for i <= 7, for E_8 away from 30 and i <= 9, and with
`primes=(3, 5, 7)` away from 2 for i <= 3 (SL_n, Sp_2n, Spin_n, G_2).

Usage: uv run python scripts/odd_prime_rule.py     print the values for the groups in the atlas's windows
"""

from __future__ import annotations

EXCEPTIONAL_DEGREES = {
    2: [2, 6],
    4: [2, 6, 8, 12],
    6: [2, 5, 6, 8, 9, 12],
    7: [2, 6, 8, 10, 12, 14, 18],
    8: [2, 8, 12, 14, 18, 20, 24, 30],
}
# the degrees i with an infinite cyclic summand in pi_i fib(K -> U^{hC_2}), for the split real forms
EXCEPTIONAL_WITT = {
    2: [3, 10],
    4: [3, 7, 14, 22],
    6: [7, 22],
    7: [5, 7, 9, 13, 18, 22, 26, 34],
    8: [7, 11, 15, 19, 34, 38, 46, 58],
}

Layer = tuple[str, str]  # plain, LaTeX


def degrees(atlas: str, n: int) -> tuple[list[int], int | None]:
    """The ordinary degrees, and the degree of the Pfaffian (Spin_{2m} only)."""
    if atlas == "motivic_sl":
        return list(range(2, n + 1)), None
    if atlas == "motivic_sp":
        return list(range(2, n + 1, 2)), None
    if atlas == "motivic_exceptional":
        return EXCEPTIONAL_DEGREES[n], None
    if n % 2:
        return list(range(2, n, 2)), None
    return list(range(2, n - 1, 2)), n // 2


def _spin_rational(n: int) -> tuple[set[int], int | None]:
    """pi_*(Spin(n)) tensor Q: the Pontryagin classes j (in degree 4j-1) and the degree of the Euler class."""
    if n % 2:
        return set(range(1, (n - 1) // 2 + 1)), None
    return set(range(1, n // 2)), n - 1


def witt_rank(atlas: str, n: int, i: int) -> int:
    """The number of copies of W: the rank of pi_i fib(K -> U^{hC_2}). Its torsion at p >= 5 starts above i = 7."""
    if atlas == "motivic_sl":
        if n % 2:
            return 0
        return (
            int(n == 2 and i == 1)
            + int(n > 2 and i == n - 1)
            + int(i == 2 * n - 2)
        )
    if atlas == "motivic_sp":
        m = n // 2
        odd = sum(i == 2 * j - 1 for j in range(1, m + 1, 2))
        return odd + sum(i == 4 * j - 2 for j in range(1, m + 1) if 2 * j > m)
    if atlas == "motivic_exceptional":
        return EXCEPTIONAL_WITT[n].count(i)
    if n % 2:  # Spin(m) x Spin(m+1) -> Spin(2m+1)
        first, second, ambient = n // 2, n // 2 + 1, n
    elif n % 4 == 0:  # complex conjugation is inner
        first, second, ambient = n // 2, n // 2, n
    else:  # it is the outer automorphism
        first, second, ambient = n // 2, n // 2, n - 1
    p1, e1 = _spin_rational(first)
    p2, e2 = _spin_rational(second)
    pu, eu = _spin_rational(ambient)
    kernel = (
        sum(i == 4 * j - 1 for j in p1) + int(e1 == i) + int(e2 == i)
    )  # the Euler classes die in U
    cokernel = sum(i + 1 == 4 * j - 1 for j in pu - p2) + int(
        eu is not None and eu == i + 1
    )
    return kernel + cokernel


def sphere_witt_rank(p: int, q: int, i: int) -> int:
    """The number of copies of W in pi_i(S^{p,q})_{-b}, b >= 1, away from 2, for p - q >= 2 and q >= 1.

    It is the rank of pi_i fib(S^{p-q} -> (S^p)^{hC_2}), where C_2 acts on S^p with degree (-1)^q; the map is null.
    """
    if p - q < 2 or q < 1:
        raise ValueError(f"S^({p},{q}) is not covered")
    real, complex_ = p - q, p
    rank = int(i == real) + int(real % 2 == 0 and i == 2 * real - 1)
    if q % 2 == 0:
        rank += int(i + 1 == complex_)
    if complex_ % 2 == 0:  # the square of the class of S^p is invariant
        rank += int(i + 1 == 2 * complex_ - 1)
    return rank


def integral_layer(s: int, w: int) -> Layer | None:
    """The sheaf H^{s,w} of motivic cohomology, None if it is 0."""
    if w < 0 or s > w or (w == 0 and s != 0) or (w == 1 and s != 1):
        return None
    if w == 0:
        return "Z", r"\mathbb{Z}"
    if s == w:
        return f"K^M_{w}", rf"\KM_{{{w}}}"
    if (s, w) == (1, 2):
        return "K^ind_3", r"\mathbf{K}^{\mathrm{ind}}_{3}"
    return f"Hsh^{{{s},{w}}}", rf"\mathbf{{H}}^{{{s},{w}}}"


def torsion_layer(s: int, w: int, p: int) -> Layer | None:
    """The sheaf H^{s,w} with coefficients Z/p, None if it is 0."""
    if s < 0 or s > w:
        return None
    if s == w:
        return (
            (f"Z/{p}", rf"\mathbb{{Z}}/{p}")
            if w == 0
            else (f"K^M_{w}/{p}", rf"\KM_{{{w}}}/{p}")
        )
    return (
        f"Hsh_{p}^{{{s},{w}}}",
        rf"\mathbf{{H}}^{{{s},{w}}}_{{\mathbb{{Z}}/{p}}}",
    )


def layers(
    atlas: str, n: int, i: int, b: int, primes: tuple[int, ...] | None = None
) -> list[Layer]:
    """The layers of the part of pi_i(G)_{-b} on which -1 acts trivially, from the bottom."""
    primes = primes or (
        (7,) if (atlas, n) == ("motivic_exceptional", 8) else (5, 7)
    )
    q = primes[0]  # the smallest prime that is not inverted
    if i > 2 * q - 3:
        raise ValueError(f"i = {i} is outside the range at p = {q}")
    ordinary, pfaffian = degrees(atlas, n)
    all_degrees = [(d, False) for d in ordinary] + (
        [(pfaffian, True)] if pfaffian else []
    )
    found: list[tuple[float, Layer | None]] = []
    for p in primes:
        for d, is_pfaffian in all_degrees:
            e = d + p - 1
            if d <= i + 3 - p and (is_pfaffian or e not in ordinary):
                found.append((e, torsion_layer(2 * e - 2 - i - b, e - b, p)))
    if (
        i == 2 * q - 3 and q + 1 not in ordinary and pfaffian != q + 1
    ):  # the class alpha_1^2, one degree further
        copies = 2 if (atlas, n) == ("motivic_spin", 4) else 1
        found += [(2 * q, torsion_layer(2 * q - b, 2 * q - b, q))] * copies
    found += [
        (d - 0.5, integral_layer(2 * d - 1 - i - b, d - b))
        for d, _ in all_degrees
    ]
    return [
        layer
        for _, layer in sorted(found, key=lambda t: -t[0])
        if layer is not None
    ]


def value(
    atlas: str,
    n: int,
    i: int,
    b: int,
    witt: bool = True,
    primes: tuple[int, ...] | None = None,
) -> Layer:
    """pi_i(G)_{-b} away from the inverted primes; `witt=False` in positive characteristic."""
    parts = layers(atlas, n, i, b, primes)
    plain = " . ".join(x[0] for x in parts)
    latex = r"\mathbin{.}".join(x[1] for x in parts)
    copies = witt_rank(atlas, n, i) if witt and b >= 1 else 0
    if not copies:
        return (plain, latex) if parts else ("0", "0")
    w = " + ".join(["W"] * copies), r"\oplus".join([r"\W"] * copies)
    if not parts:
        return w
    if len(parts) > 1:
        latex = f"({latex})"
    return f"{w[0]} + {plain}", rf"{w[1]}\oplus {latex}"


def main() -> None:
    windows = (
        ("motivic_sl", range(2, 7), 7),
        ("motivic_sp", (2, 4, 6), 7),
        ("motivic_exceptional", (2, 4, 6, 7, 8), 4),
        ("motivic_spin", range(3, 14), 7),
    )
    for atlas, sizes, top in windows:
        for n in sizes:
            for i in range(1, top + 1):
                row = " | ".join(value(atlas, n, i, b)[0] for b in range(1, 9))
                print(f"{atlas} n={n} i={i}: {row}")


if __name__ == "__main__":
    main()
