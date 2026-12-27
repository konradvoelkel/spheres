"""The v_1-periodic homotopy groups of odd spheres and of SU(n), after Donald Davis, against the tables of the atlas."""

import csv
import gzip
import re
from collections import Counter, defaultdict
from functools import cache
from math import comb, factorial
from pathlib import Path

from atlas.candidates import Table
from atlas.kinds import cell_key
from atlas.model import Atlas
from conftest import real_atlas, real_table
from test_classical_spectra import group, part

ESSAY = (
    Path(__file__).parents[1] / "web/content/essays/the-part-that-repeats.md"
)


def nu(p: int, m: int) -> int:
    k = 0
    while m % p == 0:
        m, k = m // p, k + 1
    return k


def at_two(n: int, i: int) -> list[int]:
    """Orders of the cyclic summands of v_1^{-1} pi_{2n+1+i}(S^{2n+1}; 2) (Handbook, Theorem 4.2, pp. 22-23)."""
    r, j = i % 8, (i + 2) // 8
    if n % 4 in (1, 2):
        rows = {0: [2], 1: [2, 2], 2: [2, min(8, 2 ** (n + 1))], 4: [2, 2]}
        rows |= {3: rows[2], 5: [2]}
        return (
            rows[r]
            if r < 6
            else [q for q in [2 ** min(n - 1, nu(2, j) + 4)] if q > 1]
        )
    if r < 6:
        return [[2, 2, 2], [2, 2, 2], [2, 8], [8], [], []][r]
    return [2] * (r == 7) + [2 ** min(n, nu(2, j) + 4)]


@cache
def real() -> tuple[Atlas, Table]:
    """One copy for this module: real_atlas() and real_table() copy everything at each call."""
    return real_atlas(), real_table()


@cache
def value(
    atlas: str, n: int, i: int, p: int
) -> tuple[tuple[int, int], ...] | None:
    """The p-part of pi_i as sorted (order, multiplicity), None if the table does not have it."""
    try:
        data, table = real()
        v = data.group_value(
            table, atlas, cell_key({"n": n}, {"i": i}), "integral"
        )
    except KeyError:
        return None
    if v is None or (v["cand"].localization or {"at": p}).get("at") != p:
        return None
    try:
        return tuple(sorted(part(group(v["plain"])[1], p).items()))
    except AssertionError:
        return None


def summand(small: list[int], big: tuple[tuple[int, int], ...]) -> bool:
    return not Counter(small) - Counter(dict(big))


def test_odd_primes() -> None:
    fails, seen = [], 0
    for p in (3, 5, 7):
        q = 2 * p - 2
        for n in range(1, 17):
            for a in range(1, 14):
                for d in (1, 2):
                    v = value(
                        "classical_unstable",
                        2 * n + 1,
                        2 * n + 1 + q * a - d,
                        p,
                    )
                    if v is None:
                        continue
                    seen += 1
                    e = min(n, nu(p, a) + 1)
                    e = e if d == 1 else max(0, min(e, a - n))
                    if e and p**e not in dict(v):
                        fails.append((p, 2 * n + 1, q * a - d, v))
    assert seen > 550  # the essay says so; the table grows
    assert fails == [(3, 5, 10, ((9, 1),)), (5, 9, 38, ((25, 1),))]


def test_the_prime_two() -> None:
    """From which stem on the periodic group is a summand, as in the table of the essay."""
    text = ESSAY.read_text(encoding="utf-8")
    row = re.search(
        r"^\| the periodic part is there from stem \| (.*) \|$", text, re.M
    )
    assert row
    printed = [int(x) for x in row[1].split(" | ")]
    starts, whole = [], []
    for n in range(1, len(printed) + 1):
        bad, same = [0], 0
        for i in range(1, 32):
            v = value("classical_unstable", 2 * n + 1, 2 * n + 1 + i, 2)
            assert v is not None
            if not summand(at_two(n, i), v):
                bad.append(i)
            same += i > 4 and tuple(sorted(Counter(at_two(n, i)).items())) == v
        starts.append(max(bad) + 1)
        whole.append(same)
    assert starts == printed
    assert whole[0] == 11


def exponent(p: int, n: int, k: int) -> int:
    """min over j >= n of the exponent of p in j! S(k, j), after Davis's Theorem 1.3; j! bounds the search."""
    best, m, mod = 60, n, p**60
    while m <= k and nu(p, factorial(m)) < best:
        s = sum(
            (-1) ** (m - j) * comb(m, j) * pow(j, k, mod) for j in range(m + 1)
        )
        if s % mod:
            best = min(best, nu(p, s % mod))
        m += 1
    return best


def test_special_unitary_groups() -> None:
    seen, more = 0, []
    for p in (3, 5, 7):
        for n in range(2, 13):
            assert exponent(p, n, n) == nu(p, factorial(n))
            for k in range(n, 20):
                v = value("classical_su", n, 2 * k, p)
                if v is not None:
                    seen += 1
                    e = exponent(p, n, k)
                    assert e == 0 or p**e in dict(v), (p, n, k)
                    if v and not e:
                        more.append((p, n, k))
    assert seen > 200
    assert more[:2] == [(3, 2, 8), (3, 2, 10)]
    assert all(n == 2 for _, n, _ in more)


def test_exponents_of_su() -> None:
    """The first degree with an element of the order of Davis and Sun, at the prime 3; and their Theorem 1.4 (ii)."""
    text = ESSAY.read_text(encoding="utf-8")
    row = re.search(r"^\| first even degree \| (.*) \|$", text, re.M)
    assert row
    for n, degree in enumerate(map(int, row[1].split(" | ")), start=2):
        goal = n - 1 + nu(3, factorial(n // 3))
        assert (
            next(k for k in range(n, 999) if exponent(3, n, k) >= goal) * 2
            == degree
        )
    for p in (3, 5, 7):
        for n in range(2, 14):
            goal = n - 1 + nu(p, factorial(n // p))
            assert exponent(p, n, (p - 1) * p ** (n + 1) + n - 1) >= goal


@cache
def ext() -> dict[tuple[int, int], dict[int, dict[int, frozenset[int]]]]:
    """Classical Ext from the large table: (stem, s) -> class -> i -> h_i times the class, for tau = 1."""
    path = Path(__file__).parents[1] / "data/ext/motivic-c-large.csv.gz"
    with gzip.open(path, "rt") as lines:
        rows = list(csv.DictReader(lines))
    free = {
        (int(r["stem"]), int(r["filtration"]), int(r["index"]))
        for r in rows
        if r["tau_torsion"] == ""
    }
    out: dict[tuple[int, int], dict[int, dict[int, frozenset[int]]]] = (
        defaultdict(dict)
    )
    for r in rows:
        stem, s, index = int(r["stem"]), int(r["filtration"]), int(r["index"])
        if (stem, s, index) in free:
            products = {}
            for i in range(9):
                if r[f"h{i}"] == "?":  # beyond the range of the table
                    continue
                found: set[int] = set()
                for term in filter(None, r[f"h{i}"].split("+")):
                    j = int(term.split("*")[-1])
                    if (stem + 2**i - 1, s + 1, j) in free:
                        found ^= {j}
                products[i] = frozenset(found)
            out[stem, s][index] = products
    return out


def injective(images: list[frozenset[int]]) -> bool:
    pivots: dict[int, int] = {}
    for image in images:
        x = sum(1 << j for j in image)
        while x and x.bit_length() in pivots:
            x ^= pivots[x.bit_length()]
        if not x:
            return False
        pivots[x.bit_length()] = x
    return True


def test_products_with_h() -> None:
    """Davis 1981, Conjecture 1.1: h_i kills nothing in the stems 1 to 2^{i-1} - 2; in the next stem it does."""
    for i in range(3, 8):
        bound = 2 ** (i - 1) - 1
        first = min(
            stem
            for (stem, s), classes in ext().items()
            if stem > 0
            and stem + s + 2**i <= 269
            and not injective([c[i] for c in classes.values()])
        )
        assert first == bound


def test_immersions_of_projective_spaces() -> None:
    text = (
        Path(__file__).parents[1] / "web/content/essays/vector-bundles.md"
    ).read_text(encoding="utf-8")
    section = text.split("## How much room a projective space needs")[1].split(
        "\n## "
    )[0]
    ns = " | ".join(re.findall(r"^\| \$n\$ \| (.*) \|$", section, re.M)).split(
        " | "
    )
    ms = " | ".join(re.findall(r"^\| \$m\$ \| (.*) \|$", section, re.M)).split(
        " | "
    )
    table = {}
    for left, right in zip(ns, ms, strict=True):
        ends = [int(x) for x in re.findall(r"\d+", left)]
        bounds = [int(x) for x in re.findall(r"\d+", right)]
        for k in range(ends[0], ends[-1] + 1):
            table[k] = (bounds[0], bounds[-1])
    assert sorted(table) == list(range(2, 33))
    for n, (low, high) in table.items():
        if n > 7:
            assert low >= 2 ** n.bit_length() - 1
        assert n < low <= high <= 2 * n - 1
        assert n == 2 or (low >= table[n - 1][0] and high >= table[n - 1][1])


def test_largest_orders_at_two() -> None:
    """The last row of the table in the essay on exponents is attained up to stem 31, and not exceeded."""
    text = (
        Path(__file__).parents[1] / "web/content/essays/exponents.md"
    ).read_text(encoding="utf-8")
    row = re.search(r"^\| conjectured, and attained \| (.*) \|$", text, re.M)
    assert row
    for n, order in enumerate(map(int, row[1].split(" | ")), start=1):
        if n < 7:
            top = 0
            for i in range(1, 32):
                v = value("classical_unstable", 2 * n + 1, 2 * n + 1 + i, 2)
                top = max([top, *dict(v or ())])
            assert top == order
        if n >= 3:
            assert order == max(
                max(at_two(n, i), default=0) for i in range(6, 8 * 2**n, 8)
            )
