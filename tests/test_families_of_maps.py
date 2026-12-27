"""The essay on families of maps: its table of Whitehead products from the EHP count, and Golasiński and Mukai's table."""

import re
from math import gcd, prod
from pathlib import Path

from atlas.kinds import cell_key
from conftest import real_atlas, real_table
from test_classical_spectra import group, part

ESSAYS = Path(__file__).parents[1] / "web/content/essays"
ATLAS, TABLE = real_atlas(), real_table()
STEMS = 32

# 2-primary orders of G_{n+k}(S^n), k = 1, ..., 13, as printed on pp. 34 and 35 (0: an infinite group)
PRINTED = {
    9: "1 1 4 1 1 1 8 2 8 8 16 1 2",
    10: "1 2 2 1 1 1 1 2 0 8 2 4 2",
    11: "2 2 4 1 1 2 16 4 8 4 8 2 4",
    12: "1 1 2 1 1 2 1 1 2 1 0 4 4",
    13: "1 1 8 1 1 2 8 1 4 1 8 2 2",
    14: "1 2 2 1 1 1 1 2 4 2 2 1 0",
    15: "2 2 8 1 1 2 16 4 8 2 8 1 1",
    16: "1 1 1 1 1 1 1 1 1 1 1 1 1",
    17: "1 1 4 1 1 1 8 1 2 1 8 1 1",
    18: "1 2 2 1 1 1 1 2 4 2 2 1 1",
    19: "2 2 4 1 1 1 8 4 8 2 8 1 1",
    20: "1 1 1 1 1 2 1 1 2 1 1 1 1",
    21: "1 1 4 1 1 2 8 1 4 1 8 1 1",
    22: "1 2 2 1 1 1 1 2 4 2 2 1 1",
    23: "2 2 8 1 1 2 8 4 8 2 8 1 1",
    24: "1 1 1 1 1 1 1 1 1 1 1 1 1",
    25: "1 1 4 1 1 1 8 1 2 1 8 1 1",
    26: "1 2 2 1 1 1 1 2 4 2 2 1 1",
}


def order(n: int, k: int) -> int | None:
    """The order of the 2-primary torsion of pi_{n+k}(S^n), None where the tables end."""
    v = ATLAS.group_value(
        TABLE,
        "classical_unstable",
        cell_key({"n": n}, {"i": n + k}),
        "integral",
    )
    if v is None or v["cand"].localization:
        return None
    total = 1
    for q, m in part(group(v["plain"])[1], 2).items():
        total *= int(q) ** int(m)
    return total


def products(n: int) -> list[int]:
    """The order of [iota_n, pi_{n+k}(S^n)] at 2, k = 0, 1, ...; 0 for infinite."""
    out = [2 if n % 2 else 0]
    for k in range(1, n - 2):
        stem = order(2 * n + 1, k - 1) if k > 1 else 1
        below, above = order(n, n + k - 1), order(n + 1, n + k - 1)
        if stem is None or below is None or above is None or n + k - 1 > STEMS:
            break
        c, rest = divmod(stem * below, above * (out[-1] if k > 1 else 1))
        assert rest == 0
        out.append(c)
    return out


PRODUCTS = {n: products(n) for n in range(8, 27)}


def test_table_of_the_essay() -> None:
    text = (ESSAYS / "families-of-maps.md").read_text(encoding="utf-8")
    rows = re.findall(r"^\| (\d+) \| (.*) \|$", text, re.M)
    assert [int(n) for n, _ in rows] == list(range(8, 21))
    for n, row in rows:
        got = [x.strip().replace("∞", "0") for x in row.split("|")]
        want = [str(c) for c in PRODUCTS[int(n)][:12]]
        assert got == want + [""] * (12 - len(want))


def test_printed_table() -> None:
    compared = 0
    for n, line in PRINTED.items():
        for k, printed in enumerate(map(int, line.split()), start=1):
            if printed and k < len(PRODUCTS[n]):
                assert order(n, k) == printed * PRODUCTS[n][k]
                compared += 1
    assert compared == 178


def test_gottlieb_group_of_the_ten_sphere() -> None:
    """pi_27(S^10) -> pi_28(S^11) is injective, so every product with pi_18(S^10) is zero; the paper has order 2."""
    stem, below, above = order(21, 7), order(10, 17), order(11, 17)
    assert (stem, below, above, PRODUCTS[10][7]) == (16, 8, 8, 16)
    assert PRINTED[10].split()[7] == "2"
    assert order(10, 8) == 4


def is_two_power(m: int) -> bool:
    return m & (m - 1) == 0


def test_orders_for_eta_nu_sigma() -> None:
    for n, c in PRODUCTS.items():
        eta = 1 if n % 4 == 3 else 2
        eta2 = 1 if n % 4 in (2, 3) else 2
        if n % 8 == 7 or is_two_power(n + 3):
            nu = 1
        elif n % 2:
            nu = 2
        else:
            nu = 4 if n % 4 == 2 or n == 12 else 8
        nu2 = (
            1
            if n % 8 in (4, 5, 7) or is_two_power(n + 3) or is_two_power(n + 5)
            else 2
        )
        sigma = (1 if n % 16 == 15 or n == 11 else 2) if n % 2 else 16
        want = {1: eta, 2: eta2, 3: nu, 4: 1, 5: 1, 6: nu2}
        if n >= 9:
            want[7] = sigma
        for k, w in want.items():
            if k < len(c):
                assert c[k] == w, (n, k)


def test_gauge_groups() -> None:
    assert len({gcd(12, k) for k in range(24)}) == 6
    v = ATLAS.group_value(
        TABLE, "classical_unstable", cell_key({"n": 3}, {"i": 6}), "integral"
    )
    assert v is not None
    assert v["plain"] == "Z/12"
    text = (ESSAYS / "families-of-maps.md").read_text(encoding="utf-8")
    rows = re.findall(
        r"^\| \$\\operatorname\{(\w+)\}\((\d)\)\$ \| (\d+) \| (\d+) \|",
        text,
        re.M,
    )
    assert len(rows) == 5
    for name, n, number, divisors in rows:
        m = int(number)
        assert sum(m % d == 0 for d in range(1, m + 1)) == int(divisors)
        if name == "SU" and n != "2":
            assert m == int(n) * (int(n) ** 2 - 1)


def test_four_times_everything_desuspends() -> None:
    """Four times pi_i(S^{2n+1}) comes from pi_{i-2}(S^{2n-1}), so it is not larger."""
    for n in range(2, 10):
        for k in range(1, 20):
            v = ATLAS.group_value(
                TABLE,
                "classical_unstable",
                cell_key({"n": 2 * n + 1}, {"i": 2 * n + 1 + k}),
                "integral",
            )
            assert v is not None
            image = prod(
                max(q // 4, 1) ** m
                for q, m in part(group(v["plain"])[1], 2).items()
            )
            smaller = order(2 * n - 1, k)
            assert smaller is not None
            assert smaller % image == 0


def test_last_prime_of_a_lie_group() -> None:
    text = (ESSAYS / "exponents.md").read_text(encoding="utf-8")
    text = text[text.index("## Lie groups at odd primes") :]
    primes = [3, 5, 7, 11, 13, 17, 19, 29, 31]
    for top, last in ((11, 5), (23, 11), (35, 17), (59, 29)):
        row = re.search(rf"\$S\^\{{{top}\}}\$ \| (.*) \|", text)
        assert row
        values = dict(zip(primes, row[1].split(" | "), strict=True))
        assert top - 4 == 2 * last - 3
        assert values[last] == str((top - 1) // 2 + 1)
        assert all(values[p] == str((top - 1) // 2) for p in primes if p > last)
