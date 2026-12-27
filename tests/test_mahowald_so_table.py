"""The groups of SO(n) beyond degree 29 against rows 0 to 14 of Mahowald's Table 4.1 (Memoirs AMS 72, 1967, p. 6): the
2-primary part of pi_{n+k}(P_n), n modulo 16. The same rows are compared with the groups of SO(n) up to degree 29, which
come from other sources."""

from __future__ import annotations

import re
from collections import Counter

from conftest import real_plain

# "8.2^2" is Z/8 + (Z/2)^2, "oo" is Z, "?" an entry with one of the letters A, B; the columns are n = 1, ..., 16 mod 16
ROWS = [
    "2 oo 2 oo 2 oo 2 oo 2 oo 2 oo 2 oo 2 oo",
    "2 4 0 2^2 2 4 0 2^2 2 4 0 2^2 2 4 0 2^2",
    "8 0 2 2^2 8 0 2 2^2 8 0 2 2^2 8 0 2 2^2",
    "2 4 2^2 4.16 2 4 2 8^2 2 4 2^2 16.4 2 4 2 8^2",
    "0 2 16 2 0 0 8 2 0 2 16 2 0 0 8 2",
    "2 16 2 0 0 8 2 0 2 16 2 0 0 8 2 0",
    "16.2 2^2 2 0 8 4 0 2^2 16.2 2^2 2 0 8 4 0 2^2",
    "2^3 2.16 2 16.4 2^2 16 2^2 32.8.2 2^3 2.16 2 16.4 2^2 16 2 16^2.2",
    "2^4 4 8 2^4 2^3 ? 2.32 2^5 2^4 4 8 2^4 2^3 4 16.2 2^5",
    "8.2 8 2^2 2^5 ? ? 2^3 2^7 2.8 8 2^2 2^5 4.2 16.2 2^3 2^7",
    "8 0 2^2 ? ? 2 2^4 8.2^2 8 0 2^2 2^3 16 2 2^4 8.2^2",
    "0 8 ? ? 2 8.2^2 2.8 8^2 0 8 2^2 16.8 2 8.2^2 2.8 8^2",
    "0 ? ? 2 2^2 8 8 0 0 2 16 2 2^2 8 8 0",
    "? ? 2 2^2 8 8 0 0 2 16 2 2^2 8 8 0 0",
    "? 2^2 4.2^2 8.2^2 8.2^2 2^2 2 2^3 16.2 2^3 4.2 2^2.8 8.2^2 2^2 0 ?",
]
STABLE = {
    0: [2],
    1: [2],
    3: [0],
    7: [0],
}  # pi_q(SO) by q modulo 8; 0 stands for Z
ODD_STEMS = {
    3: [3],
    7: [3, 5],
    10: [3],
    11: [9, 7],
    13: [3],
}  # the odd part of the stable stem k <= 14


def entry(n: int, k: int) -> list[int] | None:
    e = ROWS[k].split()[(n - 1) % 16]
    if e == "?":
        return None
    if e == "oo":
        return [0]
    out: list[int] = []
    for t in [] if e == "0" else e.split("."):
        a, _, m = t.partition("^")
        out += [int(a)] * int(m or 1)
    return out


def group(n: int, q: int) -> Counter[int] | None:
    """pi_q(SO(n)) for n >= 13 and q < 2(n-1), 0 <= q + 1 - n <= 14, as prime powers."""
    assert n >= 13 and q < 2 * (n - 1)
    two = entry(n, q + 1 - n)
    if two is None:
        return None
    return Counter(
        STABLE.get(q % 8, [])
        + two
        + (ODD_STEMS.get(q + 1 - n, []) if n % 2 == 0 else [])
    )


def parsed(plain: str) -> Counter[int]:
    out: Counter[int] = Counter()
    for term in [] if plain == "0" else plain.split(" + "):
        m = re.fullmatch(r"\(?Z(?:/(\d+))?\)?(?:\^(\d+))?", term)
        assert m, plain
        n, p, parts = int(m[1] or 0), 2, [] if m[1] else [0]
        while n > 1:
            f = 1
            while n % p == 0:
                n, f = n // p, f * p
            parts += [f] if f > 1 else []
            p += 1
        for x in parts:
            out[x] += int(m[2] or 1)
    return out


def test_rows() -> None:
    assert [len(r.split()) for r in ROWS] == [16] * 15


# where the atlas does not follow the table (erratum `mahowald_1967_table_4_1_extensions`)
CORRECTED = {(18, 31): Counter({0: 1, 2: 3})}


def test_the_new_cells() -> None:
    cells = next(
        t
        for t in real_plain()["tables"]
        if t["id"] == "mahowald_1967_so_metastable"
    )["cells"]
    for c in cells:
        n, q = c["target"]["n"], c["source"]["i"]
        expected = CORRECTED.get((n, q), group(n, q))
        assert parsed(c["value"]["plain"]) == expected, (n, q)
    want = {
        (n, q)
        for q in range(30, 37)
        for n in range(q - 13, q + 2)
        if group(n, q) is not None
    }
    assert {(c["target"]["n"], c["source"]["i"]) for c in cells} == want


def test_the_rows_against_other_sources() -> None:
    seen = 0
    for t in real_plain()["tables"]:
        if (
            t["atlas"] != "classical_so"
            or t["id"] == "mahowald_1967_so_metastable"
        ):
            continue
        for c in t["cells"]:
            n, q = c["target"]["n"], c["source"]["i"]
            if not (
                isinstance(n, int)
                and n >= 13
                and 0 <= q + 1 - n <= 14
                and q < 2 * (n - 1)
            ):
                continue
            g = group(n, q)
            if g is None:
                continue
            plain = c["value"]["plain"]
            if t["base"]["id"] == "two_primary":
                plain = plain.replace("Z_2", "Z")
                g = Counter({a: m for a, m in g.items() if a % 2 == 0})
            assert parsed(plain) == g, (t["id"], n, q)
            seen += 1
    assert seen >= 100
