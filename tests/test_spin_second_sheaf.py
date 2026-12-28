"""The second unstable sheaf of Spin_n: constants from the cells, against π_i(SO(n)).

`research/motivic-groups-spin-second.md`. The first part computes the constants of finite order from generators and
relations, whose coefficients are binomial coefficients; the second evaluates the entries of the atlas over an
algebraically closed field. Both are compared with the groups of SO(n), which come from other sources.
"""

import re
import sys
from math import comb, prod
from pathlib import Path
from typing import Any

import pytest
from atlas.loader import load_plain

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "scripts"))
from odd_prime_rule import witt_rank

DATA = load_plain(
    Path(__file__).resolve().parent.parent / "data" / "atlas.yaml"
)


def torsion(plain: str) -> list[int]:
    """The prime power orders of the finite cyclic summands."""
    out: list[int] = []
    for part in plain.replace(" ", "").split("+"):
        if m := re.fullmatch(r"\(?Z/(\d+)\)?(?:\^(\d+))?", part):
            q, n = int(m[1]), 1
            for p in (2, 3, 5, 7):
                n = 1
                while q % p == 0:
                    q, n = q // p, n * p
                if n > 1:
                    out += [n] * int(m[2] or 1)
    return sorted(out)


SO: dict[tuple[int, int], list[int]] = {}
for table in DATA["tables"]:
    if table["atlas"] == "classical_so" and table["base"]["id"] == "integral":
        text = table["statement"].lower()
        if "odd components, not" in text or "2-primary components, not" in text:
            continue
        for cell in table["cells"]:
            SO[cell["target"]["n"], cell["source"]["i"]] = torsion(
                cell["value"]["plain"]
            )


def cyclic(relations: list[list[int]]) -> list[int]:
    """Prime power orders of Z^n modulo the relations (Smith normal form)."""
    a, out = [r[:] for r in relations], []
    n = len(a[0])
    for t in range(n):
        while True:
            nonzero = [
                (abs(a[i][j]), i, j)
                for i in range(t, len(a))
                for j in range(t, n)
                if a[i][j]
            ]
            assert nonzero, "not finite"
            _, i, j = min(nonzero)
            a[t], a[i] = a[i], a[t]
            for r in a:
                r[t], r[j] = r[j], r[t]
            for i in range(t + 1, len(a)):
                f = a[i][t] // a[t][t]
                a[i] = [x - f * y for x, y in zip(a[i], a[t], strict=True)]
            for j in range(t + 1, n):
                f = a[t][j] // a[t][t]
                for r in a:
                    r[j] -= f * r[t]
            if not any(a[i][t] for i in range(t + 1, len(a))) and not any(
                a[t][j] for j in range(t + 1, n)
            ):
                break
        out.append(abs(a[t][t]))
    return torsion(" + ".join(f"Z/{x}" for x in out))


def even_rank_weight_m_plus_2(m: int, stable: bool = True) -> list[int]:
    """Constants of π_m(Spin_2m) in weight m+2: ν on the cell 2m, ηη_top on 2m+1, ζ on 2m+3."""
    e = comb(2 * m, 4) % 2
    if m % 2:
        rel = [[24, 0, 0], [12, 0, 0], [0, 1, 0], [0, 0, 1]]
    else:
        rel = [[24, 0, 0], [0, 2, 0], [-2 * e, -1, 4]]
        if m == 6 and stable:
            rel.append([12, 0, 0])
    got = cyclic(rel)
    return sorted(got + [2] * (m % 4 == 3))


@pytest.mark.parametrize("m", range(5, 13))
def test_weight_m_plus_2_from_the_cells(m: int) -> None:
    key = (2 * m, 2 * m + 2)
    if key not in SO:
        pytest.skip("not in the atlas")
    assert even_rank_weight_m_plus_2(m) == SO[key]


def test_so_20_is_no_input_and_so_12_is_the_exception() -> None:
    assert SO[20, 22] == even_rank_weight_m_plus_2(10) == [3, 4, 16]
    assert (
        SO[12, 14] != even_rank_weight_m_plus_2(6, stable=False) == [3, 4, 16]
    )


def at(text: str, m: int, b: int) -> str:
    return re.sub(
        r"@\{([^}]*)\}", lambda x: str(eval(x[1], {"m": m, "b": b})), text
    )


def constants(plain: str) -> tuple[int, bool]:
    """Order of the constants of finite order of a value over Q̄, and whether it has a summand Z."""
    order, free = 1, False
    for t in re.split(r" [.+] ", plain.replace("(", "").replace(")", "")):
        if m := re.fullmatch(r"Z/(\d+)", t):
            order *= int(m[1])
        elif t in ("Z", "GW"):
            free = True
        elif t == "W":
            order *= 2
        elif m := re.fullmatch(r"GW\^(-?\d+)_(\d+)", t):
            assert int(m[2]) > 0
            order *= 2 if (int(m[2]) - 2 * int(m[1])) % 8 in (1, 2) else 1
        else:
            assert re.fullmatch(
                r"K\^M_[1-9]\d*/\d+|I\^[1-9]\d*|Hsh\^\{\d+,\d+\}|0", t
            ), t
    return order, free


ITEMS: list[dict[str, Any]] = [
    e for e in DATA["families"] if e["id"].startswith("mspin_second_unstable")
]


def test_the_entries_against_so_n() -> None:
    """a = i + b >= 2b - 3: the range in which constants of finite order are compared."""
    seen = set()
    for item in ITEMS:
        for m in range(5, 13):
            for b in range(m - 1, m + 9):
                env = {"m": m, "b": b}
                if not eval(item["where"], {}, env):
                    continue
                if "b" not in item["params"]:
                    b = eval(str(item["source"]["b"]), {}, env)
                    env["b"] = b
                n = eval(str(item["target"]["n"]), {}, env)
                i = eval(str(item["source"]["a"]), {}, env)
                if (n, i) not in SO or i < 2 * b - 3:
                    continue
                order, _ = constants(at(item["value"]["plain"], m, b))
                assert order == prod(SO[n, i]), (item["id"], m, b)
                seen.add((n, b - m))
    assert len(seen) >= 30


def test_every_cell_has_one_value_or_lies_outside_the_table() -> None:
    for m in range(5, 40):
        for b in range(m + 8):
            for odd in (0, 1):
                hits = [
                    e["id"]
                    for e in ITEMS
                    if ("- 1" in str(e["target"]["n"])) == bool(odd)
                    and eval(e["where"], {}, {"m": m, "b": b})
                    and (
                        "b" in e["params"]
                        or eval(str(e["source"]["b"]), {}, {"m": m}) == b
                    )
                ]
                left_out = (
                    m == 5 or (m % 4 == 1 and b < m + 2)
                    if odd
                    else m % 4 == 2 and m >= 10 and b < m + 3
                )
                assert len(hits) == (not left_out), (m, b, odd, hits)


def test_what_sq4_sees() -> None:
    """Parities of the multiples of ν in §2 of the note."""
    for m in range(5, 60):
        assert comb(2 * m - 1, 4) % 2 == (m % 4 in (0, 3))
        assert comb(2 * m + 1, 4) % 2 == (m % 4 in (2, 3))
        assert m % 2 or comb(2 * m, 4) % 2 == (m % 4 == 2)


def test_the_witt_summands_against_the_real_points() -> None:
    """In high weights only copies of W are left. Topology predicts their number over the real numbers; under our
    hypothesis on the field it is no theorem that the numbers agree, but they do."""
    seen = 0
    for item in ITEMS:
        if item["id"].endswith("_high"):
            for m in range(5, 9):
                if eval(item["where"], {}, {"m": m, "b": 99}):
                    n = eval(str(item["target"]["n"]), {}, {"m": m})
                    i = m if n == 2 * m else m - 1
                    copies = item["value"]["plain"].count("W")
                    assert copies == witt_rank("motivic_spin", n, i), (n, i)
                    seen += 1
    assert seen == 7
