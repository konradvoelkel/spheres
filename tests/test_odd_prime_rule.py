"""The tables of the split groups away from small primes are the output of `scripts/odd_prime_rule.py`."""

from __future__ import annotations

import re
import sys
from math import gcd

import pytest
import yaml
from conftest import ROOT

sys.path.insert(0, str(ROOT / "scripts"))
from odd_prime_rule import value

TABLES = {
    t["id"]: t
    for t in yaml.load(
        (ROOT / "data" / "atlas.yaml").read_text(encoding="utf-8"),
        Loader=yaml.CSafeLoader,
    )["tables"]
    if re.search(r"_away_from_\d+_char(0|_p)$", t["id"])
}


def bare(plain: str) -> str:
    return re.sub(r"[()\s]", "", plain)


def test_the_tables_exist() -> None:
    assert len(TABLES) >= 12


@pytest.mark.parametrize("tid", sorted(TABLES))
def test_table_is_the_output_of_the_rule(tid: str) -> None:
    table = TABLES[tid]
    inverted = table["localization"]["at"]
    primes = tuple(p for p in (3, 5, 7) if p not in inverted)
    for cell in table["cells"]:
        a, b = cell["source"]["a"], cell["source"]["b"]
        sphere = table["atlas"] == "motivic_unstable"  # S^{3,2} is SL_2
        atlas, n = (
            ("motivic_sl", 2)
            if sphere
            else (table["atlas"], cell["target"]["n"])
        )
        want = value(
            atlas,
            n,
            a - b,
            b,
            witt=not tid.endswith("char_p"),
            primes=primes,
        )
        assert bare(cell["value"]["plain"]) == bare(want[0]), (tid, cell)


def _order_of_nu(n: int, q: int, p: int, e: int = 12) -> int:
    """The order of the class of nu in Hom(A*, Z)/(q^(n+3) - psi^q), localized at p; A* has the basis x^n, x^(n+1), x^(n+2)
    and psi^q(x^j) = q((1+x)^q - 1)^j (research/motivic-groups-proofs.md §6, step 5)."""
    m = p**e

    def val(x: int) -> int:
        k = 0
        while k < e and x % p ** (k + 1) == 0:
            k += 1
        return k

    base = [q, q * (q - 1) // 2, q * (q - 1) * (q - 2) // 6]
    psi = []
    for i in range(3):
        c = [1, 0, 0]
        for _ in range(n + i):
            c = [
                sum(c[s] * base[k - s] for s in range(k + 1)) for k in range(3)
            ]
        psi.append([q * c[k - i] if k >= i else 0 for k in range(3)])
    lam = q ** (n + 3)
    rows = [
        [(lam * (i == k) - psi[i][k]) % m for i in range(3)] for k in range(3)
    ]
    rows += [[m * (i == j) for i in range(3)] for j in range(3)]
    part = p ** val(12)
    nu = (q * q - 1) // part * pow(12 // part, -1, m) * q ** (n + 1) % m
    basis = []
    for col in (1, 2, 0):
        rows = [r for r in rows if any(x % m for x in r)]
        live = [r for r in rows if r[col] % m]
        if not live:
            continue
        pivot = min(live, key=lambda r: val(r[col] % m))
        v = val(pivot[col] % m)
        inverse = pow(pivot[col] % m // p**v, -1, m)
        pivot = [x * inverse % m for x in pivot]
        rows = [
            [
                (x - r[col] % m // p**v * y) % m
                for x, y in zip(r, pivot, strict=True)
            ]
            for r in rows
        ]
        rows.append([x * p ** (e - v) % m for x in pivot])
        basis.append((col, v, pivot))

    def in_lattice(w: list[int]) -> bool:
        for col, v, pivot in basis:
            if w[col] % p**v:
                return False
            f = w[col] // p**v
            w = [(x - f * y) % m for x, y in zip(w, pivot, strict=True)]
        return not any(w)

    k = 0
    while not in_lattice([nu * p**k % m, 0, 0]):
        k += 1
    return int(p**k)


def test_order_of_nu_is_the_denominator() -> None:
    """The step of the proof that the class e is trivial: at 3 the order is that of (24,n) or (24,n+3)/2, at 2 also,
    except for 8 | n, where the proof uses the symplectic group."""
    for n in range(3, 60):
        c = gcd(24, n) if n % 2 == 0 else gcd(24, n + 3) // 2
        assert _order_of_nu(n, 2, 3) == gcd(3, c)
        assert _order_of_nu(n, 3, 2) == (4 if n % 8 == 0 else gcd(8, c))
