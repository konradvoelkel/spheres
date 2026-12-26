"""Toda brackets of the image of J at odd primes (Toda 1959, Propositions 4.16 and 4.17): the relations of the atlas, the table and
the example modulo 3 in the essay odd-primes, against the formulas and the generators of the stable stems."""

from __future__ import annotations

import re
from fractions import Fraction
from pathlib import Path
from typing import Any

import pytest
from atlas.loader import load_plain

ROOT = Path(__file__).resolve().parent.parent
ESSAY = ROOT / "web" / "content" / "essays" / "odd-primes.md"
NAME = re.compile(r"\\alpha_\{?(\d+)(?:,(\d+))?\}?('*)$")


@pytest.fixture(scope="module")
def data() -> dict[str, Any]:
    d: dict[str, Any] = load_plain(ROOT / "data" / "atlas.yaml")
    return d


@pytest.fixture(scope="module")
def stable(data: dict[str, Any]) -> dict[str, dict[str, Any]]:
    return {
        n: e
        for t in data["element_tables"]
        if t["atlas"] == "classical_stable"
        for e in t["elements"]
        for n in [e["name"], *(e.get("aliases") or [])]
    }


def alpha(name: str) -> tuple[int, int, int] | None:
    """(t, p, primes in the name) of alpha_t at p, or alpha_{t,p} for p > 3."""
    m = NAME.match(name)
    return (int(m[1]), int(m[2] or 3), len(m[3])) if m else None


def fraction_mod(f: Fraction, p: int) -> int:
    return f.numerator * pow(f.denominator, -1, p) % p


def test_names_have_the_stem_of_the_family(
    stable: dict[str, dict[str, Any]],
) -> None:
    seen = 0
    for name, e in stable.items():
        if a := alpha(name):
            assert e["source"]["k"] == 2 * a[0] * (a[1] - 1) - 1, name
            seen += 1
    assert seen > 50


def test_brackets_follow_the_formulas(
    data: dict[str, Any], stable: dict[str, dict[str, Any]]
) -> None:
    middle = outer = 0
    for r in data["relations"]:
        if not str(r["citations"][0]["locator"]).startswith(
            ("Proposition 4.16", "Proposition 4.17 ii")
        ):
            continue
        a = [alpha(x) for x in r["of"]]
        value = alpha(r["equals"])
        assert value
        if a[1] is None:  # <alpha_s, p, alpha_t> = alpha_(s+t)
            assert a[0] and a[2]
            p = a[0][1]
            assert r["of"][1] == rf"{p}\iota"
            assert value == (a[0][0] + a[2][0], p, 0)
            assert stable[r["equals"]]["order"] == p
            special = {a[0][0], a[2][0]} == {1, p * p - p - 1}
            assert (r["indeterminacy"] != "0") == special, r["id"]
            middle += 1
        else:  # <alpha_t, alpha_s, p> contains (t/r) alpha'_(rp), s + t = rp
            assert a[0] and a[1]
            t, s, p = a[0][0], a[1][0], a[0][1]
            assert (s + t) % p == 0
            assert fraction_mod(Fraction(t * p, s + t), p) == 1
            assert value == (s + t, p, 1)
            assert stable[r["equals"]]["order"] == p * p
            outer += 1
    assert (middle, outer) == (8, 1)


def test_the_fractions_satisfy_the_jacobi_identity() -> None:
    for p in (3, 5, 7, 11):
        for n in range(2, p * p):
            if n % p:
                for t in range(1, n):
                    f, g = Fraction(t, n), Fraction(n - t, n)
                    assert (fraction_mod(f, p) + fraction_mod(g, p)) % p == 1


def test_the_table_of_the_essay() -> None:
    rows = re.findall(
        r"^\| \$\\langle\\alpha_(\d),\\alpha_(\d),5\\rangle\$ \| (\d+) \| \$\\frac(\d)(\d)\$ \| \$(\d?)\\alpha_(\d)\$ \|$",
        ESSAY.read_text(),
        re.M,
    )
    assert {(int(r[0]), int(r[1])) for r in rows} == {
        (t, n - t) for n in (2, 3, 4) for t in range(1, n)
    }
    for t, s, stem, a, b, c, n in (
        map(int, (*r[:5], r[5] or 1, r[6])) for r in rows
    ):
        assert n == s + t and stem == 8 * n - 1
        assert Fraction(a, b) == Fraction(t, n)
        assert c == fraction_mod(Fraction(t, n), 5)


def test_the_example_modulo_3(stable: dict[str, dict[str, Any]]) -> None:
    """x, y over beta_1 and z over beta_2 multiply into the stem of alpha_1 beta_1^2 beta_2, which is not zero modulo 3."""

    def k(n: str) -> int:
        stem: int = stable[n]["source"]["k"]
        return stem

    e = stable[r"\alpha_1\beta_1^2\beta_2"]
    assert 2 * (k(r"\beta_1") + 1) + k(r"\beta_2") + 1 == k(e["name"]) == 49
    assert e["basis"] and e["order"] == 3
