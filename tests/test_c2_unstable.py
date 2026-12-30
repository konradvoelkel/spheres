"""The unstable C_2-groups concluded from classical ones (`scripts/tables/c2_unstable.py`, `proofs/c2-unstable-splitting.md`):
the tables against the formulas, the formulas against every value that comes from elsewhere, and two independent tests."""

from __future__ import annotations

import re
from functools import cache
from math import prod

import c2_unstable as c2
from conftest import real_plain, real_table

OWN = {
    "c2_unstable_split_groups",
    "c2_unstable_projective_groups",
    "c2_circle_target_vanishing",
    "c2_degree_fixed_circle",
}
ABOVE = "c2_unstable_above_groups"  # tests/test_c2_unstable_above.py
# tests/test_c2_unstable_groups.py
SPHERE = "c2_unstable_three_sphere_groups"
BEYOND = "c2_unstable_beyond_range_groups"
OCTONIONS = "c2_unstable_seven_eight_groups"


@cache
def known() -> dict[tuple[str, tuple[int, ...]], str]:
    """The integral groups shown in the two unstable atlases, without those concluded here."""
    out = {}
    for (atlas, key, _), slot in real_table().items():
        base = {"c2_unstable": "C2", "classical_unstable": "integral"}.get(
            atlas
        )
        if base not in slot["pick"]:
            continue
        c = slot["cands"][slot["pick"][base]]
        own = {*OWN, ABOVE, SPHERE, BEYOND, OCTONIONS}
        if c.plain == "?":
            continue
        if c.localization is None and c.origin_id not in own:
            out[atlas, tuple(x[1] for x in key if x != "|")] = c.plain
    return out


def pi(n: int, i: int) -> c2.Group | None:
    if i < n:
        return []
    s = known().get(("classical_unstable", (n, i)))
    return None if s is None else c2.parse(s)


def written_out(plain: str) -> c2.Group:
    """A value with its symbols pi^s_k and pi_i(S^n) replaced by the groups."""
    out: c2.Group = []
    for term in plain.split(" + "):
        if m := re.fullmatch(r"pi\^s_(\d+)", term):
            g = pi(int(m[1]) + 2, 2 * int(m[1]) + 2)
        elif m := re.fullmatch(r"pi_(\d+)\(S\^(\d+)\)", term):
            g = pi(int(m[2]), int(m[1]))
        else:
            g = c2.parse(term)
        assert g is not None, plain
        out += g
    return sorted(out, key=lambda n: (n != 0, -n))


def test_the_formulas_agree_with_the_values_from_elsewhere() -> None:
    seen = 0
    for p, q, a, b in c2.window():
        g, old = (
            c2.cell(p, q, a, b, pi),
            known().get(("c2_unstable", (p, q, a, b))),
        )
        if g is not None and old is not None:
            assert written_out(old) == g, (p, q, a, b)
            seen += 1
    assert seen >= 110


def test_the_tables_are_what_the_formulas_give() -> None:
    cells = 0
    for t in real_plain()["tables"]:
        if t["id"] in OWN:
            for x in t["cells"]:
                p, q = x["target"]["p"], x["target"]["q"]
                a, b = x["source"]["a"], x["source"]["b"]
                g = c2.cell(p, q, a, b, pi)
                assert g is not None
                assert (x["value"]["latex"], x["value"]["plain"]) == c2.write(g)
                assert g == written_out(x["value"]["plain"])
                cells += 1
    assert cells == 284


def rank(g: c2.Group) -> int:
    return g.count(0)


def rational_rank(p: int, q: int, a: int, b: int) -> int:
    """For q >= 1, from the rational cohomology of RP^{b-1}, with the sign of the involution on pi_*(S^p) as coefficients."""
    n = a - b
    fixed = pi(p - q, n) if p > q else []
    assert fixed is not None
    total = rank(fixed)
    for j in range(b):
        for stem, sign in (
            (p, (-1) ** q),
            (2 * p - 1 if p % 2 == 0 else -1, 1),
        ):
            if stem == n + 1 + j:
                trivial = j == 0 or (j == b - 1 and j % 2 == 1)
                twisted = j == b - 1 and j % 2 == 0 and j > 0
                if b == 1:
                    trivial = twisted = True
                total += trivial if sign == 1 else twisted
    return total


def test_the_ranks() -> None:
    for p, q, a, b in c2.window():
        g = c2.cell(p, q, a, b, pi)
        if g is not None and q > 0 and (p, q) != (2, 1):
            assert rank(g) == rational_rank(p, q, a, b), (p, q, a, b)


def test_the_orders_fit_the_exact_sequence_of_one_sign_coordinate() -> None:
    """pi_a(X) -> pi_{a,b}(X) -> pi_{a-1,b-1}(X) is exact, so a finite middle group is not larger than the product."""
    seen = 0
    for p, q, a, b in c2.window():
        if b >= 2 and q >= 1:
            left, mid, right = (
                pi(p, a),
                c2.cell(p, q, a, b, pi),
                c2.cell(p, q, a - 1, b - 1, pi),
            )
            if (
                left is None
                or mid is None
                or right is None
                or 0 in left + right
            ):
                continue
            assert 0 not in mid
            assert prod(left) * prod(right) % prod(mid) == 0, (p, q, a, b)
            seen += 1
    assert seen > 50


def test_mod_2_groups_have_the_orders_of_the_universal_coefficients() -> None:
    for p, row in c2.MOD2.items():
        for k, g in enumerate(row):
            top, low = pi(p, p + k), pi(p, p + k - 1)
            assert top is not None
            assert low is not None
            quotient = 2 ** sum(1 for n in top if n % 2 == 0)
            torsion = 2 ** sum(1 for n in low if n and n % 2 == 0)
            assert prod(g) == quotient * torsion, (p, k)


def test_mod_2_groups_split_over_the_hopf_fibrations() -> None:
    """Loops on S^4 are S^3 times loops on S^7, and loops on S^8 are S^7 times loops on S^15 (§5.7)."""
    for k in range(8):
        for p, top in ((4, c2.mod2(7, k - 3)), (8, [2] if k == 7 else [])):
            low = c2.mod2(p - 1, k)
            assert top is not None
            assert low is not None
            assert sorted(c2.MOD2[p][k]) == sorted(top + low), (p, k)
