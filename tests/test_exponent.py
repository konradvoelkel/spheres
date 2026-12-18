"""Exponent rules (SPEC §2.4.1) and the expression functions they and families use (SPEC §2.3)."""

from __future__ import annotations

from typing import Any

import pytest
from atlas import domain
from atlas import lean as L
from atlas import lean_terms as LT
from atlas import terms as T
from atlas.expr import (
    ExprError,
    adams_m,
    compile_expr,
    factorial,
    gcd24,
    is_prime,
    landweber_b,
    names_read,
    two_part,
)
from conftest import CHECKED, ValidateCodes, minimal

VOC = T.Vocabulary({})


def exponent_rule(**kw: Any) -> dict[str, Any]:
    r = {
        "id": "selick",
        "atlas": "cl",
        "title": "Odd-primary exponent of the 3-sphere",
        "kind": "exponent",
        "where": "n == 3 and i > 3",
        "exponent": {"prime": "odd", "power": 1},
        "base": {"id": "integral"},
        "status": "proved",
        "statement": "s",
        "techniques": [],
        "citations": [{"ref": "Ref1", "locator": "Thm 1"}],
        "verification": dict(CHECKED),
        "added": "2026-12-04",
    }
    r.update(kw)
    return r


def with_cell(d: dict[str, Any], n: int, i: int, plain: str) -> None:
    d["tables"][0]["cells"].append(
        {
            "target": {"n": n},
            "source": {"i": i},
            "value": {
                "latex": plain.replace("Z", "\\mathbb{Z}"),
                "plain": plain,
            },
        }
    )


# ---- expressions ---------------------------------------------------------------------------


def test_adams_m_is_the_image_of_j() -> None:
    # stems 3, 7, 11, 15, 19, 23, 31: the orders of im J (Adams J(X) IV, Ravenel Table A3.3)
    assert [adams_m(k) for k in (3, 7, 11, 15, 19, 23, 31)] == [
        24,
        240,
        504,
        480,
        264,
        65520,
        16320,
    ]
    with pytest.raises(ExprError):
        adams_m(5)


def test_factorial_and_gcd24() -> None:
    assert [factorial(n) for n in range(7)] == [1, 1, 2, 6, 24, 120, 720]
    assert [gcd24(n) for n in (1, 4, 6, 8, 9, 12, 48)] == [
        1,
        4,
        6,
        8,
        3,
        12,
        24,
    ]
    # the book's d(n) = gcd(n(3n + 1), 24) (Mimura–Toda 1991, Remark 6.16) in the atlas's form
    for n in range(1, 200):
        d = gcd24(n * (3 * n + 1))
        assert d == (gcd24(n + 3) if n % 2 else gcd24(n))
    for n in (-1, 1001):
        with pytest.raises(ExprError):
            factorial(n)
    with pytest.raises(ExprError):
        gcd24(0)


def test_landweber_b() -> None:
    assert [landweber_b(n) for n in range(1, 9)] == [
        2,
        4,
        8,
        16,
        16,
        16,
        16,
        32,
    ]


def test_is_prime() -> None:
    assert [n for n in range(-5, 50) if is_prime(n)] == [
        2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47,
    ]  # fmt: skip
    assert is_prime(7919) and not is_prime(7917)


def test_is_prime_in_a_family_condition() -> None:
    # the Miller–Ravenel–Wilson families: every prime p >= 5, not a list of them
    f = compile_expr("is_prime(p) and p >= 5", {"p"})
    assert [p for p in range(-60, 60) if f({"p": p})] == [
        5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59,
    ]  # fmt: skip
    listed = compile_expr(
        "p == 5 or p == 7 or p == 11 or p == 13 or p == 17 or p == 19 or "
        "p == 23 or p == 29 or p == 31 or p == 37 or p == 41 or p == 43 or "
        "p == 47",
        {"p"},
    )
    assert all(f({"p": p}) == listed({"p": p}) for p in range(-60, 48))
    with pytest.raises(ExprError):
        compile_expr("is_prime(p, 2)", {"p"})


def test_functions_and_floor_division_in_expressions() -> None:
    f = compile_expr("adams_m(4 * s - 1) + (n - 1) // 2", {"s", "n"})
    assert f({"s": 2, "n": 7}) == 243
    assert names_read("adams_m(k) + n") == {"k", "n"}
    for bad in ("n // m", "n // 0", "foo(n)", "adams_m(n, n)", "abs(n)"):
        with pytest.raises(ExprError):
            compile_expr(bad, {"n", "m"})


def test_lean_renders_floor_division_and_the_functions_of_core() -> None:
    assert LT.lean_expr("(n - 1) // 2", {"n": "n"}) == "(n - 1) / 2"
    assert (
        LT.lean_expr("adams_m(4 * s - 1)", {"s": "s"})
        == "adamsM ((4 * s) - 1) : ℤ"
    )
    assert LT.lean_expr("adams_m(n) + 1", {"n": "n"}) == "(adamsM n : ℤ) + 1"
    assert LT.lean_expr("is_prime(n)", {"n": "n"}) == "Nat.Prime (Int.toNat n)"
    assert LT.lean_expr("two_part(8 * n)", {"n": "n"}) == (
        "twoPart (8 * n) : ℤ"
    )
    assert LT.lean_expr("factorial(n + 1) // 2", {"n": "n"}) == (
        "(factorialZ (n + 1) : ℤ) / 2"
    )
    with pytest.raises(LT.Unexpressible):
        LT.lean_expr("landweber_b(n)", {"n": "n"})


# ---- the rule ------------------------------------------------------------------------------


def test_p_exponent() -> None:
    nf = T.normalize(T.parse("Z/12 + Z/9 + Z", VOC), VOC)
    assert (T.p_exponent(nf, 2), T.p_exponent(nf, 3), T.p_exponent(nf, 5)) == (
        2,
        2,
        0,
    )


def test_consistent_exponent_rule_is_clean(
    validate_codes: ValidateCodes,
) -> None:
    d = minimal()
    d["rules"].append(exponent_rule())
    # π_6(S^3) = Z/12: 3-part Z/3, exponent 3; the 2-part is not constrained by an odd rule
    with_cell(d, 3, 6, "Z/12")
    assert validate_codes(d) == []


@pytest.mark.parametrize(
    ("exponent", "plain", "bad"),
    [
        ({"prime": "odd", "power": 1}, "Z/9", True),
        ({"prime": "odd", "power": 1}, "Z/8 + Z/3", False),
        ({"prime": "all", "power": 1}, "Z/4", True),
        ({"prime": 2, "power": 2}, "Z/4 + Z/27", False),
        ({"prime": 3, "power": "n - 1"}, "Z/9", False),
        ({"prime": 3, "power": "(n - 1) // 2"}, "Z/9", True),
        ({"prime": 3, "power": 1}, "Z", False),  # no 3-torsion
    ],
)
def test_exponent_conflict(
    exponent: dict[str, Any],
    plain: str,
    bad: bool,
    validate_codes: ValidateCodes,
) -> None:
    d = minimal()
    d["rules"].append(exponent_rule(exponent=exponent))
    with_cell(d, 3, 6, plain)
    assert ("E069" in validate_codes(d)) is bad


def test_family_values_are_checked(validate_codes: ValidateCodes) -> None:
    d = minimal()
    d["rules"].append(
        exponent_rule(
            where="n == 5 and i > 5", exponent={"prime": 3, "power": 1}
        )
    )
    d["families"].append(
        {
            **d["families"][0],
            "id": "fam9",
            "atlas": "cl",
            "params": ["j"],
            "where": "j == 7",
            "target": {"n": 5},
            "source": {"i": "j"},
            "base": {"id": "integral"},
            "level": "sections",
            "value": {"latex": "\\mathbb{Z}/9", "plain": "Z/9"},
        }
    )
    assert "E069" in validate_codes(d)


def test_localized_value_only_at_its_prime(
    validate_codes: ValidateCodes,
) -> None:
    d = minimal()
    d["rules"].append(exponent_rule(exponent={"prime": "all", "power": 1}))
    tb = dict(d["tables"][0])
    tb.update(
        id="tab3",
        localization={"kind": "completion", "at": 3},
        cells=[
            {
                "target": {"n": 3},
                "source": {"i": 6},
                "value": {"latex": "\\mathbb{Z}/3", "plain": "Z/3"},
            }
        ],
    )
    d["tables"].append(tb)
    assert validate_codes(d) == []
    tb["cells"][0]["value"] = {"latex": "\\mathbb{Z}/9", "plain": "Z/9"}
    assert "E069" in validate_codes(d)


@pytest.mark.parametrize(
    ("change", "code"),
    [
        ({"exponent": {"prime": 4, "power": 1}}, "E050"),
        ({"exponent": {"prime": 3, "power": "x + 1"}}, "E050"),
        ({"exponent": {"prime": 3, "power": "n - 9"}}, "E050"),
        ({"kind": "vanishing"}, "E050"),
        ({"where": "n > 100"}, "W052"),
    ],
)
def test_bad_exponent_rule(
    change: dict[str, Any], code: str, validate_codes: ValidateCodes
) -> None:
    d = minimal()
    d["rules"].append(exponent_rule(**change))
    with_cell(d, 3, 6, "Z/12")
    assert code in validate_codes(d)


def test_exponent_rule_in_lean() -> None:
    # p^e kills the p-primary torsion of every cell of the region (2026-12-07)
    d = minimal()
    d["rules"].append(exponent_rule())
    dom = domain.build(d)
    assert dom.rules["selick"].exponent is not None
    blocks, _ = L.inventory(dom, d)
    (b,) = [x for x in blocks if x.item == "selick"]
    assert b.statement == (
        "∀ p : ℕ, p.Prime → p ≠ 2 → ∀ x : Additive (SpherePi n.toNat i.toNat), "
        "(∃ m : ℕ, p ^ m • x = 0) → p ^ 1 • x = 0"
    )
    assert "(h : n = 3 ∧ i > 3)" in b.binders
    # a named prime and a power in the coordinates
    d = minimal()
    d["rules"].append(exponent_rule(exponent={"prime": 3, "power": "n - 2"}))
    blocks, _ = L.inventory(domain.build(d), d)
    (b,) = [x for x in blocks if x.item == "selick"]
    assert b.statement.endswith(
        "(∃ m : ℕ, 3 ^ m • x = 0) → 3 ^ Int.toNat (n - 2) • x = 0"
    )
    # an unnamed bound over one fixed base has no statement
    d = minimal()
    d["rules"].append(
        exponent_rule(exponent={"bound": "unnamed", "depends_on": ["n"]})
    )
    _, skipped = L.inventory(domain.build(d), d)
    (s,) = [x for x in skipped if x.item == "selick"]
    assert s.category == "exponent"


def test_bundle_shows_the_exponent_on_its_cells() -> None:
    from build_browser_data import build

    d = minimal()
    d["rules"].append(exponent_rule(exponent={"prime": 3, "power": "n - 2"}))
    b = build(d, None)
    (cl,) = [a for a in b["atlases"] if a["id"] == "cl"]
    cells = [c for pg in cl["pages"] for c in pg["cells"]]
    hit = [c for c in cells if c["constraints"]]
    assert {(c["target"]["n"], c["source"]["i"]) for c in hit} == {
        (3, i) for i in range(4, 8)
    }
    assert hit[0]["constraints"][0]["text"] == "3¹ kills the 3-primary part"
    (rule,) = [r for r in b["rules"] if r["id"] == "selick"]
    assert rule["cell_count"] == 4


def test_two_part_is_the_2_adic_part() -> None:
    assert [two_part(8 * n) for n in range(1, 9)] == [
        8,
        16,
        8,
        32,
        8,
        16,
        8,
        64,
    ]
    assert compile_expr("two_part(8*n)", {"n"})({"n": 6}) == 16
    with pytest.raises(ExprError):
        two_part(0)


# ---- unnamed bounds (SPEC §2.4.1, 2026-12-05) ------------------------------------------------


def unnamed(**kw: Any) -> dict[str, Any]:
    args: dict[str, Any] = {
        "id": "torsion",
        "where": "n == 4 and i > 4",
        "exponent": {"bound": "unnamed", "depends_on": ["n", "i"]},
    }
    return exponent_rule(**{**args, **kw})


def test_unnamed_bound_on_torsion_groups_is_clean(
    validate_codes: ValidateCodes,
) -> None:
    d = minimal()
    d["rules"].append(unnamed())
    with_cell(d, 4, 6, "Z/2")
    assert validate_codes(d) == []


@pytest.mark.parametrize("plain", ["Z + Z/12", "Z_2", "Q"])
def test_unnamed_bound_against_a_group_that_is_not_torsion(
    plain: str, validate_codes: ValidateCodes
) -> None:
    """A free summand, a p-adic one (in a 2-complete table) or Q (in a rationalized one)."""
    d = minimal()
    d["rules"].append(unnamed())
    if plain == "Z + Z/12":
        with_cell(d, 4, 7, plain)
    else:
        loc = (
            {"kind": "completion", "at": 2}
            if plain == "Z_2"
            else {"kind": "rationalization"}
        )
        tb = dict(d["tables"][0])
        tb.update(id="loc", localization=loc, cells=[])
        d["tables"].append(tb)
        tb["cells"].append(
            {
                "target": {"n": 4},
                "source": {"i": 7},
                "value": {"latex": plain, "plain": plain},
            }
        )
    assert "E056" in validate_codes(d)


@pytest.mark.parametrize(
    "exponent",
    [
        {"bound": "unnamed", "depends_on": ["x"]},  # not a coordinate
        {
            "prime": 2,
            "power": 1,
            "depends_on": ["n"],
        },  # only for an unnamed bound
    ],
)
def test_bad_unnamed_bound(
    exponent: dict[str, Any], validate_codes: ValidateCodes
) -> None:
    d = minimal()
    d["rules"].append(unnamed(exponent=exponent))
    assert {"E050", "E001"} & set(validate_codes(d))


def test_unnamed_bound_with_a_power_is_a_schema_error(
    validate_codes: ValidateCodes,
) -> None:
    d = minimal()
    d["rules"].append(
        unnamed(exponent={"bound": "unnamed", "power": 2, "prime": 3})
    )
    assert "E001" in validate_codes(d)


def test_unnamed_bound_in_the_bundle_and_in_lean() -> None:
    from build_browser_data import build

    d = minimal()
    d["rules"].append(unnamed())
    dom = domain.build(d)
    _, skipped = L.inventory(dom, d)
    (s,) = [x for x in skipped if x.item == "torsion"]
    assert s.category == "exponent"
    b = build(d, None)
    (cl,) = [a for a in b["atlases"] if a["id"] == "cl"]
    texts = {
        k["text"]
        for pg in cl["pages"]
        for c in pg["cells"]
        for k in c["constraints"]
    }
    assert texts == {
        "some N, depending only on n, i (the same for every base), kills the group"
    }
