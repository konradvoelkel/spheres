"""The Lean statements about ko, ku and the K(1)-local sphere (`lean/DEFINITIONS.md` §1, SPEC §2.8)."""

from __future__ import annotations

import re

import pytest
from atlas import domain
from atlas import lean as L
from atlas import lean_terms as LT
from conftest import real_plain

PLAIN = real_plain()
DOM = domain.build(PLAIN)
BLOCKS, SKIPPED = L.blocks(DOM, PLAIN)
SKIPS = [str(s) for s in SKIPPED]
HEADS = {
    b.key: b
    for b in BLOCKS
    if b.atlas == "classical_spectra"
    or b.key.startswith(("unit_k", "complexification_"))
}


def ctx() -> LT.Ctx:
    kinds = {a.id: a.kind for a in DOM.atlases.values()}
    return LT.Ctx(None, DOM.voc, {}, kinds)


def test_only_tmf_is_left_out() -> None:
    ours = {
        i["id"]
        for part in ("entries", "tables", "families", "rules")
        for i in PLAIN[part]
        if i["atlas"] == "classical_spectra"
    }
    left = {k for s in SKIPS if (k := re.split(r"[.:]", s)[0]) in ours}
    assert left and all("tmf" in key for key in left)


def test_the_stable_j_starts_from_the_stable_group() -> None:
    j = next(b for b in BLOCKS if b.key == "j_so_injective")
    assert "JSuspension.stableJHom i.toNat" in j.statement
    assert "n" not in re.findall(r"\w+", j.binders)


@pytest.mark.parametrize(
    ("key", "statement"),
    [
        ("ko_z", "Nonempty (KoPi k ≃+ ℤ)"),
        ("ku_z", "Nonempty (KuPi k ≃+ ℤ)"),
        ("k1_two_order_four", "Nonempty (L.Pi k ≃+ ZMod 2 × ZMod 2)"),
        ("k1_free_degrees.e102_k0", "Nonempty (L.Pi 0 ≃+ ℤ_[2] × ZMod 2)"),
        ("k1_free_degrees.e107_km1", "Nonempty (L.Pi (-1) ≃+ ℤ_[7])"),
        ("unit_ko_low", "Function.Bijective (unitKo k)"),
        ("unit_k1_3_zero_stem", "Function.Injective (L.unit k)"),
        ("complexification_iso", "Function.Bijective (complexificationPi k)"),
    ],
)
def test_statements(key: str, statement: str) -> None:
    assert HEADS[key].statement == statement


def test_the_localization_is_at_the_prime_of_the_item() -> None:
    assert "(L : KOneLocalSphere 5)" in HEADS["unit_k1_5_onto"].binders
    assert "(L : KOneLocalSphere 2)" in HEADS["k1_two_zero"].binders
    odd = HEADS["k1_odd_zero"].binders
    assert "[Fact (Nat.Prime (Int.toNat (e - 100)))]" in odd
    assert "(L : KOneLocalSphere (Int.toNat (e - 100)))" in odd


def test_a_number_that_varies_is_above_100() -> None:
    assert LT.above_k1("e", ["e ≥ 103 ∧ k ≠ 0"])
    assert not LT.above_k1("e", ["e ≥ 3 ∧ k ≠ 0"])
    assert not LT.above_k1("e", ["e ≥ 103 ∨ k > 20"])
    assert not LT.above_k1("e", [])
    with pytest.raises(LT.Unexpressible, match="tmf"):
        LT.cell(
            "classical_spectra",
            "group",
            {"e": LT.Z("e")},
            {"k": LT.Z("k")},
            ctx(),
        )
    with pytest.raises(LT.Unexpressible, match="no Lean definition"):
        LT.cell("classical_spectra", "group", {"e": 3}, {"k": 0}, ctx())


def test_a_rule_about_ko_ku_and_tmf_says_that_tmf_is_missing() -> None:
    assert HEADS["spectra_connective"].statement == (
        "Nonempty (KoPi k ≃+ Unit) ∧ Nonempty (KuPi k ≃+ Unit)"
    )
    rule = next(r for r in PLAIN["rules"] if r["id"] == "spectra_connective")
    assert "tmf" in rule["lean_weaker"]


def test_prime_part() -> None:
    names = {"p": "p", "j": "j"}
    assert LT.lean_expr("prime_part(p, j)", names) in (
        "primePart p j : ℤ",
        "(primePart p j : ℤ)",
    )
