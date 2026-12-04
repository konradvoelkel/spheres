"""Rendering values, cells and conditions as Lean (SPEC §15.5)."""

from __future__ import annotations

from pathlib import Path
from typing import Any

import pytest
from atlas import domain
from atlas import lean as L
from atlas import terms as T
from atlas.kinds import KINDS, MAPS, transform
from atlas.loader import load_rt, to_plain
from hypothesis import given
from hypothesis import strategies as st

ROOT = Path(__file__).resolve().parents[1]
PLAIN: dict[str, Any] = to_plain(load_rt(ROOT / "data" / "atlas.yaml"))
DOM = domain.build(PLAIN)
SYMBOLS = {s["id"]: s for s in PLAIN["vocabularies"]["symbols"]}


def ctx(fld: str | None = "k") -> L.Ctx:
    kinds = {a.id: a.kind for a in DOM.atlases.values()}
    return L.Ctx(fld, DOM.voc, SYMBOLS, kinds)


@pytest.mark.parametrize(
    ("src", "lean"),
    [
        ("s >= 2 and q >= 1", "s ≥ 2 ∧ q ≥ 1"),
        ("i < 2*n - 1", "i < (2 * n) - 1"),
        ("s >= 3*w - 5 or s <= -1", "s ≥ (3 * w) - 5 ∨ s ≤ -1"),
        ("1 <= n < 4", "1 ≤ n ∧ n < 4"),
        ("not (n == 2)", "¬n = 2"),
        ("w != 0", "w ≠ 0"),
    ],
)
def test_conditions(src: str, lean: str) -> None:
    names = {n: n for n in ("s", "q", "i", "n", "w")}
    assert L.lean_expr(src, names) == lean


@pytest.mark.parametrize(
    ("plain", "group"),
    [
        ("0", "Unit"),
        ("Z", "ℤ"),
        ("Z/24", "ZMod 24"),
        ("Z + Z/2", "ℤ × ZMod 2"),
        ("(Z/2)^2", "ZMod 2 × ZMod 2"),
        ("(Z + Z/4)/2", "ModN (ℤ × ZMod 4) 2"),
        ("GW", "(GW k).sections"),
        ("K^MW_-2", "(KMW k (-2)).sections"),
        ("pi^s_3", "StableStem 3"),
        ("mu_24", "Additive (rootsOfUnity 24 k)"),
    ],
)
def test_groups(plain: str, group: str) -> None:
    assert L.group(T.parse(plain, DOM.voc), ctx()) == group


def test_extensions_become_existentials() -> None:
    c = ctx()
    v = domain.Value("", "", T.parse("Z/3 + (Z/2 . Z)", DOM.voc))
    out = L.iso("G", v, "sections", True, c)
    assert out == (
        "∃ (X1 : Type) (_ : AddCommGroup X1), IsExtension (ZMod 2) X1 (ℤ)"
        " ∧ Nonempty (G ≃+ ZMod 3 × X1)"
    )
    top = domain.Value("", "", T.parse("Z/2 . Z", DOM.voc))
    assert L.iso("G", top, "sections", False, ctx()) == (
        "IsExtension' (ZMod 2) (G) (ℤ)"
    )


def test_open_and_free_text_values_have_no_statement() -> None:
    for v in (
        domain.Value("?", "?", T.Unknown()),
        domain.Value("x", "x", None),
    ):
        with pytest.raises(L.Unexpressible):
            L.iso("G", v, "sections", True, ctx())


def test_pi_0_is_not_a_group() -> None:
    with pytest.raises(L.Unexpressible):
        L.cell("classical_unstable", "sections", {"n": 2}, {"i": 0}, ctx(None))


@pytest.mark.parametrize(("map_kind", "fk"), sorted(MAPS))
def test_affine_reproduces_the_map(map_kind: str, fk: str) -> None:
    tk = MAPS[(map_kind, fk)][0]
    tt, ss = L.affine(map_kind, fk, tk)
    names = [*KINDS[fk].target, *KINDS[fk].source]

    @given(
        st.lists(st.integers(-20, 20), min_size=len(names), max_size=len(names))
    )
    def run(vals: list[int]) -> None:
        env = dict(zip(names, vals, strict=True))
        t = {n: env[n] for n in KINDS[fk].target}
        s = {n: env[n] for n in KINDS[fk].source}
        out = transform(map_kind, fk, tk, t, s)
        assert out is not None
        for want, got in ((out[0], tt), (out[1], ss)):
            for n, x in want.items():
                expr = got[n].replace("*", " * ")
                assert eval(expr, {}, dict(env)) == x  # our own output

    run()


def test_every_item_kind_renders() -> None:
    blocks, skipped = L.blocks(DOM, PLAIN)
    keys = {b.key for b in blocks}
    assert {"morel_line", "morel_vanishing", "freudenthal_iso"} <= keys
    assert len(blocks) >= 190
    assert all(":" in s for s in skipped)


@pytest.mark.parametrize(
    ("plain", "group"),
    [
        ("Z_l", "ℤ_[ℓ]"),
        ("(Z/12)^_l", "TensorProduct ℤ (ZMod 12) ℤ_[ℓ]"),
        (
            "Z_l + ((Z/2)^2)^_l",
            "ℤ_[ℓ] × (TensorProduct ℤ (ZMod 2 × ZMod 2) ℤ_[ℓ])",
        ),
    ],
)
def test_completions_need_and_use_l(plain: str, group: str) -> None:
    t = T.parse(plain, DOM.voc)
    c = ctx(None)
    c.ell = "ℓ"
    assert L.group(t, c) == group
    with pytest.raises(L.Unexpressible):  # no ℓ bound: no statement
        L.group(t, ctx(None))


def test_the_completion_map_rule_binds_l() -> None:
    blocks, _ = L.blocks(DOM, PLAIN)
    b = next(b for b in blocks if b.key == "bousfield_kan_completion")
    assert b.binders.startswith("(ℓ : ℕ) [Fact ℓ.Prime] (n i : ℤ)")
    assert "[Nontrivial (Fin i.toNat)]" in b.binders  # π_i abelian
    assert b.statement.startswith(
        "∃ e : TensorProduct ℤ (Additive (SpherePi n.toNat i.toNat)) ℤ_[ℓ]"
        " ≃+ EtalePi ℓ n.toNat i.toNat,"
    )
    f = next(b for b in blocks if b.key == "etale_s1_aspherical")
    assert f.binders.startswith("(ℓ : ℕ) [Fact ℓ.Prime] (i : ℤ)")
    assert f.statement == "Nonempty (EtalePi ℓ 1 i.toNat ≃+ Unit)"


@pytest.mark.parametrize(
    ("hyps", "kept"),
    [
        (["n ≥ 1", "1 ≤ n", "0 ≤ i"], ["n ≥ 1", "0 ≤ i"]),
        (["i ≥ 2", "0 ≤ i"], ["i ≥ 2"]),
        (["0 ≤ i", "i ≥ 2"], ["i ≥ 2"]),
        (["n > 0", "1 ≤ n"], ["n > 0"]),
        (["0 ≤ 2 * n", "n ≥ 4", "0 ≤ 2 * n"], ["0 ≤ 2 * n", "n ≥ 4"]),
        (["n % 2 = 1", "n ≥ 3"], ["n % 2 = 1", "n ≥ 3"]),
    ],
)
def test_hypotheses_without_repeats(hyps: list[str], kept: list[str]) -> None:
    assert L._dedupe_hyps(hyps) == kept


def test_map_rule_docs_and_binders_read_well() -> None:
    blocks, _ = L.blocks(DOM, PLAIN)
    b = next(b for b in blocks if b.key == "bousfield_kan_completion")
    assert "(h : n ≥ 1) (h1 : 0 ≤ i)" in b.binders  # not also 1 ≤ n
    assert "completion for completion" not in b.doc
    assert b.doc.startswith(
        "/-- Atlas map rule `bousfield_kan_completion`: $\\ell$-completion"
    )
