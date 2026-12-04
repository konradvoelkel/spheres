"""Value terms (SPEC §15.2): parsing, rendering, normal form, comparison."""

from __future__ import annotations

from pathlib import Path

import pytest
from atlas import terms as T
from atlas.checks import cell_resolver, compare_values
from atlas.loader import load_rt, to_plain
from atlas.model import Atlas

ROOT = Path(__file__).resolve().parents[1]


@pytest.fixture(scope="module")
def atlas() -> Atlas:
    return Atlas(to_plain(load_rt(ROOT / "data" / "atlas.yaml")))


def nf(text: str, A: Atlas) -> T.NF:
    return T.normalize(T.parse(text, A.voc), A.voc)


def all_values(A: Atlas) -> list[str]:
    d = A.d
    vals = [it["value"] for c in ("entries", "families") for it in d[c]]
    vals += [c["value"] for tb in d["tables"] for c in tb["cells"]]
    vals += [
        ev
        for sh in d["vocabularies"]["sheaves"]
        for ev in sh.get("evaluations", [])
    ]
    return sorted({str(v["plain"]) for v in vals if "sheaf" not in v})


def test_every_value_in_the_atlas_is_a_term_and_round_trips(
    atlas: Atlas,
) -> None:
    for text in all_values(atlas):
        t = T.parse(text, atlas.voc)
        again = T.render_plain(t, atlas.voc)
        assert again.replace(" ", "") == text.replace(" ", ""), text
        assert T.parse(again, atlas.voc) == t


@pytest.mark.parametrize(
    ("a", "b"),
    [
        ("Z/24 + Z/3", "Z/8 + Z/3 + Z/3"),
        ("(Z/2)^2", "Z/2 + Z/2"),
        ("Z/6", "Z/2 + Z/3"),
        ("Z + Z/2", "Z/2 + Z"),
        ("(Z + Z/4)/2", "Z/2 + Z/2"),
        ("Z/4/6", "Z/2"),
        ("0 . Z/2", "Z/2"),
        ("Z/3 . 0", "Z/3"),
        ("K^MW_0", "GW"),
        ("K^MW_-2", "W"),
        ("K^M_3/2 + mu_24", "mu_24 + K^M_3/2"),
        ("Z + 0", "Z"),
    ],
)
def test_equal(a: str, b: str, atlas: Atlas) -> None:
    assert T.compare(nf(a, atlas), nf(b, atlas)) == "equal"


@pytest.mark.parametrize(
    ("a", "b", "how"),
    [
        ("Z/24", "Z/12", "different"),
        ("Z", "Z/2", "different"),
        ("Z/4", "Z/2 + Z/2", "different"),
        ("0", "Z/2", "different"),
        ("Z", "GW", "incomparable"),
        ("Z + GW", "Z/2 + GW", "incomparable"),
        ("F_5 . GW^3_4", "F_5 + GW^3_4", "incomparable"),
        ("?", "Z", "open"),
    ],
)
def test_not_equal(a: str, b: str, how: str, atlas: Atlas) -> None:
    assert T.compare(nf(a, atlas), nf(b, atlas)) == how


def test_zero_and_concrete(atlas: Atlas) -> None:
    assert nf("0", atlas).zero
    assert nf("(Z/2)^0", atlas).zero
    assert not nf("Z/2", atlas).zero
    assert not nf("GW", atlas).concrete


def test_templates_are_instantiated(atlas: Atlas) -> None:
    t = T.parse("K^M_@{2-n}/24 . pi_{@{n+1},@{n}} f0 KQ", atlas.voc)
    assert not T.is_concrete(t)
    with pytest.raises(T.TermError):
        T.normalize(t, atlas.voc)
    c = T.instantiate(t, {"n": 1})
    assert T.is_concrete(c)
    assert T.render_plain(c, atlas.voc) == "K^M_1/24 . pi_{2,1} f0 KQ"


def test_latex(atlas: Atlas) -> None:
    t = T.parse("(Z/2)^2 + pi^s_3", atlas.voc)
    assert T.render_latex(t, atlas.voc) == (
        r"(\mathbb{Z}/2)^{2}\oplus\pi^s_{3}"
    )


@pytest.mark.parametrize("bad", ["Z/0", "Q", "(Z/2", "Z +", "Z/2)^x", "K^MW_"])
def test_parse_errors(bad: str, atlas: Atlas) -> None:
    with pytest.raises(T.TermError):
        T.normalize(T.parse(bad, atlas.voc), atlas.voc)


def test_prime_powers() -> None:
    assert T.prime_powers(504) == (8, 9, 7)
    assert T.prime_powers(1) == ()


def test_symbol_slots_must_be_numbered() -> None:
    with pytest.raises(T.TermError):
        T.make_symbol("X", "X_#1", "X_{#1}")
    with pytest.raises(T.TermError):
        T.make_symbol("X", "X_#0", "X")


def test_cell_symbols_resolve_to_their_values(atlas: Atlas) -> None:
    table = atlas.resolve(atlas.base_candidates())
    res = cell_resolver(atlas, table, "integral")
    a = T.parse("Z/2 + pi^s_3", atlas.voc)
    b = T.parse("Z/2 + Z/24", atlas.voc)
    assert compare_values(atlas, a, "", b, "", res) == "equal"
    c = T.parse("Z/2 + Z/12", atlas.voc)
    assert compare_values(atlas, a, "", c, "", res) == "different"
