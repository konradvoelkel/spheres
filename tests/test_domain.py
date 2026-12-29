"""The typed domain (SPEC §15.3): built after a clean validation, its invariants hold."""

from __future__ import annotations

import copy
import dataclasses
from pathlib import Path
from typing import Any

import deal
import pytest
from atlas import domain, loader
from atlas import terms as T
from atlas.candidates import Table
from atlas.engine import Engine
from atlas.kinds import cell_key
from atlas.model import Atlas
from conftest import minimal, real_plain, real_table

ROOT = Path(__file__).resolve().parents[1]


@pytest.fixture(scope="module")
def plain() -> dict[str, Any]:
    return real_plain()


def test_the_atlas_builds(plain: dict[str, Any]) -> None:
    dom = domain.build(plain)
    assert len(dom.entries) == len(plain["entries"])
    assert len(dom.tables) == len(plain["tables"])
    cells = [c for tb in dom.tables.values() for c in tb.cells]
    assert cells and all(c.value.term is not None for c in cells)
    e = next(iter(dom.entries.values()))
    assert isinstance(e.verification, domain.Verification)


def test_the_minimal_fixture_builds() -> None:
    domain.build(minimal())


def test_the_domain_is_immutable(plain: dict[str, Any]) -> None:
    e = next(iter(domain.build(plain).entries.values()))
    field, method = "status", "__setitem__"  # names, so mypy lets us try
    with pytest.raises(dataclasses.FrozenInstanceError):
        setattr(e, field, "conjecture")
    with pytest.raises(AttributeError):  # a read-only mapping
        getattr(e.source, method)("a", 99)


def broken(fn: Any) -> dict[str, Any]:
    d: dict[str, Any] = minimal()
    fn(d)
    return d


@pytest.mark.parametrize(
    "mutate",
    [
        lambda d: d["entries"][0]["base"].update(id="nowhere"),
        lambda d: d["entries"][0].update(atlas="nowhere"),
        lambda d: d["entries"][0]["citations"][0].update(ref="Nobody1999"),
        lambda d: d["entries"][0].update(source={"x": 1}),
        lambda d: d["entries"][0].update(status="maybe"),
        lambda d: d["entries"][0]["verification"].update(
            level="citation_checked", by=None
        ),
        lambda d: d["entries"].append(dict(d["entries"][0])),
    ],
)
def test_invariants_catch_what_the_validator_must_not_miss(
    mutate: Any,
) -> None:
    with pytest.raises(deal.InvContractError):
        domain.build(broken(mutate))


def test_values_are_well_formed_terms(plain: dict[str, Any]) -> None:
    dom = domain.build(plain)
    for f in dom.families.values():
        if f.value.term is not None:
            assert T.well_formed(f.value.term, dom.voc)


# ---- ℓ-completion: the étale atlas is filled from the classical one ---------------------------


@pytest.fixture(scope="module")
def resolved(plain: dict[str, Any]) -> tuple[Atlas, Table]:
    return Atlas(plain), real_table()


def etale(resolved: tuple[Atlas, Table], n: int, i: int) -> dict[str, Any]:
    A, table = resolved
    gv = A.group_value(table, "etale", cell_key({"n": n}, {"i": i}), "l_adic")
    assert gv is not None, (n, i)
    return gv


def test_completion_fills_an_etale_cell(
    resolved: tuple[Atlas, Table],
) -> None:
    v = etale(resolved, 3, 6)  # π_6(S^3) = Z/12
    assert v["plain"] == "(Z/12)^_l"
    assert v["latex"] == r"(\mathbb{Z}/12)^\wedge_\ell"
    c = v["cand"]
    assert (c.origin, c.via, c.origin_id) == (
        "transport",
        "completion",
        "bousfield_kan_completion",
    )
    assert c.term == T.Compl(T.Quot(T.Int(), 12))
    assert c.note.startswith("ℓ-completed from ")


@pytest.mark.parametrize(
    ("n", "i", "value"),
    [
        (2, 3, "Z_l"),  # π_3(S^2) = Z
        (4, 7, "Z_l + (Z/12)^_l"),  # π_7(S^4) = Z + Z/12
        (3, 2, "0"),  # below the diagonal (vanishing rule)
        (9, 9, "Z_l"),  # π_9(S^9), itself carried over from π^s_0
        (1, 1, "Z_l"),  # π_1(S^1) = Z
        (1, 14, "0"),  # the family etale_s1_aspherical
    ],
)
def test_completion_values(
    n: int, i: int, value: str, resolved: tuple[Atlas, Table]
) -> None:
    assert etale(resolved, n, i)["plain"] == value


def test_every_etale_cell_before_the_last_column_has_a_value(
    resolved: tuple[Atlas, Table],
) -> None:
    """But for the last column, which is open by design: the window ends at the first column with an open cell."""
    A, _ = resolved
    cells = list(A.window("etale"))
    last = max(s["i"] - t["n"] for t, s in cells)
    for t, s in cells:
        if s["i"] - t["n"] < last:
            etale(resolved, t["n"], s["i"])


def test_completion_never_goes_backwards(
    resolved: tuple[Atlas, Table],
) -> None:
    _, table = resolved
    back = [
        c
        for slot in table.values()
        for c in slot["cands"]
        if c.via == "completion" and c.atlas != "etale"
    ]
    assert back == []


# ---- the p-adic base (SPEC §13.18) ---------------------------------------------------------


def test_p_adic_fields_take_the_char_0_items_and_their_own(
    plain: dict[str, Any],
) -> None:
    A = Atlas(plain)
    assert "p_adic_field" in A.atlas_bases("motivic_stable")
    assert "p_adic_field" not in A.atlas_bases("motivic_unstable")
    # an item over fields of characteristic 0 specializes to p-adic fields
    assert "p_adic_field" in A.applicable_bases(
        {"id": "char0_field"}, "motivic_stable"
    )
    # nonreal and of cd <= 2 since 2026-12-08 (Ormsby–Østvær 2014), level <= 4 (Scharlau 1985; SPEC §13.18)
    for req in ("nonreal", "cd_le_2", "finite_cd_level_4"):
        assert "p_adic_field" in A.applicable_bases(
            {"id": "perfect_field", "requires": [req]}, "motivic_stable"
        )
    # an item on p-adic fields of odd residue characteristic applies there and nowhere else
    own = {"id": "p_adic_field", "requires": ["residue_char_odd"]}
    assert A.applicable_bases(own, "motivic_stable") == {"p_adic_field": 0}
    assert not A.satisfies("p_adic_field", ["residue_char_odd"])


def test_plain_data_is_read_once_and_handed_out_as_copies() -> None:
    """parse_plain parses a text once (the atlas takes seconds), and no caller sees what another one changed."""
    text = "entries: [{id: a, added: 2026-12-04}]\n"
    before = loader._parsed.cache_info()
    one, two = loader.parse_plain(text), loader.parse_plain(text)
    after = loader._parsed.cache_info()
    assert (after.misses - before.misses, after.hits - before.hits) == (1, 1)
    one["entries"][0]["id"] = "b"
    assert two == {"entries": [{"id": "a", "added": "2026-12-04"}]}


# ---- records read before the validation is done, and the engine on both ------------------------


def test_records_read_what_the_domain_refuses() -> None:
    """The validator needs the engine on data it has not judged yet: `Records` reads them, `build` raises."""

    def twice(d: dict[str, Any]) -> None:
        second = copy.deepcopy(d["entries"][0])
        second["status"] = "maybe"
        d["entries"].append(second)

    d = broken(twice)
    records = domain.Records(d)
    assert [e.status for e in records.entries.values()] == [
        "proved"
    ]  # the first
    assert records.entry(d["entries"][1]).status == "maybe"
    with pytest.raises(deal.InvContractError):
        domain.build(d)
    # reading without the checks leaves them on for everybody else
    with pytest.raises(deal.InvContractError):
        domain.Verification("maybe")


def test_the_engine_gives_the_same_on_the_domain_and_on_plain_data() -> None:
    d: dict[str, Any] = minimal()
    on_domain, on_plain = Engine(domain.build(d)), Atlas(d)
    cands = on_domain.candidates()
    assert cands and cands == on_plain.candidates()
    assert on_domain.edges() == on_plain.edges()


def test_the_methods_for_plain_items_read_them_as_the_domain_does() -> None:
    d: dict[str, Any] = minimal()
    A = Atlas(d)
    for e in d["entries"]:
        assert A.entry_candidate(e) == A.entry_candidate(A.dom.entries[e["id"]])
    for r in d.get("rules") or []:
        assert A.region(r) == A.region(A.dom.rules[r["id"]])
    for f in d.get("families") or []:
        assert A.localization(f) == A.localization(A.dom.families[f["id"]])
