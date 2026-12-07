"""The real atlas: clean, canonical, and the cells and comparisons the seed is about."""

from __future__ import annotations

import subprocess
import sys
from pathlib import Path
from typing import Any

import pytest
from atlas.expr import ExprError, compile_expr
from atlas.kinds import KINDS, Idx, cell_key, transform
from atlas.loader import load_rt, to_plain
from atlas.model import Atlas, Candidate
from conftest import ATLAS, ROOT, SCHEMA

Table = dict[tuple[Any, ...], dict[str, Any]]


@pytest.fixture(scope="module")
def atlas() -> Atlas:
    return Atlas(to_plain(load_rt(ATLAS)))


@pytest.fixture(scope="module")
def table(atlas: Atlas) -> Table:
    return atlas.resolve(atlas.candidates())


def pick(
    table: Table,
    atlas_id: str,
    t: Idx,
    s: Idx,
    level: str,
    base: str,
) -> Candidate:
    slot = table[(atlas_id, cell_key(t, s), level)]
    c: Candidate = slot["cands"][slot["pick"][base]]
    return c


def mot(p: int, q: int, a: int, b: int) -> tuple[Idx, Idx]:
    return {"p": p, "q": q}, {"a": a, "b": b}


def test_atlas_validates_strict() -> None:
    r = subprocess.run(
        [
            sys.executable,
            str(ROOT / "scripts/validate_atlas.py"),
            str(ATLAS),
            str(SCHEMA),
            "--strict",
        ],
        capture_output=True,
        text=True,
    )
    assert r.returncode == 0, r.stdout + r.stderr


def test_atlas_is_canonical() -> None:
    r = subprocess.run(
        [
            sys.executable,
            str(ROOT / "scripts/fmt_atlas.py"),
            "--check",
            str(ATLAS),
        ],
        capture_output=True,
        text=True,
    )
    assert r.returncode == 0, r.stdout + r.stderr


def test_cli_exit_codes(tmp_path: Path) -> None:
    v = [sys.executable, str(ROOT / "scripts/validate_atlas.py")]
    assert (
        subprocess.run(
            v + [str(tmp_path / "missing.yaml"), str(SCHEMA)],
            capture_output=True,
        ).returncode
        == 2
    )
    bad = tmp_path / "bad.yaml"
    bad.write_text("schema_version: 9\n")
    r = subprocess.run(
        v + [str(bad), str(SCHEMA), "--format", "github"],
        capture_output=True,
        text=True,
    )
    assert r.returncode == 1 and r.stdout.startswith("::error file=")


@pytest.mark.parametrize(
    "src",
    [
        "__import__('os')",
        "a.b",
        "f(1)",
        "1.5",
        "2 ** 3",
        "x[0]",
        "lambda: 1",
        "'s'",
    ],
)
def test_expr_rejects(src: str) -> None:
    with pytest.raises(ExprError):
        compile_expr(src, {"a", "x"})


def test_expr_evaluates() -> None:
    assert (
        compile_expr("s >= 2 and (q == 1 or not b)", {"s", "q", "b"})(
            {"s": 2, "q": 3, "b": 0}
        )
        is True
    )
    assert compile_expr("1 < a < 3", {"a"})({"a": 2}) is True
    assert compile_expr("2*d - 1", {"d"})({"d": 4}) == 7
    assert compile_expr("-w", {"w"})({"w": 3}) == -3


@pytest.mark.parametrize(
    "cell,level,base,expected",
    [
        (mot(4, 2, 4, 2), "sheaf", "perfect_field", "\\GW"),
        (mot(4, 2, 5, 3), "sheaf", "perfect_field", "\\W"),
        (mot(4, 2, 2, 0), "sheaf", "perfect_field", "\\KMW_{2}"),
        (mot(3, 2, 3, 2), "sheaf", "perfect_field", "\\GW"),
        (mot(3, 2, 2, 2), "sheaf", "perfect_field", "0"),
        (mot(2, 1, 3, 2), "sheaf", "perfect_field", "\\GW"),
        (
            mot(7, 4, 4, 0),
            "sheaf",
            "char0_field",
            "\\KM_{6}/24\\mathbin{.}\\GWsh^{4}_{5}",
        ),
    ],
)
def test_motivic_unstable_cells(
    table: Table,
    cell: tuple[Idx, Idx],
    level: str,
    base: str,
    expected: str,
) -> None:
    assert pick(table, "motivic_unstable", *cell, level, base).latex == expected


def test_spec_z_is_not_filled_by_field_theorems(table: Table) -> None:
    # the degree over Z stays open: Morel's GW(k) over a perfect field does not reach it
    deg = pick(
        table, "motivic_unstable", *mot(3, 2, 3, 2), "sections", "Spec_Z"
    )
    assert deg.latex == "?" and deg.origin_id == "spec_z_pi_3_2_of_s_3_2"
    # pi_0 of A^2 minus 0 over Z is trivial by its own entry (Antieau-Elmanto), not by a field theorem
    c = pick(table, "motivic_unstable", *mot(3, 2, 2, 2), "sheaf", "Spec_Z")
    assert (c.origin_id, c.plain) == ("spec_z_pi_2_2_of_s_3_2", "0")


def test_hopf_rules_transport_within_atlases(table: Table) -> None:
    c = pick(table, "motivic_unstable", *mot(2, 1, 6, 4), "sections", "C")
    assert (c.origin, c.latex, c.via) == (
        "rule_iso",
        "\\mathbb{Z}/12",
        "pi_6_4_of_s_3_2_c",
    )
    cl = pick(
        table, "classical_unstable", {"n": 2}, {"i": 6}, "sections", "integral"
    )
    assert cl.latex == "\\mathbb{Z}/12" and cl.origin == "table"


def test_char0_beats_conjecture_at_c(table: Table) -> None:
    pos = mot(8, 4, 5, 0)
    assert (
        pick(table, "motivic_unstable", *pos, "sheaf", "C").status == "proved"
    )
    assert (
        pick(table, "motivic_unstable", *pos, "sheaf", "F_q").status
        == "conjecture"
    )


def test_classical_tables(table: Table) -> None:
    assert (
        pick(
            table,
            "classical_unstable",
            {"n": 4},
            {"i": 7},
            "sections",
            "integral",
        ).latex
        == "\\mathbb{Z}\\oplus\\mathbb{Z}/12"
    )
    assert (
        pick(
            table, "classical_stable", {}, {"k": 3}, "sections", "integral"
        ).latex
        == "\\mathbb{Z}/24"
    )
    assert pick(
        table, "classical_unstable", {"n": 6}, {"i": 5}, "sections", "integral"
    ).zero


def test_motivic_stable(table: Table, atlas: Atlas) -> None:
    assert (
        pick(table, "motivic_stable", {}, {"s": 3, "w": 2}, "sheaf", "C").latex
        == "\\mathbb{Z}/24"
    )
    assert pick(
        table, "motivic_stable", {}, {"s": 5, "w": 4}, "sheaf", "perfect_field"
    ).zero
    zero_line = pick(
        table, "motivic_stable", {}, {"s": 1, "w": 1}, "sections", "C"
    )
    value = atlas.sections_value(zero_line, "C")
    assert value is not None
    assert value["latex"] == "\\mathbb{Z}/2"  # W(C)


def test_c2_table_and_symbolic_stems(table: Table) -> None:
    c = pick(table, "c2_stable", {}, {"s": 3, "w": 2}, "sections", "C2")
    assert c.latex == "\\mathbb{Z}/24"
    assert (
        pick(table, "c2_stable", {}, {"s": 3, "w": 0}, "sections", "C2").latex
        == "\\mathbb{Z}/24\\oplus\\mathbb{Z}/8\\oplus\\pi^s_{3}"
    )


def test_freudenthal_edges_are_checked(atlas: Atlas) -> None:
    edges = [
        e
        for e in atlas.edges()
        if e["map"] == "stab_classical"
        and any(p["property"] == "iso" for p in e["props"])
    ]
    assert len(edges) >= 30


def test_transport_fills_stable_negative_stem(table: Table) -> None:
    # pi^s_{-1} = 0 has its own classical rule since 2026-12-07 (classical_stable_vanishing), so the
    # transport that used to fill it is not needed there; it still fills negative C2 stems
    c = pick(table, "classical_stable", {}, {"k": -1}, "sections", "integral")
    assert c.origin == "rule_vanishing" and c.zero
    c = pick(table, "c2_stable", {}, {"s": -5, "w": -9}, "sections", "C2")
    assert c.origin == "transport" and c.zero


def test_transforms() -> None:
    assert transform(
        "real_betti",
        "motivic_unstable",
        "classical_unstable",
        {"p": 2, "q": 1},
        {"a": 3, "b": 2},
    ) == ({"n": 1}, {"i": 1})
    assert transform(
        "stabilization",
        "classical_unstable",
        "classical_stable",
        {"n": 5},
        {"i": 8},
    ) == ({}, {"k": 3})
    assert (
        transform(
            "complex_betti",
            "motivic_unstable",
            "classical_stable",
            {"p": 2, "q": 1},
            {"a": 3, "b": 2},
        )
        is None
    )
    assert (
        KINDS["c2_unstable"].group_tex({"p": 2, "q": 1}, {"a": 3, "b": 2})
        == "\\pi^{C_2}_{1+2\\sigma}(S^{1+\\sigma})"
    )


def test_an_etale_value_against_its_completion_is_checked() -> None:
    """W065 also compares an étale cell with the completion of its classical cell."""
    from atlas.checks import check_maps_agree

    plain: dict[str, Any] = to_plain(load_rt(ATLAS))
    assert check_maps_agree(Atlas(plain)) == []
    fam = next(f for f in plain["families"] if f["id"] == "etale_s1_aspherical")
    fam["value"] = {"latex": r"\mathbb{Z}_\ell", "plain": "Z_l"}
    found = check_maps_agree(Atlas(plain))
    assert found and {f.code for f in found} == {"W065"}
    assert "ℓ-completion by bousfield_kan_completion" in found[0].message


def test_hopf_splitting_agrees_with_the_tables(atlas: Atlas) -> None:
    """The cells the note `hopf_fibration_splittings` checked by hand: each integral value of
    pi_i(S^4), 6 <= i <= 26, and pi_i(S^8), 26 <= i <= 30, is the sum of its two summands
    (SPEC §2.4.2); the rule finds no conflict and fills only cells without a value."""
    from atlas.checks import check_direct_sums, compare_values

    base = atlas.resolve(atlas.base_candidates())
    r = atlas.rules["hopf_splitting_s4_s8"]
    hand = [(4, i) for i in range(6, 27)] + [(8, i) for i in range(26, 31)]
    for n, i in hand:
        t, s = {"n": n}, {"i": i}
        have = atlas.group_value(
            base, "classical_unstable", cell_key(t, s), "integral"
        )
        assert have and not have["cand"].localization, (n, i)
        d = atlas.direct_sum(r, atlas.summand_cells(r, t, s), "integral", base)
        assert d is not None and d["localization"] is None, (n, i)
        how = compare_values(
            atlas,
            atlas.plain_term(have["plain"]),
            have["plain"],
            d["term"],
            d["plain"],
        )
        assert how == "equal", (n, i, have["plain"], d["plain"])
    assert check_direct_sums(atlas) == []
    derived = [c for c in atlas.candidates() if c.origin_id == r["id"]]

    def free(c: Any) -> bool:
        # no value there, or only a rationalized one (Serre's, SPEC §13.20), which does not block the rule
        gv = atlas.group_value(base, c.atlas, c.key, "integral")
        return (
            gv is None
            or (gv["cand"].localization or {}).get("kind") == "rationalization"
        )

    assert derived and all(free(c) for c in derived)
