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
    assert (
        pick(
            table, "motivic_unstable", *mot(3, 2, 2, 2), "sheaf", "Spec_Z"
        ).latex
        == "?"
    )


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
    c = pick(table, "classical_stable", {}, {"k": -1}, "sections", "integral")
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
