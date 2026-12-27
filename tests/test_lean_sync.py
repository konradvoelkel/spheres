"""sync_lean_stubs: ownership of proofs, drift, orphans, and the axiom classifier."""

from __future__ import annotations

import shutil
from collections.abc import Callable
from pathlib import Path
from typing import Any

import pytest
import sync_lean_stubs as S
from atlas import lean
from conftest import ROOT, real_plain


@pytest.fixture
def repo(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> Path:
    shutil.copytree(
        ROOT / "lean",
        tmp_path / "lean",
        ignore=shutil.ignore_patterns(".lake", "AtlasAudit.lean"),
    )
    monkeypatch.setattr(S, "ROOT", tmp_path)
    return tmp_path


def atlas(
    mutate: Callable[[dict[str, Any]], None] | None = None,
) -> dict[str, Any]:
    plain = real_plain()
    if mutate:
        mutate(plain)
    return plain


def apply(files: dict[Path, str]) -> None:
    for p, t in files.items():
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(t)


def test_repo_is_in_sync(repo: Path) -> None:
    files, drift, errors = S.plan(atlas(), force=False)
    assert (drift, errors) == ([], [])
    assert all(p.read_text() == t for p, t in files.items())


def retitle(plain: dict[str, Any]) -> None:
    for e in plain["entries"]:
        if e["id"] == "pi_3_2_of_s_2_1":
            e["title"] = "Renamed"


def test_header_drift_is_rewritten_when_proof_is_sorry(repo: Path) -> None:
    files, drift, errors = S.plan(atlas(retitle), force=False)
    assert errors == [] and any("header drifted" in d for d in drift)
    apply(files)
    assert (
        "Renamed"
        in (repo / "lean/AtlasOfSpheres/Unstable/S_2_1.lean").read_text()
    )


def test_human_proof_is_never_overwritten(repo: Path) -> None:
    f = repo / "lean/AtlasOfSpheres/Unstable/S_2_1.lean"
    f.write_text(
        f.read_text().replace(
            "(human-owned below this line)\n  sorry",
            "(human-owned below this line)\n  exact my_proof",
        )
    )
    _, _, errors = S.plan(atlas(retitle), force=False)
    assert any("human-edited" in e for e in errors)
    files, _, errors = S.plan(atlas(retitle), force=True)
    assert errors == []
    apply(files)
    text = f.read_text()
    assert "Renamed" in text and "exact my_proof" in text


def test_orphan_block_is_an_error(repo: Path) -> None:
    def drop(plain: dict[str, Any]) -> None:
        plain["entries"] = [
            e for e in plain["entries"] if e["id"] != "pi_5_3_of_s_3_2_c"
        ]

    _, _, errors = S.plan(atlas(drop), force=False)
    assert any("pi_5_3_of_s_3_2_c" in e and "no item" in e for e in errors)


def test_a_block_that_stands_twice_is_an_error(repo: Path) -> None:
    """Git put one block into a file twice when it merged two branches (2026-12-27); Lean says so after minutes."""
    f = repo / "lean/AtlasOfSpheres/Unstable/S_2_1.lean"
    text = f.read_text()
    block = next(lean.MARKER_BLOCK.finditer(text))
    f.write_text(text.replace(block[0], f"{block[0]}\n{block[0]}"))
    _, _, errors = S.plan(atlas(), force=False)
    assert [e for e in errors if "stands there 2 times" in e] == errors != []


def test_every_item_kind_has_statements(repo: Path) -> None:
    files, _, _ = S.plan(atlas(), force=False)
    text = "".join(files.values())
    for decl in (
        "theorem toda_unstable_table.n3_i5",  # a table cell, mathlib's π_
        "theorem morel_line",  # a family
        "theorem morel_vanishing",  # a rule
        "theorem freudenthal_iso",  # a map rule
        "theorem araki_iriye_low_stems.",  # the C₂ atlas
    ):
        assert decl in text, decl
    assert "Additive (SpherePi 3 5) ≃+ ZMod 2" in text


def test_tracked_entry_without_statement_is_an_error(repo: Path) -> None:
    def spoil(plain: dict[str, Any]) -> None:
        for e in plain["entries"]:
            if e["id"] == "pi_5_3_of_s_3_2_c":
                e["value"] = {"latex": "X", "plain": "nobody named it"}
                del e["lean"]["statement"]

    _, _, errors = S.plan(atlas(spoil), force=False)
    assert any("pi_5_3_of_s_3_2_c" in e for e in errors)


def test_missing_declaration_is_generated(repo: Path) -> None:
    f = repo / "lean/AtlasOfSpheres/Unstable/S_3_2.lean"
    f.unlink()
    files, drift, _ = S.plan(atlas(), force=False)
    assert any("file missing" in d for d in drift)
    apply(files)
    assert "theorem pi_6_4_of_s_3_2_c" in f.read_text()


@pytest.mark.parametrize(
    "axioms,expected",
    [
        (["propext", "sorryAx", "AtlasOfSpheres.GW"], "sorry"),
        (["propext", "AtlasOfSpheres.GW"], "proved modulo placeholders"),
        (["propext", "Classical.choice", "Quot.sound"], "proved"),
        (["propext", "Evil.axiom"], "foreign axioms"),
    ],
)
def test_classify(axioms: list[str], expected: str) -> None:
    assert S.classify(axioms, {"AtlasOfSpheres.GW"})[0] == expected


def test_generated_files_import_the_interface_of_their_atlas() -> None:
    """A generated file imports only its atlas's notions, so that work on one atlas rebuilds no other."""
    lean = S.ROOT / "lean" / "AtlasOfSpheres"
    generated = [
        p
        for p in sorted(lean.rglob("*.lean"))
        if "ATLAS-STUB-BEGIN" in p.read_text(encoding="utf-8")
    ]
    assert len(generated) >= 40
    for p in generated:
        rel = p.relative_to(S.ROOT).as_posix()
        first = p.read_text(encoding="utf-8").split("\n", 1)[0]
        assert first == f"import {S.interface_module(rel)}", rel
        assert (
            lean
            / "Interface"
            / (S.interface_module(rel).rsplit(".", 1)[1] + ".lean")
        ).exists()
