"""sync_lean_stubs: ownership of proofs, drift, orphans, and the axiom classifier."""

from __future__ import annotations

import shutil

import pytest
import sync_lean_stubs as S
from atlas.loader import load_rt, to_plain
from atlas.model import Atlas
from conftest import ATLAS, ROOT


@pytest.fixture
def repo(tmp_path, monkeypatch):
    shutil.copytree(
        ROOT / "lean",
        tmp_path / "lean",
        ignore=shutil.ignore_patterns(".lake", "AtlasAudit.lean"),
    )
    monkeypatch.setattr(S, "ROOT", tmp_path)
    monkeypatch.setattr(S, "LEAN", tmp_path / "lean")
    monkeypatch.setattr(S, "ROOT_FILE", tmp_path / "lean" / "MotivicAtlas.lean")
    return tmp_path


def atlas(mutate=None):
    plain = to_plain(load_rt(ATLAS))
    if mutate:
        mutate(plain)
    return Atlas(plain)


def apply(files):
    for p, t in files.items():
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(t)


def test_repo_is_in_sync(repo):
    files, drift, errors = S.plan(atlas(), force=False)
    assert (drift, errors) == ([], [])
    assert all(p.read_text() == t for p, t in files.items())


def retitle(plain):
    for e in plain["entries"]:
        if e["id"] == "pi_3_2_of_s_2_1":
            e["title"] = "Renamed"


def test_header_drift_is_rewritten_when_proof_is_sorry(repo):
    files, drift, errors = S.plan(atlas(retitle), force=False)
    assert errors == [] and any("header drifted" in d for d in drift)
    apply(files)
    assert (
        "Renamed"
        in (repo / "lean/MotivicAtlas/Unstable/S_2_1.lean").read_text()
    )


def test_human_proof_is_never_overwritten(repo):
    f = repo / "lean/MotivicAtlas/Unstable/S_2_1.lean"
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


def test_orphan_block_is_an_error(repo):
    def drop(plain):
        for e in plain["entries"]:
            if e["id"] == "pi_5_3_of_s_3_2_c":
                e["lean"] = {"status": "none"}

    _, _, errors = S.plan(atlas(drop), force=False)
    assert any("pi_5_3_of_s_3_2_c" in e and "no entry" in e for e in errors)


def test_missing_declaration_is_generated(repo):
    f = repo / "lean/MotivicAtlas/Unstable/S_3_2.lean"
    f.unlink()
    files, drift, _ = S.plan(atlas(), force=False)
    assert any("file missing" in d for d in drift)
    apply(files)
    assert "theorem pi_6_4_of_s_3_2_c" in f.read_text()


@pytest.mark.parametrize(
    "axioms,expected",
    [
        (["propext", "sorryAx", "MotivicAtlas.GW"], "sorry"),
        (["propext", "MotivicAtlas.GW"], "proved modulo placeholders"),
        (["propext", "Classical.choice", "Quot.sound"], "proved"),
        (["propext", "Evil.axiom"], "foreign axioms"),
    ],
)
def test_classify(axioms, expected):
    assert S.classify(axioms, {"MotivicAtlas.GW"})[0] == expected
