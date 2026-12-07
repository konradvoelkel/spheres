from __future__ import annotations

import copy
import json
import sys
from collections.abc import Callable
from pathlib import Path
from typing import Any

import pytest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))

SCHEMA = ROOT / "schema" / "atlas.schema.json"
ATLAS = ROOT / "data" / "atlas.yaml"

CHECKED = {"level": "citation_checked", "by": "test", "date": "2026-12-04"}

# Variables with which git finds a repository. Git hooks may export some of them (GIT_DIR); a test that
# then runs git in a temporary directory without naming it (`git init`, `git commit` with cwd=tmp) works
# on the checkout's own repository instead, and `git init --bare` there makes it bare. No test sees them.
GIT_REPO_VARS = (
    "GIT_DIR",
    "GIT_WORK_TREE",
    "GIT_INDEX_FILE",
    "GIT_COMMON_DIR",
    "GIT_OBJECT_DIRECTORY",
    "GIT_ALTERNATE_OBJECT_DIRECTORIES",
    "GIT_NAMESPACE",
    "GIT_PREFIX",
    "GIT_QUARANTINE_PATH",
)


@pytest.fixture(autouse=True)
def _no_outer_git_repository(monkeypatch: pytest.MonkeyPatch) -> None:
    for name in GIT_REPO_VARS:
        monkeypatch.delenv(name, raising=False)


MINIMAL: dict[str, Any] = {
    "schema_version": 2,
    "conventions_version": 2,
    "title": "fixture",
    "license": {"data": "CC-BY-4.0", "code": "MIT"},
    "atlases": [
        {
            "id": "mot",
            "label": "motivic",
            "kind": "motivic_unstable",
            "path": "mot",
            "bases": ["perfect_field", "C"],
            "display": {"p_max": 6, "q_max": 3, "m_max": 2, "t_max": 2},
            "default_target": {"p": 3, "q": 2},
        },
        {
            "id": "cl",
            "label": "classical",
            "kind": "classical_unstable",
            "path": "cl",
            "bases": ["integral"],
            "display": {"n_max": 6, "k_min": -1, "k_max": 4},
        },
        {
            "id": "cls",
            "label": "stable",
            "kind": "classical_stable",
            "path": "cls",
            "bases": ["integral"],
            "display": {"k_min": -1, "k_max": 4},
        },
    ],
    "vocabularies": {
        "bases": [
            {
                "id": "perfect_field",
                "label": "k",
                "symbol": "k",
                "properties": ["field", "perfect"],
            },
            {
                "id": "C",
                "label": "C",
                "symbol": "\\mathbb{C}",
                "properties": [
                    "field",
                    "perfect",
                    "char_0",
                    "complex_embedding",
                ],
                "specializes": ["perfect_field"],
            },
            {
                "id": "integral",
                "label": "spaces",
                "symbol": "",
                "properties": ["integral"],
            },
        ],
        "requirements": [
            {
                "id": "char_ne_2",
                "label": "char != 2",
                "satisfied_by": ["char_0"],
            }
        ],
        "technique_categories": [{"id": "foundations", "label": "Foundations"}],
        "techniques": [
            {"id": "hurewicz", "label": "Hurewicz", "category": "foundations"}
        ],
        "maps": [
            {
                "id": "cx",
                "label": "complex",
                "kind": "complex_betti",
                "from": "mot",
                "to": "cl",
                "requires_property": "complex_embedding",
                "to_base": "integral",
                "citations": [],
                "verification": {"level": "unverified"},
            },
            {
                "id": "st",
                "label": "suspension",
                "kind": "stabilization",
                "from": "cl",
                "to": "cls",
                "requires_property": None,
                "to_base": "integral",
                "citations": [],
                "verification": {"level": "unverified"},
            },
        ],
        "sheaves": [
            {
                "id": "KMW",
                "latex": "\\KMW_{#}",
                "plain": "K^MW_#",
                "indexed": True,
                "normalize": [
                    {"when": "n == 0", "to": "GW"},
                    {"when": "n < 0", "to": "W"},
                ],
            },
            {"id": "GW", "latex": "\\GW", "plain": "GW", "indexed": False},
            {"id": "W", "latex": "\\W", "plain": "W", "indexed": False},
        ],
    },
    "references": [
        {
            "id": "Ref1",
            "type": "book",
            "authors": ["A"],
            "title": "T",
            "year": 2000,
        }
    ],
    "rules": [
        {
            "id": "vanish",
            "atlas": "mot",
            "title": "vanishing",
            "kind": "vanishing",
            "where": "m < 0",
            "base": {"id": "perfect_field"},
            "status": "proved",
            "statement": "s",
            "techniques": [],
            "citations": [{"ref": "Ref1", "locator": "Thm 1"}],
            "verification": dict(CHECKED),
            "added": "2026-12-04",
        },
    ],
    "map_rules": [
        {
            "id": "freud",
            "title": "Freudenthal",
            "map": "st",
            "where": "i < 2*n - 1",
            "property": "iso",
            "base": {"id": "integral"},
            "status": "proved",
            "statement": "s",
            "citations": [{"ref": "Ref1", "locator": "Cor 4"}],
            "verification": dict(CHECKED),
            "added": "2026-12-04",
        },
    ],
    "families": [
        {
            "id": "line",
            "atlas": "mot",
            "title": "line",
            "params": ["s", "q", "b"],
            "where": "s >= 2 and q >= 1 and b >= 0",
            "target": {"p": "s + q", "q": "q"},
            "source": {"a": "s + b", "b": "b"},
            "base": {"id": "perfect_field"},
            "level": "sheaf",
            "group_kind": "abelian",
            "status": "proved",
            "value": {"sheaf": "KMW", "index": "q - b"},
            "statement": "s",
            "techniques": [{"id": "hurewicz", "role": "primary"}],
            "citations": [{"ref": "Ref1", "locator": "Thm 2"}],
            "verification": dict(CHECKED),
            "added": "2026-12-04",
        },
    ],
    "tables": [
        {
            "id": "tab",
            "atlas": "cl",
            "title": "table",
            "base": {"id": "integral"},
            "level": "sections",
            "status": "proved",
            "statement": "s",
            "techniques": [],
            "citations": [{"ref": "Ref1", "locator": "p. 1"}],
            "verification": dict(CHECKED),
            "added": "2026-12-04",
            "cells": [
                {
                    "target": {"n": 3},
                    "source": {"i": 3},
                    "value": {"latex": "\\mathbb{Z}", "plain": "Z"},
                },
                {
                    "target": {"n": 4},
                    "source": {"i": 5},
                    "value": {"latex": "\\mathbb{Z}/2", "plain": "Z/2"},
                },
            ],
        },
    ],
    "entries": [
        {
            "id": "deg",
            "atlas": "mot",
            "title": "degree",
            "target": {"p": 3, "q": 2},
            "source": {"a": 3, "b": 2},
            "base": {"id": "perfect_field"},
            "level": "sections",
            "group_kind": "abelian",
            "regime": "unstable",
            "status": "proved",
            "value": {"sheaf": "GW"},
            "statement": "s",
            "techniques": [{"id": "hurewicz", "role": "primary"}],
            "citations": [{"ref": "Ref1", "locator": "Cor 3"}],
            "implications": [{"via": "cx", "at_base": "C", "property": "iso"}],
            "verification": dict(CHECKED),
            "lean": {
                "status": "stub",
                "declaration": "AtlasOfSpheres.Unstable.deg",
                "mathlib_targets": ["gw"],
            },
            "added": "2026-12-04",
        },
    ],
}


def minimal() -> dict[str, Any]:
    return copy.deepcopy(MINIMAL)


def run_validate(data: dict[str, Any] | str, tmp_path: Path) -> list[str]:
    """Write data (dict as JSON, which is YAML) and return the finding codes."""
    from validate_atlas import validate

    f = tmp_path / "atlas.yaml"
    f.write_text(
        data
        if isinstance(data, str)
        else json.dumps(data, ensure_ascii=False, indent=1),
        encoding="utf-8",
    )
    found, _, _ = validate(f, SCHEMA)
    return [x.code for x in found]


ValidateCodes = Callable[[dict[str, Any] | str], list[str]]


@pytest.fixture
def validate_codes(tmp_path: Path) -> ValidateCodes:
    return lambda data: run_validate(data, tmp_path)
