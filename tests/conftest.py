from __future__ import annotations

import copy
import json
import sys
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))

SCHEMA = ROOT / "schema" / "atlas.schema.json"
ATLAS = ROOT / "data" / "atlas.yaml"

CHECKED = {"level": "citation_checked", "by": "test", "date": "2026-12-04"}

MINIMAL: dict = {
    "schema_version": 1,
    "conventions_version": 1,
    "title": "fixture",
    "license": {"data": "CC-BY-4.0", "code": "MIT"},
    "display": {"p_max": 6, "q_max": 3, "m_max": 2, "t_max": 2, "default_target": {"p": 3, "q": 2}},
    "vocabularies": {
        "bases": [
            {"id": "perfect_field", "label": "k", "symbol": "k", "properties": ["field", "perfect"]},
            {"id": "C", "label": "C", "symbol": "\\mathbb{C}", "properties": ["field", "perfect", "char_0", "complex_embedding"],
             "specializes": ["perfect_field"]},
        ],
        "requirements": [{"id": "char_ne_2", "label": "char != 2", "satisfied_by": ["char_0"]}],
        "technique_categories": [{"id": "foundations", "label": "Foundations"}],
        "techniques": [{"id": "hurewicz", "label": "Hurewicz", "category": "foundations"}],
        "realizations": [
            {"id": "complex_betti", "label": "complex", "requires_property": "complex_embedding", "kind": "complex_betti"},
            {"id": "stabilization", "label": "stable", "requires_property": None, "kind": "stabilization"},
        ],
        "sheaves": [
            {"id": "KMW", "latex": "\\KMW_{#}", "plain": "K^MW_#", "indexed": True,
             "normalize": [{"when": "n == 0", "to": "GW"}, {"when": "n < 0", "to": "W"}]},
            {"id": "GW", "latex": "\\GW", "plain": "GW", "indexed": False},
            {"id": "W", "latex": "\\W", "plain": "W", "indexed": False},
        ],
    },
    "references": [{"id": "Ref1", "type": "book", "authors": ["A"], "title": "T", "year": 2000}],
    "rules": [
        {"id": "vanish", "title": "vanishing", "kind": "vanishing", "where": "m < 0", "base": {"id": "perfect_field"},
         "status": "proved", "statement": "s", "techniques": [], "citations": [{"ref": "Ref1", "locator": "Thm 1"}],
         "verification": dict(CHECKED), "added": "2026-12-04"},
    ],
    "families": [
        {"id": "line", "title": "line", "params": ["s", "q", "b"], "where": "s >= 2 and q >= 1 and b >= 0",
         "target": {"p": "s + q", "q": "q"}, "source": {"a": "s + b", "b": "b"}, "base": {"id": "perfect_field"},
         "level": "sheaf", "group_kind": "abelian", "status": "proved", "value": {"sheaf": "KMW", "index": "q - b"},
         "statement": "s", "techniques": [{"id": "hurewicz", "role": "primary"}],
         "citations": [{"ref": "Ref1", "locator": "Thm 2"}], "verification": dict(CHECKED), "added": "2026-12-04"},
    ],
    "entries": [
        {"id": "deg", "title": "degree", "target": {"p": 3, "q": 2}, "source": {"a": 3, "b": 2},
         "base": {"id": "perfect_field"}, "level": "sections", "group_kind": "abelian", "regime": "unstable",
         "status": "proved", "value": {"sheaf": "GW"}, "statement": "s",
         "techniques": [{"id": "hurewicz", "role": "primary"}], "citations": [{"ref": "Ref1", "locator": "Cor 3"}],
         "implications": [{"realization": "complex_betti", "at_base": "C", "map": "iso", "target": "pi3s3"}],
         "verification": dict(CHECKED),
         "lean": {"status": "stub", "declaration": "MotivicAtlas.Unstable.deg", "mathlib_targets": ["gw"]},
         "added": "2026-12-04"},
    ],
    "external_targets": [
        {"id": "pi3s3", "kind": "classical_unstable", "coords": {"a": 3, "p": 3}, "group_latex": "\\pi_3(S^3)",
         "value_latex": "\\mathbb{Z}", "citations": [{"ref": "Ref1", "locator": "p. 1"}], "verification": dict(CHECKED)},
    ],
}


def minimal() -> dict:
    return copy.deepcopy(MINIMAL)


def run_validate(data: dict | str, tmp_path: Path) -> list[str]:
    """Write data (dict as JSON, which is YAML) and return the finding codes."""
    from validate_atlas import validate

    f = tmp_path / "atlas.yaml"
    f.write_text(data if isinstance(data, str) else json.dumps(data, ensure_ascii=False, indent=1), encoding="utf-8")
    found, _, _ = validate(f, SCHEMA)
    return [x.code for x in found]


@pytest.fixture
def validate_codes(tmp_path):
    return lambda data: run_validate(data, tmp_path)
