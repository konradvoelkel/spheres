from __future__ import annotations

import copy
import fcntl
import functools
import hashlib
import json
import os
import pickle
import sys
from collections import Counter
from collections.abc import Callable
from pathlib import Path
from typing import TYPE_CHECKING, Any

import pytest

if TYPE_CHECKING:
    from atlas.candidates import Table
    from atlas.model import Atlas

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))

SCHEMA = ROOT / "schema" / "atlas.schema.json"
ATLAS = ROOT / "data" / "atlas.yaml"

# ---- the real atlas, parsed and resolved once for all test workers ----
# Parsing data/atlas.yaml takes about 3 s and resolving its candidates about 11 s; pytest-xdist runs
# 16 workers, each importing every test module, and five modules built the model on their own: 338
# parses in one run (2026-12-08). The results go to build/test-cache/, named by a hash of the data
# and of every script, so a change to either computes them anew; a lock makes the first worker
# compute them while the others wait. The files are ours (pickle of our own objects).
TEST_CACHE = ROOT / "build" / "test-cache"


@functools.cache
def _cache_key() -> str:
    h = hashlib.sha256()
    for p in [ATLAS, *sorted((ROOT / "scripts").rglob("*.py"))]:
        h.update(p.relative_to(ROOT).as_posix().encode() + b"\0")
        h.update(p.read_bytes() + b"\0")
    return h.hexdigest()[:16]


def _shared(name: str, make: Callable[[], Any]) -> Any:
    TEST_CACHE.mkdir(parents=True, exist_ok=True)
    f = TEST_CACHE / f"{name}-{_cache_key()}.pickle"
    with (TEST_CACHE / f"{name}.lock").open("w") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        if f.exists():
            return pickle.loads(f.read_bytes())
        obj = make()
        for old in TEST_CACHE.glob(f"{name}-*.pickle"):
            old.unlink(missing_ok=True)
        tmp = f.with_suffix(f".{os.getpid()}.tmp")
        tmp.write_bytes(pickle.dumps(obj, protocol=pickle.HIGHEST_PROTOCOL))
        tmp.replace(f)
        return obj


@functools.cache
def _real_plain() -> dict[str, Any]:
    from atlas.loader import load_plain

    plain: dict[str, Any] = _shared("plain", lambda: load_plain(ATLAS))
    return plain


def real_plain() -> dict[str, Any]:
    """data/atlas.yaml as plain data (load_plain): a fresh copy for every caller."""
    return copy.deepcopy(_real_plain())


def real_atlas() -> Atlas:
    """The model of the real atlas (atlas.model.Atlas), on a fresh copy of the data."""
    from atlas.model import Atlas

    return Atlas(real_plain())


def real_table() -> Table:
    """The real atlas's resolved cells, `Atlas.resolve(Atlas.candidates())`: a fresh copy."""
    return copy.deepcopy(_real_table())


@functools.cache
def _real_table() -> Table:
    def make() -> Table:
        a = real_atlas()
        t: Table = a.resolve(a.candidates())
        return t

    table: Table = _shared("table", make)
    return table


def real_bundle() -> dict[str, Any]:
    """The browser bundle of the real atlas (windows as in the data, no audit), built once for all workers. It is large:
    do not change it."""

    def make() -> dict[str, Any]:
        import build_browser_data as B

        return B.build(real_plain(), None)

    bundle: dict[str, Any] = _shared("bundle", make)
    return bundle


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
    "license": {"data": "CC-BY-4.0", "code": "Apache-2.0"},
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


# The atlas ids of MINIMAL renamed to those of the real atlas, so that contributions written for the
# real atlas (tests/fixtures/contribution_ok.yaml: an entry of motivic_unstable over C) apply to it.
SMALL_IDS = {
    "mot": "motivic_unstable",
    "cl": "classical_unstable",
    "cls": "classical_stable",
}


def small() -> dict[str, Any]:
    """MINIMAL with the real atlas ids: what a contribution test applies to instead of the
    real atlas (validating that takes about 11 s, this one a few milliseconds)."""
    text = json.dumps(MINIMAL)
    for a, b in SMALL_IDS.items():
        text = text.replace(f'"{a}"', f'"{b}"')
    d: dict[str, Any] = json.loads(text)
    for a in d["atlases"]:
        a["path"] = a["id"].replace("_", "-")
    return d


def small_text(d: dict[str, Any] | None = None) -> str:
    """`small()` (or `d`) as the YAML text of data/atlas.yaml."""
    import io

    from atlas.loader import yaml_rt

    buf = io.StringIO()
    yaml_rt().dump(small() if d is None else d, buf)
    return buf.getvalue()


def small_repo(dest: Path, d: dict[str, Any] | None = None) -> Path:
    """A checkout at `dest` with the small atlas (or `d`), the schema and the Lean statements
    sync_lean_stubs writes for it: what the write path and the leads runs work on."""
    import shutil

    import sync_lean_stubs

    plain = small() if d is None else d
    (dest / "data").mkdir(parents=True, exist_ok=True)
    (dest / "data" / "atlas.yaml").write_text(
        small_text(plain), encoding="utf-8"
    )
    (dest / "schema").mkdir(exist_ok=True)
    shutil.copy(SCHEMA, dest / "schema" / "atlas.schema.json")
    (dest / "lean").mkdir(exist_ok=True)
    shutil.copy(
        ROOT / "lean" / "AtlasOfSpheres.lean",
        dest / "lean" / "AtlasOfSpheres.lean",
    )
    sync_lean_stubs.generate(dest, plain)
    return dest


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


# An end-to-end test runs on the small atlas; on the real one (about 40 s each) only with WHOLE_ATLAS=1, which the nightly
# run of CI sets.
SMALL_AND_REAL = pytest.mark.parametrize(
    "real",
    [
        pytest.param(False, id="small"),
        pytest.param(
            True,
            id="real",
            marks=pytest.mark.skipif(
                os.environ.get("WHOLE_ATLAS") != "1",
                reason="the real atlas: WHOLE_ATLAS=1, every night in CI",
            ),
        ),
    ],
)


ValidateCodes = Callable[[dict[str, Any] | str], list[str]]


@pytest.fixture
def validate_codes(tmp_path: Path) -> ValidateCodes:
    return lambda data: run_validate(data, tmp_path)


# ---- CI cuts the suite in parts (TEST_SHARD=1/2, .github/workflows/ci.yml) ----
# Whole files, so that a fixture of a module is made once. The files that take seconds have their measured time (4 cores,
# 2026-12-23); the others count by their number of tests. A wrong weight costs time and never a test: every file is in one part.
SECONDS = {
    "test_atlas": 35,
    "test_service": 17,
    "test_export_cells": 31,
    "test_progress": 16,
    "test_draft_context": 15,
    "test_integral_assembly": 15,
    "test_domain": 10,
    "test_model_properties": 15,
    "test_loader": 8,
    "test_lean_report": 6,
}


def shard_of(tests_per_file: dict[str, int], parts: int) -> dict[str, int]:
    """The part (from 0) of each file: the longest first, each to the part with the least so far."""
    cost = {f: SECONDS.get(f, 0.03 * n) for f, n in tests_per_file.items()}
    load = [0.0] * parts
    out = {}
    for f in sorted(cost, key=lambda f: (-cost[f], f)):
        out[f] = load.index(min(load))
        load[out[f]] += cost[f]
    return out


def pytest_collection_modifyitems(
    config: pytest.Config, items: list[pytest.Item]
) -> None:
    if not (shard := os.environ.get("TEST_SHARD")):
        return
    part, parts = map(int, shard.split("/"))
    if not 1 <= part <= parts:
        raise pytest.UsageError(f"TEST_SHARD={shard}")
    where = shard_of(Counter(i.path.stem for i in items), parts)
    mine = [i for i in items if where[i.path.stem] == part - 1]
    config.hook.pytest_deselected(
        items=[i for i in items if where[i.path.stem] != part - 1]
    )
    items[:] = mine
