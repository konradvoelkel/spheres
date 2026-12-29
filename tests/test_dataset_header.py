"""atlas.json names its build (release, commit, build date) and the bundle carries the citation from
CITATION.cff (UX review 2026-12-06: per-object citation, release info in the data)."""

from __future__ import annotations

import json
from pathlib import Path

from conftest import ROOT, SCHEMA, minimal
from jsonschema import Draft202012Validator


def test_header_from_the_version_without_the_wall_clock() -> None:
    from build_browser_data import dataset_header

    v = {
        "release": "v1.0.0+3",
        "commit": "abcdef012345",
        "date": "2026-12-06",
        "dirty": False,
    }
    assert dataset_header(v) == {
        "release": "v1.0.0+3",
        "commit": "abcdef012345",
        "built": "2026-12-06",
    }
    # before the first release; uncommitted changes say so, as the footer does
    v = {"release": None, "commit": "abcdef012345", "date": "", "dirty": True}
    assert dataset_header(v) == {
        "release": None,
        "commit": "abcdef012345+dirty",
        "built": None,
    }


def test_citation_comes_from_citation_cff(tmp_path: Path) -> None:
    from build_browser_data import cff_citation

    c = cff_citation()
    assert c["title"] == "Atlas of Spheres"
    assert c["authors"][0] == {
        "family": "Völkel",
        "given": "Konrad",
        "orcid": "https://orcid.org/0000-0002-4144-4199",
    }
    assert c["url"].startswith("https://")
    assert "doi" not in c  # until M14
    # a DOI added to CITATION.cff reaches every citation on the site
    f = tmp_path / "CITATION.cff"
    f.write_text(
        (ROOT / "CITATION.cff").read_text(encoding="utf-8")
        + 'doi: "10.5281/zenodo.1"\n',
        encoding="utf-8",
    )
    assert cff_citation(f)["doi"] == "10.5281/zenodo.1"


def test_atlas_json_starts_with_the_build_and_validates(tmp_path: Path) -> None:
    import build_browser_data as B

    src = tmp_path / "atlas.yaml"
    src.write_text(json.dumps(minimal(), ensure_ascii=False), encoding="utf-8")
    out = tmp_path / "atlas-bundle.json"
    assert B.main([str(src), str(out)]) == 0
    plain = json.loads((tmp_path / "atlas.json").read_text(encoding="utf-8"))
    assert list(plain)[:3] == ["release", "commit", "built"]
    bundle = json.loads(out.read_text(encoding="utf-8"))
    v = bundle["version"]
    assert plain["built"] == (v["date"] or None)  # the commit date, not today
    assert plain["commit"].startswith(v["commit"])
    assert bundle["citation"]["title"] == "Atlas of Spheres"
    # a person and the group of contributors (Konrad, 2026-12-23)
    assert [
        (a["given"], a["family"]) for a in bundle["citation"]["authors"]
    ] == [
        ("Konrad", "Völkel"),
        ("", "The Atlas of Spheres Contributors"),
    ]
    # the published schema (dist/data/atlas.schema.json) accepts the published data
    schema = json.loads(SCHEMA.read_text(encoding="utf-8"))
    errors = list(Draft202012Validator(schema).iter_errors(plain))
    assert errors == []
