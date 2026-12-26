"""The local PDF library (scripts/literature/pdf_library.py): synthetic files, no PDF reader and no real paper."""

from __future__ import annotations

import json
from pathlib import Path
from typing import Any

import pytest
from literature import pdf_library, shelf
from ruamel.yaml import YAML

PREPRINT = {
    "id": "DoeRoe2020",
    "authors": ["Jane Doe", "Richard Roe"],
    "title": r"The $\mathbb{Z}/2$-equivariant stems: an example",
    "year": 2020,
    "arxiv": "2001.00001",
    "note": "Read as arXiv:2001.00001v2.",
}
PAPER = {
    "id": "Moe1950",
    "authors": ["Mary Moe"],
    "title": "Homotopy groups of made-up spheres",
    "year": 1950,
}
LETTER = {
    "id": "PoeLetter",
    "authors": ["Pat Poe"],
    "title": "Personal communication",
    "year": 2026,
}
REFS: list[dict[str, Any]] = [PREPRINT, PAPER, LETTER]


def fake_read(path: Path) -> dict[str, Any] | None:
    """A 'PDF' of these tests is its first pages as text."""
    text = path.read_text(encoding="utf-8")
    if text.startswith("<html>"):
        return None
    facts = {"kind": "pdf", "pages": 2, "title": "", "ocr": False}
    return {**facts, "text": text}


def facts(text: str, name: str = "a.pdf") -> dict[str, Any]:
    return {
        "kind": "pdf",
        "pages": 2,
        "title": "",
        "text": text,
        "ocr": False,
        "paths": {f"/papers/{name}": [1, 1]},
    }


@pytest.fixture
def place(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> Path:
    """An atlas of three references, a source folder with papers, and an empty library."""
    monkeypatch.setattr(shelf, "read_file", fake_read)
    papers, library = tmp_path / "papers", tmp_path / "library"
    papers.mkdir()
    library.mkdir()
    first = "The Z/2-equivariant stems: an example\nJane Doe, Richard Roe\n"
    for name, text in {
        "v1.pdf": first + "arXiv:2001.00001v1 [math.AT]",
        "v2.pdf": first + "arXiv:2001.00001v2 [math.AT]",
        "v3.pdf": first + "arXiv:2001.00001v3 [math.AT]",
        "scan.pdf": "Homotopy groups of made-up spheres\nMary Moe\n1950",
        "saved-page.pdf": "<html>",
        "seen.pdf": "A campaign paper on the stable stems\nAnn Example",
        "fresh.pdf": "Stable stems nobody has looked at\nSam Sample",
        "cooking.pdf": "A hundred soups\nSam Sample",
        "my-talk.pdf": "Stable stems for everybody, a talk",
    }.items():
        (papers / name).write_text(text, encoding="utf-8")
    campaign = tmp_path / "papers.jsonl"
    record = {
        "id": "ref-example",
        "title": "A campaign paper on the stable stems",
        "authors": ["Ann Example"],
        "year": 2001,
        "state": "unavailable",
        "relevance": "high",
    }
    campaign.write_text(json.dumps(record) + "\n", encoding="utf-8")
    atlas = {
        "references": REFS,
        "entries": [
            {"id": "e1", "evidence": [{"ref": "Moe1950"}]},
            {"id": "e2", "text": "as `DoeRoe2020` shows"},
        ],
    }
    save(tmp_path / "atlas.yaml", atlas)
    save(
        library / "settings.yaml",
        {
            "sources": [str(papers)],
            "campaign": str(campaign),
            "not_literature": ["-talk"],
        },
    )
    return tmp_path


def save(path: Path, data: Any) -> None:
    with path.open("w", encoding="utf-8") as f:
        YAML(typ="safe").dump(data, f)


def run(place: Path, *flags: str) -> None:
    atlas = ["--atlas", str(place / "atlas.yaml")]
    assert pdf_library.main([str(place / "library"), *atlas, *flags]) == 0


def index(place: Path) -> dict[str, dict[str, Any]]:
    data = json.loads((place / "library" / "index.json").read_text("utf-8"))
    return {r["key"]: r for r in data["works"]}


def choose_all(place: Path) -> None:
    sha = shelf.sha256(place / "papers" / "scan.pdf")
    save(
        place / "library" / "choices.yaml",
        {
            "Moe1950": {"sha256": sha[:16], "note": "a scan"},
            "PoeLetter": {"none": "personal"},
        },
    )


def test_file_names() -> None:
    assert shelf.file_name(PREPRINT, ".pdf") == (
        "Doe, Roe 2020 - The Z-2-equivariant stems - an example [DoeRoe2020].pdf"
    )
    many = {
        **PAPER,
        "authors": ["A One", "B Two", "C Three", "D Four"],
        "title": "Über $\\pi_n(S^3)$ / " + "word " * 40,
    }
    name = shelf.file_name(many, ".djvu", "correction of 1951")
    assert name.startswith("One et al. 1950 - ")
    assert name.endswith("[Moe1950, correction of 1951].djvu")
    assert name.isascii() and "/" not in name and len(name) < 200


def test_an_arxiv_number_alone_does_not_identify_a_file() -> None:
    other = facts("Another title\nAnother author\narXiv:2001.00001v2")
    assert shelf.match_arxiv(PREPRINT, {"0" * 64: other}) is None


def test_the_version_read_is_the_reference_s_own() -> None:
    assert shelf.version_read(PREPRINT) == "v2"
    quoted = "Bibliography from arXiv:2002.00002v4."
    assert shelf.version_read({**PAPER, "note": quoted}) == ""
    both = f"{quoted} Read as arXiv v1."
    assert shelf.version_read({**PREPRINT, "note": both}) == "v1"
    read = {k: v for k, v in PREPRINT.items() if k != "note"} | {
        "read": "Read as arXiv v3."
    }
    assert shelf.version_read(read) == "v3"


def test_opens_with_needs_title_and_author_at_the_top() -> None:
    title = PAPER["title"]
    assert shelf.opens_with(facts(f"{title}\nMary Moe"), PAPER)
    assert not shelf.opens_with(facts(f"{title}\nSomebody else"), PAPER)
    cited_late = "x" * 600 + f"{title}, Mary Moe"
    assert not shelf.opens_with(facts(cited_late), PAPER)


def test_a_dry_run_changes_nothing(
    place: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    before = sorted(p.name for p in (place / "library").iterdir())
    run(place)
    out = capsys.readouterr().out
    assert "new: Doe, Roe 2020" in out
    # without a line in choices.yaml the scan is only suggested
    assert "no file: Moe1950; could be:" in out and "scan.pdf" in out
    assert sorted(p.name for p in (place / "library").iterdir()) == before


def test_copies_the_version_read_and_writes_the_index(place: Path) -> None:
    choose_all(place)
    papers = {p.name: p.read_bytes() for p in (place / "papers").iterdir()}
    run(place, "--write")
    rows = index(place)
    preprint = rows["DoeRoe2020"]
    assert preprint["version"] == "arXiv v2"  # not the newest
    assert preprint["copied_from"].endswith("v2.pdf")
    assert preprint["cited_by"] == ["entries/e2"]
    assert rows["Moe1950"]["cited_by"] == ["entries/e1"]
    assert rows["PoeLetter"]["file"] is None
    for r in rows.values():
        if r["file"]:
            copy = place / "library" / r["file"]
            assert shelf.sha256(copy) == r["sha256"]
    page = (place / "library" / "INDEX.md").read_text("utf-8")
    assert "3 works, 2 with a file here, 1 without" in page
    # the places the files come from are as before
    after = {p.name: p.read_bytes() for p in (place / "papers").iterdir()}
    assert after == papers


def test_a_second_run_has_nothing_to_do(
    place: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    choose_all(place)
    run(place, "--write")
    capsys.readouterr()
    run(place, "--write")
    assert capsys.readouterr().out.startswith("3 cited works: 2 with a file")


def test_a_replaced_file_is_kept(place: Path) -> None:
    choose_all(place)
    run(place, "--write")
    old = index(place)["Moe1950"]
    better = place / "papers" / "better.pdf"
    better.write_text(f"{PAPER['title']}\nMary Moe\nclean", encoding="utf-8")
    save(
        place / "library" / "choices.yaml",
        {"Moe1950": {"sha256": shelf.sha256(better)}},
    )
    run(place, "--write")
    new = index(place)["Moe1950"]
    assert new["file"] == old["file"] and new["sha256"] != old["sha256"]
    (kept,) = (place / "library" / "superseded").iterdir()
    assert shelf.sha256(kept) == old["sha256"]


def test_groups_of_the_other_papers(place: Path) -> None:
    choose_all(place)
    fresh = shelf.sha256(place / "papers" / "fresh.pdf")[:16]
    save(
        place / "library" / "judgements.yaml",
        {fresh: {"group": "new", "rank": 1, "why": "gives a new value"}},
    )
    run(place, "--write")
    data = json.loads(
        (place / "library" / "not-in-atlas.json").read_text("utf-8")
    )
    group = {
        Path(p).name: r["group"] for r in data["works"] for p in r["paths"]
    }
    assert group == {
        "v1.pdf": "cited",
        "v3.pdf": "cited",
        "seen.pdf": "campaign",
        "fresh.pdf": "new",
        "cooking.pdf": "off",
        "my-talk.pdf": "not_literature",
    }
    page = (place / "library" / "NOT-IN-ATLAS.md").read_text("utf-8")
    assert "| 1 | " in page and "gives a new value" in page
    assert "Triaged but not read, although a file is here (1)" in page


def test_refuses_a_folder_in_a_checkout(place: Path) -> None:
    (place / ".git").mkdir()
    with pytest.raises(SystemExit, match="git checkout"):
        run(place, "--write")
    assert not (place / "library" / "index.json").exists()


def test_a_short_checksum_is_refused(place: Path) -> None:
    save(place / "library" / "choices.yaml", {"Moe1950": {"sha256": "abc123"}})
    with pytest.raises(SystemExit, match="ambiguous"):
        run(place)
