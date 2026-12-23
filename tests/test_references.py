"""What a reference says of itself (SPEC §13.49): the mathematics and what was read, not how the copy came to us."""

import re
from pathlib import Path

import yaml

ROOT = Path(__file__).resolve().parents[1]
REFS = yaml.load(
    (ROOT / "data" / "atlas.yaml").read_text(encoding="utf-8"),
    Loader=yaml.CSafeLoader,
)["references"]
INTERNAL = re.compile(
    r"Konrad|sha-?256|campaign|merger|lead (record|list|file)|Crossref|text layer|page image",
    re.I,
)


def test_no_internal_provenance_in_the_text_of_a_reference() -> None:
    bad = {
        (r["id"], k): m.group(0)
        for r in REFS
        for k in ("contains", "notation", "read", "note")
        if (m := INTERNAL.search(r.get(k) or ""))
    }
    assert not bad


def test_a_work_not_seen_does_not_claim_to_be_read() -> None:
    assert all(
        (r.get("read") or "").startswith("Not read")
        for r in REFS
        if "not_seen" in r
    )


def test_an_article_with_an_arxiv_number_or_doi_names_its_journal() -> None:
    assert not [
        r["id"] for r in REFS if r["type"] == "article" and not r.get("venue")
    ]
