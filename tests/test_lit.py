"""The literature campaign tool (scripts/lit.py), offline: no network, a temporary campaign dir."""

from __future__ import annotations

import argparse
import json
from pathlib import Path

import lit
import pytest

ATOM = b"""<?xml version='1.0' encoding='UTF-8'?>
<feed xmlns:opensearch="http://a9.com/-/spec/opensearch/1.1/" xmlns:arxiv="http://arxiv.org/schemas/atom" xmlns="http://www.w3.org/2005/Atom">
  <opensearch:totalResults>2</opensearch:totalResults>
  <entry>
    <id>http://arxiv.org/abs/2101.00001v2</id>
    <title>A first stem
      of example spheres</title>
    <summary>We compute the 1-line of stable homotopy groups of motivic spheres.</summary>
    <published>2016-04-01T19:45:00Z</published>
    <author><name>J\xc3\xb6rg M\xc3\xbcller</name></author>
    <author><name>Ada Lovelace</name></author>
    <author><name>Ole Kristian \xc3\x98stby</name></author>
    <arxiv:doi>10.4007/example.2021.1</arxiv:doi>
    <category term="math.AT" scheme="http://arxiv.org/schemas/atom"/>
    <category term="math.AG" scheme="http://arxiv.org/schemas/atom"/>
  </entry>
  <entry>
    <id>http://arxiv.org/abs/math/0601001v3</id>
    <title>An etale example</title>
    <summary>x</summary>
    <published>2006-08-12T00:00:00Z</published>
    <author><name>Alan Turing</name></author>
    <category term="math.AT" scheme="http://arxiv.org/schemas/atom"/>
  </entry>
</feed>"""

SEEDS = """
seeds:
  - name: Jörg Müller
    arxiv_queries: ['"Müller, Jörg"']
  - name: Ada Lovelace
    aliases: [Ada Byron]
keep_categories: [math.AT]
keywords: {motivic: 15, homotopy groups of spheres: 40}
limits: {max_author_depth: 2, max_paper_depth: 3}
"""

TEXT = (
    "Introduction\nWe prove the following.\n\fTheorem 1.2. The group π4,2 (S 3,2 ) is iso-\nmorphic to Z/2 "
    "over the complex numbers, as one sees from the long exact sequence.\n\fReferences\n"
)

ENTRY = {
    "id": "lit_test_pi_4_2",
    "atlas": "motivic_unstable",
    "title": "A test entry",
    "target": {"p": 3, "q": 2},
    "source": {"a": 4, "b": 2},
    "base": {"id": "C"},
    "level": "sections",
    "group_kind": "abelian",
    "regime": "unstable",
    "status": "proved",
    "value": {"latex": "\\mathbb{Z}/2", "plain": "Z/2"},
    "statement": "A test statement.",
    "citations": [{"ref": "THIS", "locator": "Thm 1.2"}],
}


@pytest.fixture
def camp(tmp_path: Path) -> lit.Campaign:
    d = tmp_path / "lit"
    d.mkdir()
    (d / "seeds.yaml").write_text(SEEDS, encoding="utf-8")
    return lit.Campaign(d, cache=tmp_path / "cache")


def started(c: lit.Campaign, text: str = TEXT) -> dict:
    p = c.add_paper(
        title="A paper about spheres",
        authors=["Ada Lovelace", "Alan Turing"],
        year=2020,
        depth=0,
        via="author:x",
        arxiv="2001.00001",
        version="v3",
    )
    (c.cache / "text").mkdir(parents=True)
    (c.cache / "text" / "2001.00001v3.txt").write_text(text, encoding="utf-8")
    p["fetched"] = {
        "pdf": "pdf/2001.00001v3.pdf",
        "text": "text/2001.00001v3.txt",
        "sha256": "0",
        "pages": 3,
        "on": "2026-12-04",
        "source_version": "arXiv:2001.00001v3",
    }
    p["state"] = "reading"
    return p


def findings(
    c: lit.Campaign, pid: str, finds: list, cites: list | None = None
) -> None:
    (c.dir / "findings").mkdir(exist_ok=True)
    doc = {
        "paper": pid,
        "source_version": "arXiv:2001.00001v3",
        "read": {"by": "test-model", "on": "2026-12-04"},
        "summary": "Computes one group.",
        "findings": finds,
        "cites": cites or [],
    }
    (c.dir / "findings" / f"{pid}.yaml").write_text(
        json.dumps(doc), encoding="utf-8"
    )  # JSON is YAML


def finding(**kw) -> dict:
    f = {
        "id": "f1",
        "kind": "value",
        "locator": "Theorem 1.2",
        "claim": "pi_{4,2}(S^{3,2}) = Z/2 over C",
        "quote": "Theorem 1.2. The group π4,2 (S 3,2 ) is isomorphic to Z/2 over the complex numbers",
        "compare": {"result": "new"},
        "action": "propose",
        "entry": dict(ENTRY),
    }
    f.update(kw)
    return f


def test_names_and_ids():
    assert lit.split_name("Ole Kristian Østby") == ("Ole Kristian", "Østby")
    assert lit.split_name("Müller, Jörg") == ("Jörg", "Müller")
    assert lit.split_name("Ludwig van Beethoven") == ("Ludwig", "van Beethoven")
    assert (
        lit.author_slug("Jörg Müller")
        == lit.author_slug("J. Müller")
        == "muller-j"
    )
    assert lit.author_slug("Ole Kristian Østby") == "ostby-o"
    assert lit.arxiv_query_for("Alan Turing") == '"Turing, Alan"'
    assert lit.paper_id_for("math/0601001") == "arxiv-math_0601001"
    assert (
        lit.paper_id_for(
            None, "Homotopy theory of examples!", ["Emmy Noether"], 1999
        )
        == "ref-noether-1999-homotopy-theory-of-examples"
    )


def test_parse_atom():
    total, rows = lit.parse_atom(ATOM)
    assert total == 2 and len(rows) == 2
    r = rows[0]
    assert (r["arxiv"], r["version"], r["year"]) == ("2101.00001", "v2", 2016)
    assert r["title"] == "A first stem of example spheres"
    assert r["authors"][2] == "Ole Kristian Østby" and r["categories"] == [
        "math.AT",
        "math.AG",
    ]
    assert rows[1]["arxiv"] == "math/0601001"


def test_anchor_quote():
    assert (
        lit.anchor_quote(
            TEXT,
            "The group π4,2 (S 3,2 ) is isomorphic to Z/2 over the complex numbers",
        )
        == 2
    )
    assert (
        lit.anchor_quote(
            TEXT,
            "Theorem 1.2. The group ... over the complex numbers, as one sees",
        )
        == 2
    )
    assert lit.anchor_quote(TEXT, "We prove the following.") == 1
    assert (
        lit.anchor_quote(
            TEXT,
            "The group π4,2 (S 3,2 ) is isomorphic to Z/3 over the complex numbers",
        )
        is None
    )
    assert lit.anchor_quote(TEXT, "Z/2") is None  # too short to anchor anything


def test_init_and_dedupe(camp):
    lit.cmd_init(camp, None)
    assert set(camp.authors) == {"muller-j", "lovelace-a"}
    assert camp.authors["muller-j"]["queries"] == ['"Müller, Jörg"']
    assert camp.authors["lovelace-a"]["aliases"] == ["Ada Byron"]
    cited = camp.add_paper(
        title="A first stem of example spheres",
        authors=["J. Müller"],
        year=2019,
        depth=2,
        via="cited-by:arxiv-x",
    )
    assert cited["id"].startswith("ref-muller-2019-")
    found = camp.add_paper(
        title="A first  stem of example spheres",
        authors=["Jörg Müller"],
        year=2016,
        depth=0,
        via="author:muller-j",
        arxiv="2101.00001",
    )
    assert found["id"] == "arxiv-2101.00001" and len(camp.papers) == 1
    assert found["depth"] == 0 and found["via"] == [
        "cited-by:arxiv-x",
        "author:muller-j",
    ]
    assert (
        camp.add_paper(
            title="Too deep", authors=["X"], year=1, depth=4, via="v"
        )
        is None
    )
    assert camp.add_author("Somebody Else", 3, "v") is None


def test_priority_and_jobs(camp):
    lit.cmd_init(camp, None)
    js = lit.jobs(camp)
    assert [j[1] for j in js] == ["crawl", "crawl"]
    a = camp.add_paper(
        title="Homotopy groups of spheres, motivic",
        authors=["A"],
        year=1,
        depth=1,
        via="v",
        arxiv="1",
    )
    b = camp.add_paper(
        title="Something else",
        authors=["B"],
        year=1,
        depth=1,
        via="v",
        arxiv="2",
    )
    assert camp.priority(a) > camp.priority(b)
    for au in camp.authors.values():
        au["crawled"] = "2026-12-04"
    assert lit.jobs(camp)[0][1] == "triage"
    a["state"], a["relevance"] = "triaged", "high"
    b["state"], b["relevance"] = "triaged", "low"
    top = lit.jobs(camp)[0]
    assert top[1] == "read" and "arxiv-1" in top[2]


def test_check_builds_a_valid_proposal_and_queues_cites(camp):
    p = started(camp)
    cites = [
        {
            "title": "Homotopy theory of examples",
            "authors": ["Emmy Noether", "David Hilbert"],
            "year": 1999,
            "why": "A^1-homotopy foundations",
        },
        {
            "title": "The Hopf map",
            "authors": ["Ada Lovelace"],
            "year": 2001,
            "arxiv": "math/0101001",
        },
    ]
    findings(
        camp,
        p["id"],
        [
            finding(),
            finding(
                id="f2",
                kind="method",
                action="note",
                entry=None,
                compare={"result": "agrees"},
            ),
        ],
        cites,
    )
    rc = lit.cmd_check(camp, argparse.Namespace(id=p["id"]))
    assert rc == 0, p.get("check_errors")
    assert p["state"] == "checked" and p["findings"]["proposed"] == 1
    prop = (camp.dir / "proposals" / f"{p['id']}.yaml").read_text(
        encoding="utf-8"
    )
    assert (
        "LovelaceTuring2020" in prop
        and "level: unverified" in prop
        and "PDF p. 2" in prop
    )
    assert "ref-noether-1999-homotopy-theory-of-examples" in camp.papers
    assert camp.papers["arxiv-math_0101001"]["depth"] == 1
    assert {"noether-e", "hilbert-d", "lovelace-a"} <= set(camp.authors)
    assert camp.authors["noether-e"]["depth"] == 2
    log = (camp.dir / "LOG.md").read_text(encoding="utf-8")
    assert (
        "check arxiv-2001.00001: checked, 2 findings (1 proposed, 0 to draft)"
        in log
    )


def test_check_rejects_unanchored_quotes_and_verified_entries(camp):
    p = started(camp)
    e = dict(ENTRY, verification={"level": "citation_checked"})
    findings(
        camp,
        p["id"],
        [
            finding(
                quote="The group π4,2 is isomorphic to Z/7 over the complex numbers",
                entry=e,
            )
        ],
    )
    assert lit.cmd_check(camp, argparse.Namespace(id=p["id"])) == 1
    errs = " ".join(p["check_errors"])
    assert "quote: not found" in errs
    assert p["state"] == "reading"
    findings(camp, p["id"], [finding(entry=e)])
    assert lit.cmd_check(camp, argparse.Namespace(id=p["id"])) == 1
    assert "unverified entries only" in " ".join(p["check_errors"])


def test_conflicts_go_to_konrad(camp):
    p = started(camp)
    findings(
        camp,
        p["id"],
        [
            finding(
                compare={"result": "conflicts", "entries": ["x"]},
                action="propose",
            )
        ],
    )
    assert lit.cmd_check(camp, argparse.Namespace(id=p["id"])) == 1
    findings(
        camp,
        p["id"],
        [
            finding(
                compare={"result": "conflicts", "entries": ["x"]},
                action="needs_konrad",
                entry=None,
            )
        ],
    )
    assert lit.cmd_check(camp, argparse.Namespace(id=p["id"])) == 0
    assert p["state"] == "needs_konrad" and p["findings"]["needs_konrad"] == [
        "f1"
    ]


def test_proposal_that_does_not_validate_fails_check(camp):
    p = started(camp)
    findings(
        camp, p["id"], [finding(entry=dict(ENTRY, base={"id": "no_such_base"}))]
    )
    assert lit.cmd_check(camp, argparse.Namespace(id=p["id"])) == 1
    assert any(e.startswith("proposal:") for e in p["check_errors"])


def test_state_files_are_sorted_jsonl(camp):
    camp.add_paper(
        title="B", authors=["Y"], year=1, depth=0, via="v", arxiv="2"
    )
    camp.add_paper(
        title="A", authors=["X"], year=1, depth=0, via="v", arxiv="1"
    )
    camp.save()
    lines = (camp.dir / "papers.jsonl").read_text(encoding="utf-8").splitlines()
    assert [json.loads(x)["id"] for x in lines] == ["arxiv-1", "arxiv-2"]
    again = lit.Campaign(camp.dir, cache=camp.cache)
    assert again.papers.keys() == camp.papers.keys()


def test_cell_shows_values_from_families(camp, capsys):
    assert (
        lit.cmd_cell(
            camp,
            argparse.Namespace(atlas="motivic_stable", keys=["s=1", "w=0"]),
        )
        == 0
    )
    out = capsys.readouterr().out
    assert "family:rso_first_stem" in out


def test_reference_year_follows_the_journal():
    p = {
        "authors": ["Ada Lovelace"],
        "year": 2021,
        "journal_ref": "Duke Math. J. 173, no. 6 (2024), 1019-1086",
    }
    assert lit.ref_id_for(p) == "Lovelace2024"
    assert (
        lit.ref_id_for({"authors": ["Ada Lovelace"], "year": 2021})
        == "Lovelace2021"
    )
