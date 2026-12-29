"""The literature campaign tool (scripts/lit.py), offline: no network, a temporary campaign dir."""

from __future__ import annotations

import argparse
import datetime as dt
import json
import os
import shutil
import subprocess
import tarfile
import time
import urllib.error
import urllib.request
from email.message import Message
from pathlib import Path
from typing import Any, Literal

import lit
import pytest
from conftest import real_bundle, small_repo
from literature import arxiv
from literature.backup import BACKUP_NAME, cmd_backup
from literature.campaign import Campaign, now
from literature.findings import cmd_check, ref_id_for
from literature.leads import cmd_sync_leads, known_arxiv, lead_kind, match_leads
from literature.names import (
    anchor_quote,
    arxiv_query_for,
    author_slug,
    norm_arxiv,
    paper_id_for,
    same_work,
    split_name,
    title_key,
)
from literature.notices import notice
from literature.refusals import refused
from literature.texts import fetched_text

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

ENTRY: dict[str, Any] = {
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
def camp(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> Campaign:
    # proposals are validated against the small atlas (the real one takes ~25 s a check)
    monkeypatch.setattr(
        "literature.findings.ATLAS_FILE",
        small_repo(tmp_path / "repo") / "data" / "atlas.yaml",
    )
    d = tmp_path / "lit"
    d.mkdir()
    (d / "seeds.yaml").write_text(SEEDS, encoding="utf-8")
    c = Campaign(d, cache=tmp_path / "cache")
    c.atlas_file = tmp_path / "atlas.yaml"  # none: no reference counts as done
    return c


def started(c: Campaign, text: str = TEXT) -> dict[str, Any]:
    p = c.add_paper(
        title="A paper about spheres",
        authors=["Ada Lovelace", "Alan Turing"],
        year=2020,
        depth=0,
        via="author:x",
        arxiv="2001.00001",
        version="v3",
    )
    assert p is not None, "depth 0 is within max_paper_depth"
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
    c: Campaign, pid: str, finds: list[Any], cites: list[Any] | None = None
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


def finding(**kw: Any) -> dict[str, Any]:
    f: dict[str, Any] = {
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


def test_names_and_ids() -> None:
    assert split_name("Ole Kristian Østby") == ("Ole Kristian", "Østby")
    assert split_name("Müller, Jörg") == ("Jörg", "Müller")
    assert split_name("Ludwig van Beethoven") == ("Ludwig", "van Beethoven")
    assert author_slug("Jörg Müller") == author_slug("J. Müller") == "muller-j"
    assert author_slug("Ole Kristian Østby") == "ostby-o"
    assert arxiv_query_for("Alan Turing") == '"Turing, Alan"'
    assert paper_id_for("math/0601001") == "arxiv-math_0601001"
    assert (
        paper_id_for(
            None, "Homotopy theory of examples!", ["Emmy Noether"], 1999
        )
        == "ref-noether-1999-homotopy-theory-of-examples"
    )


def test_title_key_reads_latex_and_greek() -> None:
    # the two papers that came out "unavailable" on 2026-12-05 for want of these
    k = title_key
    assert k(r"$\mathbb{R}$-motivic $v_1$-periodic homotopy") == k(
        "R-motivic v1-periodic homotopy"
    )
    assert k("Witt sheaves and the $η$-inverted sphere") == k(
        r"Witt sheaves and the $\eta$-inverted sphere"
    )
    assert k(r"The stable $\mathbb{A}^1$-connectivity theorems") == k(
        "The stable A1-connectivity theorems"
    )
    assert k("Motivic stable stems") != k(
        "Motivic stable stems over finite fields"
    )
    adf = {
        "title": "Smooth models of motivic spheres and the clutching construction",
        "authors": ["Aravind Asok"],
    }
    arx = {
        "title": "Smooth models of motivic spheres",
        "authors": ["A. Asok", "B. Doran", "J. Fasel"],
    }
    assert same_work(adf, arx)
    assert not same_work(adf, {**arx, "authors": ["Someone Else"]})
    assert not same_work(
        {"title": "Motivic spheres", "authors": ["A. Asok"]}, arx
    )  # under three words
    assert same_work(
        {**adf, "authors": ["Aravind Asok", "Brent Doran", "Jean Fasel"]}, arx
    )  # full author lists that agree
    assert same_work(
        {**adf, "authors": ["Asok, Aravind", "Doran, Brent", "Fasel, Jean"]},
        arx,
    )
    # the tmf book (2026-12-06): same first author, three-word prefix, different work
    book = {
        "title": "Topological modular forms",
        "authors": [
            "Christopher L. Douglas",
            "John Francis",
            "Andre G. Henriques",
            "Michael A. Hill",
        ],
    }
    nets = {
        "title": "Topological modular forms and conformal nets",
        "authors": ["Christopher L. Douglas", "André G. Henriques"],
    }
    assert not same_work(book, nets)
    assert not same_work(nets, book)


def test_parse_atom() -> None:
    total, rows = arxiv.parse_atom(ATOM)
    assert total == 2 and len(rows) == 2
    r = rows[0]
    assert (r["arxiv"], r["version"], r["year"]) == ("2101.00001", "v2", 2016)
    assert r["title"] == "A first stem of example spheres"
    assert r["authors"][2] == "Ole Kristian Østby" and r["categories"] == [
        "math.AT",
        "math.AG",
    ]
    assert rows[1]["arxiv"] == "math/0601001"


def test_anchor_quote() -> None:
    assert (
        anchor_quote(
            TEXT,
            "The group π4,2 (S 3,2 ) is isomorphic to Z/2 over the complex numbers",
        )
        == 2
    )
    assert (
        anchor_quote(
            TEXT,
            "Theorem 1.2. The group ... over the complex numbers, as one sees",
        )
        == 2
    )
    assert anchor_quote(TEXT, "We prove the following.") == 1
    assert (
        anchor_quote(
            TEXT,
            "The group π4,2 (S 3,2 ) is isomorphic to Z/3 over the complex numbers",
        )
        is None
    )
    assert anchor_quote(TEXT, "Z/2") is None  # too short to anchor anything


def test_init_and_dedupe(camp: Campaign) -> None:
    lit.cmd_init(camp, argparse.Namespace())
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
    assert cited is not None, "depth 2 is within max_paper_depth"
    assert cited["id"].startswith("ref-muller-2019-")
    found = camp.add_paper(
        title="A first  stem of example spheres",
        authors=["Jörg Müller"],
        year=2016,
        depth=0,
        via="author:muller-j",
        arxiv="2101.00001",
    )
    assert found is not None, "depth 0 is within max_paper_depth"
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


def test_a_cite_whose_title_differs_does_not_replace_the_record(
    camp: Campaign,
) -> None:
    """2026-12-06: a cite with the same author, year and first six title words but another title
    made the same id and replaced the checked record with a fresh `new` one."""
    first = camp.add_paper(
        title="The order of the image of the J-homomorphism",
        authors=["Mark Mahowald"],
        year=1970,
        depth=1,
        via="cited-by:arxiv-a",
    )
    assert first is not None
    first["state"], first["findings"] = "checked", {"notes": 3}
    again = camp.add_paper(
        title="The order of the image of the J-homomorphisms",
        authors=["M. Mahowald"],
        year=1970,
        depth=2,
        via="cited-by:arxiv-b",
    )
    assert again is first and len(camp.papers) == 1
    assert first["state"] == "checked" and first["findings"] == {"notes": 3}
    assert first["via"] == ["cited-by:arxiv-a", "cited-by:arxiv-b"]
    assert first["alias_titles"] == [
        "The order of the image of the J-homomorphisms"
    ]
    camp.save()
    reloaded = Campaign(camp.dir, cache=camp.cache)
    assert (
        reloaded.find_paper(
            None, "The order of the image of the J-homomorphisms"
        )
        == first["id"]
    )
    # the id of a record another one took over leads to that one, not to a new record
    old_id = first["id"]
    moved = camp.add_paper(
        title="The order of the image of the J-homomorphism",
        authors=["Mark Mahowald"],
        year=1970,
        depth=1,
        via="cited-by:arxiv-c",
        arxiv="7001.00001",
    )
    assert moved is first and first["id"] == "arxiv-7001.00001"
    assert first["aliases"] == [old_id]
    back = camp.add_paper(
        title="The order of the image of the J-homomorphism, revisited",
        authors=["Mark Mahowald"],
        year=1970,
        depth=2,
        via="cited-by:arxiv-d",
    )
    assert back is first and len(camp.papers) == 1


def test_priority_and_jobs(camp: Campaign) -> None:
    lit.cmd_init(camp, argparse.Namespace())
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
    assert a is not None and b is not None, "depth 1 is within max_paper_depth"
    assert camp.priority(a) > camp.priority(b)
    for au in camp.authors.values():
        au["crawled"] = "2026-12-04"
    assert lit.jobs(camp)[0][1] == "triage"
    a["state"], a["relevance"] = "triaged", "high"
    b["state"], b["relevance"] = "triaged", "low"
    top = lit.jobs(camp)[0]
    assert top[1] == "read" and "arxiv-1" in top[2]


def test_check_builds_a_valid_proposal_and_queues_cites(
    camp: Campaign,
) -> None:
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
    rc = cmd_check(camp, argparse.Namespace(id=p["id"]))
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


def test_check_rejects_unanchored_quotes_and_verified_entries(
    camp: Campaign,
) -> None:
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
    assert cmd_check(camp, argparse.Namespace(id=p["id"])) == 1
    errs = " ".join(p["check_errors"])
    assert "quote: not found" in errs
    assert p["state"] == "reading"
    findings(camp, p["id"], [finding(entry=e)])
    assert cmd_check(camp, argparse.Namespace(id=p["id"])) == 1
    assert "unverified entries only" in " ".join(p["check_errors"])


def test_conflicts_go_to_konrad(camp: Campaign) -> None:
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
    assert cmd_check(camp, argparse.Namespace(id=p["id"])) == 1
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
    assert cmd_check(camp, argparse.Namespace(id=p["id"])) == 0
    assert p["state"] == "needs_konrad" and p["findings"]["needs_konrad"] == [
        "f1"
    ]


def test_proposal_that_does_not_validate_fails_check(
    camp: Campaign,
) -> None:
    p = started(camp)
    findings(
        camp, p["id"], [finding(entry=dict(ENTRY, base={"id": "no_such_base"}))]
    )
    assert cmd_check(camp, argparse.Namespace(id=p["id"])) == 1
    assert any(e.startswith("proposal:") for e in p["check_errors"])


def test_state_files_are_sorted_jsonl(camp: Campaign) -> None:
    camp.add_paper(
        title="B", authors=["Y"], year=1, depth=0, via="v", arxiv="2"
    )
    camp.add_paper(
        title="A", authors=["X"], year=1, depth=0, via="v", arxiv="1"
    )
    camp.save()
    lines = (camp.dir / "papers.jsonl").read_text(encoding="utf-8").splitlines()
    assert [json.loads(x)["id"] for x in lines] == ["arxiv-1", "arxiv-2"]
    again = Campaign(camp.dir, cache=camp.cache)
    assert again.papers.keys() == camp.papers.keys()


def test_cell_shows_values_from_families(
    camp: Campaign,
    capsys: pytest.CaptureFixture[str],
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    # not the bundle in build/, which the site's build may be writing now
    monkeypatch.setattr(lit, "load_bundle", real_bundle)
    assert (
        lit.cmd_cell(
            camp,
            argparse.Namespace(atlas="motivic_stable", keys=["s=1", "w=0"]),
        )
        == 0
    )
    out = capsys.readouterr().out
    assert "family:rso_first_stem" in out


def test_reference_year_follows_the_journal() -> None:
    p = {
        "authors": ["Ada Lovelace"],
        "year": 2021,
        "journal_ref": "Duke Math. J. 173, no. 6 (2024), 1019-1086",
    }
    assert ref_id_for(p) == "Lovelace2024"
    assert (
        ref_id_for({"authors": ["Ada Lovelace"], "year": 2021})
        == "Lovelace2021"
    )


class _Resp:
    def __init__(self, data: bytes) -> None:
        self.data = data

    def __enter__(self) -> _Resp:
        return self

    def __exit__(self, *a: object) -> Literal[False]:
        return False

    def read(self, n: int) -> bytes:
        return self.data[:n]


def _fake_urlopen(
    monkeypatch: pytest.MonkeyPatch, codes: list[int | None]
) -> list[str]:
    """urlopen raises HTTPError with each code in turn; None answers with data."""
    calls: list[str] = []

    def urlopen(req: Any, timeout: float | None = None) -> _Resp:
        calls.append(req.full_url)
        code = codes[len(calls) - 1]
        if code is None:
            return _Resp(b"%PDF data")
        raise urllib.error.HTTPError(
            req.full_url, code, "test", Message(), None
        )

    monkeypatch.setattr(urllib.request, "urlopen", urlopen)
    monkeypatch.setattr(arxiv, "_throttle", lambda cache: None)
    monkeypatch.setattr(time, "sleep", lambda s: None)
    return calls


def test_one_off_4xx_is_retried_once(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    calls = _fake_urlopen(monkeypatch, [406, None])
    assert arxiv.http_get("https://arxiv.org/pdf/1", tmp_path) == b"%PDF data"
    assert len(calls) == 2
    calls = _fake_urlopen(monkeypatch, [406, 406, None])
    with pytest.raises(urllib.error.HTTPError):
        arxiv.http_get("https://arxiv.org/pdf/1", tmp_path)
    assert len(calls) == 2


def test_gone_is_not_retried(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    for code in arxiv.GONE:
        calls = _fake_urlopen(monkeypatch, [code, None])
        with pytest.raises(urllib.error.HTTPError):
            arxiv.http_get("https://arxiv.org/pdf/1", tmp_path)
        assert len(calls) == 1


def test_unavailable_after_an_http_error_gets_a_recheck(
    camp: Campaign,
) -> None:
    p = camp.add_paper(
        title="Homotopy groups of spheres",
        authors=["A"],
        year=1,
        depth=1,
        via="v",
        arxiv="1",
    )
    assert p is not None, "depth 1 is within max_paper_depth"
    long_ago = (
        dt.datetime.now(dt.UTC) - dt.timedelta(hours=lit.RECHECK_HOURS + 1)
    ).isoformat()
    p.update(
        state="unavailable",
        unavailable_reason="HTTP Error 406: test",
        unavailable_at=long_ago,
        unavailable_code=406,
    )
    assert [j[1] for j in lit.jobs(camp)] == ["recheck"]
    p["unavailable_at"] = now()
    assert lit.jobs(camp) == []
    p.update(unavailable_at=long_ago, unavailable_code=404)
    assert lit.jobs(camp) == []
    del p[
        "unavailable_code"
    ]  # "no PDF found": a LookupError, nothing to recheck
    assert lit.jobs(camp) == []


# -- leads (research/literature/leads/leads.yaml), written as claim.py writes it (ruamel, width 120)

LEADS = """\
- id: L001
  kind: paper
  priority: 1
  authors:
  - Ada Lovelace
  title: A rejected paper on spheres
  year: 2021
  arxiv: '2101.00001'
  campaign_state: none
  includer_status: 'rejected: completed stems only; the atlas has no completed cells'
- id: L002
  kind: paper
  priority: 2
  authors:
  - Jörg Müller
  title: A first stem of example spheres
  year: 2019
  arxiv:
  campaign_state: none
  includer_status: used
- id: L003
  kind: paper
  priority: 2
  authors:
  - Alan Turing
  title: An open lead
  year: 2020
  arxiv: arXiv:2101.00004v2
  campaign_state: none
  includer_status: open
- id: L004
  kind: paper
  priority: 3
  authors:
  - Alan Turing
  title: Same title, other year
  year: 2009
  arxiv:
  campaign_state: none
  includer_status: 'queued: A-01-Turing2009'
- id: L005
  kind: paper
  priority: 3
  authors:
  - Nobody
  title: Not in the campaign
  year: 2001
  arxiv: '0101.00001'
  campaign_state: none
  includer_status: 'rejected: not on arXiv'
"""


def lead_campaign(c: Campaign) -> dict[str, dict[str, Any]]:
    """Five papers for the five leads above; the rejected one is the best read."""
    rows = [
        ("2101.00001", "A rejected paper on spheres", 2021, "high"),
        (None, "A first stem of example spheres", 2019, "high"),
        ("2101.00004", "An open lead", 2020, "low"),
        (None, "Same title, other year", 2012, "medium"),
        ("2101.00005", "Unrelated", 2020, "low"),
    ]
    out = {}
    for arxiv_id, title, year, rel in rows:
        p = c.add_paper(
            title=title,
            authors=["A"],
            year=year,
            depth=1,
            via="v",
            arxiv=arxiv_id,
        )
        assert p is not None, "depth 1 is within max_paper_depth"
        p["state"], p["relevance"] = "triaged", rel
        out[title] = p
    (c.dir / "leads").mkdir()
    (c.dir / "leads" / "leads.yaml").write_text(LEADS, encoding="utf-8")
    return out


def sync(c: Campaign, write: bool) -> int:
    return cmd_sync_leads(c, argparse.Namespace(write=write))


def state_bytes(c: Campaign) -> list[bytes]:
    return [
        (c.dir / f).read_bytes() for f in ("papers.jsonl", "leads/leads.yaml")
    ]


def test_lead_kind_and_arxiv_ids() -> None:
    assert lead_kind("rejected: no cell: none") == (
        "rejected",
        "no cell: none",
    )
    assert lead_kind("used") == ("used", "")
    assert lead_kind("taken-by-A") == ("taken", "taken-by-A")
    assert lead_kind("rejected-by-E: x") == ("rejected", "rejected-by-E: x")
    assert lead_kind(None) == ("", "")
    assert norm_arxiv("arXiv:1407.8418v3") == "1407.8418"
    assert norm_arxiv("math/0601001v2") == "math/0601001"
    assert norm_arxiv(None) == ""


def test_sync_leads_dry_run_changes_nothing(
    camp: Campaign, capsys: pytest.CaptureFixture[str]
) -> None:
    ps = lead_campaign(camp)
    camp.save()
    before = state_bytes(camp)
    assert sync(camp, write=False) == 0
    out = capsys.readouterr().out
    assert (
        "5 leads, 3 matched (2 by arXiv id, 1 by title and year), 1 ambiguous"
        in out
    )
    assert "2 to mark" in out
    assert "L004: title 'Same title, other year' matches" in out
    assert state_bytes(camp) == before
    assert "lead" not in ps["A rejected paper on spheres"]


def test_sync_leads_holds_back_handled_papers_and_writes_campaign_state(
    camp: Campaign, capsys: pytest.CaptureFixture[str]
) -> None:
    from atlas.loader import yaml_rt

    yaml_rt()  # makes ruamel's shared representer write `null`; leads.yaml must not change by that
    ps = lead_campaign(camp)
    rejected = ps["A rejected paper on spheres"]
    top = lit.jobs(camp)[0]
    assert top[1] == "read" and rejected["id"] in top[2]

    assert sync(camp, write=True) == 0
    assert rejected["lead"] == {
        "id": "L001",
        "status": "rejected",
        "reason": "completed stems only; the atlas has no completed cells",
    }
    used = ps["A first stem of example spheres"]
    assert used["lead"] == {"id": "L002", "status": "used", "reason": ""}
    assert "lead" not in ps["An open lead"]  # open: nothing held back
    assert "lead" not in ps["Same title, other year"]  # ambiguous: left alone

    # next offers neither, and says why
    reads = [j for j in lit.jobs(camp) if j[1] == "read"]
    assert reads and rejected["id"] not in reads[0][2]
    assert used["id"] not in reads[0][2]
    capsys.readouterr()
    lit.cmd_next(camp, argparse.Namespace())
    out = capsys.readouterr().out
    assert f"HELD {rejected['id']}" in out and "lead L001 rejected" in out

    # leads.yaml: only the campaign_state lines changed, everything else as it was
    new = (camp.dir / "leads" / "leads.yaml").read_text(encoding="utf-8")
    changed = [
        (a, b)
        for a, b in zip(LEADS.splitlines(), new.splitlines(), strict=True)
        if a != b
    ]
    assert (
        changed == [("  campaign_state: none", "  campaign_state: triaged")] * 3
    )

    # the state is on disk, and a second run changes nothing
    again = Campaign(camp.dir, cache=camp.cache)
    again.atlas_file = camp.atlas_file
    assert again.papers[rejected["id"]]["lead"]["id"] == "L001"
    before = state_bytes(camp)
    capsys.readouterr()
    assert sync(again, write=True) == 0
    out = capsys.readouterr().out
    assert "0 to mark, 0 to unmark" in out
    assert "campaign_state changes: 0" in out
    assert state_bytes(camp) == before

    # a lead back to open lifts the hold; the paper's new state reaches the lead
    path = camp.dir / "leads" / "leads.yaml"
    path.write_text(
        path.read_text(encoding="utf-8").replace(
            "includer_status: used", "includer_status: open"
        ),
        encoding="utf-8",
    )
    again.papers[used["id"]]["state"] = "checked"
    assert sync(again, write=True) == 0
    assert "lead" not in again.papers[used["id"]]
    assert "campaign_state: checked" in path.read_text(encoding="utf-8")


def test_start_refuses_a_held_back_paper(camp: Campaign) -> None:
    ps = lead_campaign(camp)
    assert sync(camp, write=True) == 0
    p = ps["A rejected paper on spheres"]
    ns = argparse.Namespace(id=p["id"], by="t", limit=5, force=False)
    assert lit.cmd_start(camp, ns) == 2
    assert p["state"] == "triaged"


def test_papers_already_in_the_atlas_or_a_queue_package_are_not_offered(
    camp: Campaign, capsys: pytest.CaptureFixture[str]
) -> None:
    camp.atlas_file.write_text(
        "references:\n  - id: X2021\n    arxiv: '2101.00002'\n"
        "    note: compare arXiv:2101.00009\n",
        encoding="utf-8",
    )
    pkg = camp.dir / "queue" / "A-01-Y2021"
    pkg.mkdir(parents=True)
    (pkg / "contribution.yaml").write_text(
        "changes:\n  - action: add\n    item: {id: Y2021, arxiv: 2101.00003v2}\n",
        encoding="utf-8",
    )
    ids = {}
    for n, rel in (("2", "high"), ("3", "high"), ("9", "low")):
        p = camp.add_paper(
            title=f"Paper {n}",
            authors=["A"],
            year=2021,
            depth=1,
            via="v",
            arxiv=f"2101.0000{n}",
        )
        assert p is not None, "depth 1 is within max_paper_depth"
        p["state"], p["relevance"] = "triaged", rel
        ids[n] = p["id"]
    assert known_arxiv(camp) == {
        "2101.00002": "data/atlas.yaml",
        "2101.00003": "queue package A-01-Y2021",
    }  # a note's "arXiv:..." is not a reference
    reads = [j for j in lit.jobs(camp) if j[1] == "read"]
    assert len(reads) == 1 and ids["9"] in reads[0][2]
    lit.cmd_next(camp, argparse.Namespace())
    out = capsys.readouterr().out
    assert f"HELD {ids['2']}" in out and "already in data/atlas.yaml" in out
    assert f"HELD {ids['3']}" in out and "queue package A-01-Y2021" in out
    lit.cmd_status(camp, argparse.Namespace())
    out = capsys.readouterr().out
    assert "held back from reading" in out and "in atlas or queue 2" in out


# -- backup


def backup(
    c: Campaign, dest: Path | None, keep: int = 20, min_free: int = 0
) -> int:
    return cmd_backup(
        c,
        argparse.Namespace(
            dest=str(dest) if dest else None, keep=keep, min_free=min_free
        ),
    )


def members(path: Path) -> set[str]:
    if path.name.endswith(".zst"):
        r = subprocess.run(
            ["tar", "--zstd", "-tf", str(path)],
            check=True,
            capture_output=True,
            text=True,
        )
        return {n.rstrip("/") for n in r.stdout.split()}
    with tarfile.open(path) as tf:
        return set(tf.getnames())


@pytest.mark.parametrize("zstd", [True, False])
def test_backup_snapshots_the_campaign_and_keeps_the_newest(
    camp: Campaign,
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
    zstd: bool,
) -> None:
    if zstd and not (shutil.which("tar") and shutil.which("zstd")):
        pytest.skip("no tar with zstd here")
    if not zstd:
        monkeypatch.setattr(
            shutil, "which", lambda _name: None
        )  # lit uses this module
    lead_campaign(camp)
    camp.save()
    (camp.dir / ".lock").write_text("")
    (camp.dir / "leads" / "leads.lock").write_text("")
    dest = tmp_path / "backup"
    dest.mkdir()
    old = dest / "literature-2026-01-01-0000.tar.gz"
    old.write_bytes(b"x")
    os.utime(old, (1, 1))
    other = dest / "notes.txt"
    other.write_text("not a snapshot")

    monkeypatch.setenv("LIT_BACKUP_DIR", str(dest))
    assert backup(camp, None, keep=2) == 0
    assert backup(camp, dest, keep=2) == 0
    snaps = sorted(f for f in dest.iterdir() if BACKUP_NAME.fullmatch(f.name))
    assert len(snaps) == 2 and old not in snaps and other.exists()
    assert not list(dest.glob(".*partial"))
    ext = ".tar.zst" if zstd else ".tar.gz"
    assert all(f.name.endswith(ext) for f in snaps)
    names = members(snaps[-1])
    assert {
        "lit/papers.jsonl",
        "lit/seeds.yaml",
        "lit/leads/leads.yaml",
    } <= names
    assert "lit/.lock" not in names and "lit/leads/leads.lock" not in names
    assert "backup " in (camp.dir / "LOG.md").read_text(encoding="utf-8")


def test_backup_refuses_without_room_or_destination(
    camp: Campaign,
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    camp.save()
    monkeypatch.delenv("LIT_BACKUP_DIR", raising=False)
    assert backup(camp, None) == 2
    assert backup(camp, tmp_path / "not" / "mounted") == 2
    assert not (tmp_path / "not").exists()
    assert backup(camp, camp.dir / "inside") == 2
    dest = tmp_path / "backup"  # created when its parent exists
    assert backup(camp, dest, min_free=2**62) == 1
    assert dest.is_dir() and list(dest.iterdir()) == []


def test_lead_matches_journal_year_of_its_arxiv_title(
    camp: Campaign,
) -> None:
    """arXiv 2016, journal 2018, same first author: one candidate, so it matches; a closed duplicate
    does not count, another surname does not match."""
    p = camp.add_paper(
        title="On the $\\eta$-inverted sphere",
        authors=["Oliver Röndigs"],
        year=2018,
        depth=1,
        via="v",
    )
    q = camp.add_paper(
        title="On the eta inverted sphere!",
        authors=["O. Rondigs"],
        year=2018,
        depth=1,
        via="w",
    )
    assert p is not None
    if q is not None and q["id"] != p["id"]:
        q["state"], q["relevance_reason"] = "skipped", f"duplicate of {p['id']}"
    lead = {
        "id": "L9",
        "title": "On the eta-inverted sphere",
        "year": 2016,
        "authors": ["Oliver Röndigs"],
    }
    out, amb = match_leads(camp, [lead])
    assert out == {"L9": (p["id"], "title")} and not amb
    out, amb = match_leads(camp, [{**lead, "authors": ["Someone Else"]}])
    assert not out and "L9" in amb
    out, amb = match_leads(camp, [{**lead, "year": 2005}])
    assert not out and "L9" in amb


def test_start_with_a_local_pdf(
    camp: Campaign, tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """`start ID --pdf PATH` reads a work without an arXiv version from the local library: the PDF is
    copied into the cache under its hash, its path recorded, and nothing is fetched."""
    p = camp.add_paper(
        title="A classic without arXiv",
        authors=["Heinz Hopf"],
        year=1931,
        depth=1,
        via="ref:x",
    )
    assert p is not None
    p["state"], p["unavailable_reason"] = (
        "unavailable",
        "no arXiv version found",
    )
    src = tmp_path / "library" / "hopf31.pdf"
    src.parent.mkdir()
    src.write_bytes(b"%PDF-1.4 a classic")

    def fake_pdftotext(cmd: list[str], **_: Any) -> None:
        Path(cmd[-1]).write_text(
            "Satz 1. pi_3(S^2)\fpage two", encoding="utf-8"
        )

    def no_network(*_: Any, **__: Any) -> bytes:
        raise AssertionError("no download for a local PDF")

    monkeypatch.setattr(subprocess, "run", fake_pdftotext)
    monkeypatch.setattr(arxiv, "http_get", no_network)
    ns = argparse.Namespace(
        id=p["id"], by="t", limit=5, force=False, pdf=str(src)
    )
    assert lit.cmd_start(camp, ns) == 0
    f = p["fetched"]
    assert p["state"] == "reading" and "unavailable_reason" not in p
    assert f["source_version"].startswith("local:hopf31.pdf (sha256 ")
    assert f["local_path"] == str(src.resolve()) and f["pages"] == 1
    assert (camp.cache / f["pdf"]).read_bytes() == src.read_bytes()
    assert "pi_3" in fetched_text(camp, p)


def test_start_refuses_a_local_file_that_is_not_a_pdf(
    camp: Campaign, tmp_path: Path
) -> None:
    p = camp.add_paper(
        title="A classic", authors=["A B"], year=1950, depth=1, via="ref:x"
    )
    assert p is not None
    p["state"] = "triaged"
    html = tmp_path / "mahowald76.pdf"
    html.write_bytes(b"<html>not a paper</html>")
    ns = argparse.Namespace(
        id=p["id"], by="t", limit=5, force=False, pdf=str(html)
    )
    assert lit.cmd_start(camp, ns) == 2
    assert p["state"] == "triaged" and "fetched" not in p


def test_start_of_a_cited_work_whose_arxiv_record_is_read_already(
    camp: Campaign, monkeypatch: pytest.MonkeyPatch
) -> None:
    """2026-12-06: a cited work whose arXiv title is longer (or shorter) stayed `triaged` next to its
    arXiv record, so `next` offered it again after the arXiv record was checked, and `start` claimed the
    checked record a second time. Now the arXiv record absorbs it and `start` says it was read."""
    arx = camp.add_paper(
        title="Three-manifolds class field theory (Homology of coverings)",
        authors=["Alexander Reznikov"],
        year=1997,
        depth=1,
        via="author:r",
        arxiv="dg-ga/9602006",
        version="v1",
    )
    ref = camp.add_paper(
        title="Three-manifolds class field theory",
        authors=["A. Reznikov"],
        year=1997,
        depth=1,
        via="cited-by:arxiv-y",
    )
    assert arx is not None and ref is not None and ref["id"] != arx["id"]
    arx["state"] = "checked"
    ref["state"], ref["relevance"] = "triaged", "low"
    row = {
        "title": arx["title"],
        "authors": arx["authors"],
        "arxiv": "dg-ga/9602006",
        "version": "v1",
        "abstract": "",
        "categories": ["math.GT"],
    }
    monkeypatch.setattr(arxiv, "search", lambda *_, **__: (1, [row]))

    def no_network(*_: Any, **__: Any) -> bytes:
        raise AssertionError("nothing to download for a paper read already")

    monkeypatch.setattr(arxiv, "http_get", no_network)
    ns = argparse.Namespace(
        id=ref["id"], by="t", limit=5, force=False, pdf=None
    )
    assert lit.cmd_start(camp, ns) == 0
    assert ref["id"] not in camp.papers and arx["state"] == "checked"
    assert "claimed" not in arx and arx["aliases"] == [ref["id"]]
    assert "cited-by:arxiv-y" in arx["via"] and arx["relevance"] == "low"
    assert (
        camp.find_paper(None, "Three-manifolds class field theory") == arx["id"]
    )
    assert all(ref["id"] not in j[2] for j in lit.jobs(camp))
    camp.save()
    again = Campaign(camp.dir, cache=camp.cache)
    assert (
        again.find_paper(None, "Three-manifolds class field theory")
        == arx["id"]
    )
    cited = again.add_paper(
        title="Three-manifolds class field theory",
        authors=["A. Reznikov"],
        year=1997,
        depth=2,
        via="cited-by:arxiv-z",
    )
    assert (
        cited is not None and cited["id"] == arx["id"]
    )  # a later citation lands on it


def test_relevance_before_depth_shards_and_merged(
    camp: Campaign, capsys: pytest.CaptureFixture[str]
) -> None:
    # Konrad, 2026-12-06: every medium paper is read before every low one, whatever the depth
    deep = camp.add_paper(
        title="Deep but medium",
        authors=["A"],
        year=1,
        depth=1,
        via="v",
        arxiv="3",
    )
    near = camp.add_paper(
        title="Homotopy groups of spheres, near but low",
        authors=["B"],
        year=1,
        depth=0,
        via="v",
        arxiv="4",
    )
    assert deep is not None and near is not None
    deep["relevance"], near["relevance"] = "medium", "low"
    assert camp.priority(deep) > camp.priority(near)
    # triage shards: every new paper in exactly one shard
    for i in range(5, 15):
        camp.add_paper(
            title=f"P{i}", authors=["C"], year=1, depth=1, via="v", arxiv=str(i)
        )
    seen: list[str] = []
    for k in range(3):
        lit.cmd_triage_batch(camp, argparse.Namespace(n=100, shard=f"{k}/3"))
        seen += [
            ln.split()[1]
            for ln in capsys.readouterr().out.splitlines()
            if ln.startswith("## ")
        ]
    new = sorted(p["id"] for p in camp.papers.values() if p["state"] == "new")
    assert sorted(seen) == new
    assert lit.cmd_triage_batch(camp, argparse.Namespace(n=5, shard="3/3")) == 2
    # the verifier closes a paper
    assert (
        lit.cmd_merged(
            camp, argparse.Namespace(id=deep["id"], outcome="dropped", why="w")
        )
        == 0
    )
    assert deep["merged"]["outcome"] == "dropped"
    assert (
        lit.cmd_merged(
            camp, argparse.Namespace(id=deep["id"], outcome="x", why="w")
        )
        == 2
    )


def test_a_settled_conflict_goes_to_a_verifier_not_to_konrad(
    camp: Campaign,
) -> None:
    """2026-12-06: a conflict the literature has settled is `conflicts_settled`, with the source that settles it."""
    p = started(camp)
    settled = {
        "result": "conflicts_settled",
        "entries": ["x"],
        "note": "Toda's table misprints the 2-part; Mimura corrects it",
    }
    findings(
        camp, p["id"], [finding(compare=settled, action="note", entry=None)]
    )
    assert cmd_check(camp, argparse.Namespace(id=p["id"])) == 1
    assert any("settled_by" in e for e in p["check_errors"])
    by = {"ref": "NoSuchRef2099", "locator": "Table 1"}
    findings(
        camp,
        p["id"],
        [
            finding(
                compare=dict(settled, settled_by=by), action="note", entry=None
            )
        ],
    )
    assert cmd_check(camp, argparse.Namespace(id=p["id"])) == 1
    assert any("not an atlas reference" in e for e in p["check_errors"])
    by = {
        "work": "Mimura 1965, On the generalized Hopf homomorphism",
        "locator": "p. 3",
    }
    findings(
        camp,
        p["id"],
        [finding(compare=dict(settled, settled_by=by), action="propose")],
    )
    assert cmd_check(camp, argparse.Namespace(id=p["id"])) == 1
    findings(
        camp,
        p["id"],
        [
            finding(
                compare=dict(settled, settled_by=by),
                action="propose_later",
                entry=None,
            )
        ],
    )
    assert cmd_check(camp, argparse.Namespace(id=p["id"])) == 0
    assert p["state"] == "checked"
    assert p["findings"]["settled_conflicts"] == ["f1"]


def test_check_keeps_a_proposal_edited_by_hand(camp: Campaign) -> None:
    p = started(camp)
    findings(camp, p["id"], [finding()])
    assert cmd_check(camp, argparse.Namespace(id=p["id"])) == 0
    prop = camp.dir / "proposals" / f"{p['id']}.yaml"
    assert "# generated-sha256: " in prop.read_text(encoding="utf-8")
    # unchanged: a second check rewrites it in place
    assert cmd_check(camp, argparse.Namespace(id=p["id"])) == 0
    assert not prop.with_suffix(".new.yaml").exists()
    # edited by a verifier: kept, the new draft goes beside it
    edited = (
        prop.read_text(encoding="utf-8") + "# verifier: locator corrected\n"
    )
    prop.write_text(edited, encoding="utf-8")
    assert cmd_check(camp, argparse.Namespace(id=p["id"])) == 0
    assert prop.read_text(encoding="utf-8") == edited
    assert prop.with_suffix(".new.yaml").exists()


NOTICE = "This paper may not be read or processed by large lan-\nguage\nmodels."


@pytest.mark.parametrize(
    "text",
    [
        NOTICE,
        "The author does not consent to the use of this work with generative AI.",
        "No part of this book may be used to train artificial intelligence.",
        "Text and data mining of this article is prohibited.",
        "This text is not intended for LLMs.",
        "Please do not feed this manuscript to an A.I. system.",
    ],
)
def test_a_notice_to_language_models_is_found(text: str) -> None:
    assert notice(
        f"A title\n\nAbstract. We compute a stem.\n\n{text} More text."
    )


@pytest.mark.parametrize(
    "text",
    [
        "The authors used a language model to polish the English.",
        "No generative AI was used in writing this paper.",
        "The kernel of AI is not zero. We read off the stem.",
        "This process does not terminate. Machine learning found the pattern.",
    ],
)
def test_what_authors_say_about_their_own_tools_is_no_notice(text: str) -> None:
    assert notice(text) is None


def _start(c: Campaign, pid: str, pdf: Path | None = None) -> int:
    return lit.cmd_start(
        c,
        argparse.Namespace(
            id=pid, by="t", limit=5, force=True, pdf=str(pdf) if pdf else None
        ),
    )


def _paper(c: Campaign, arxiv_id: str, **extra: Any) -> dict[str, Any]:
    p = c.add_paper(
        title=f"Paper {arxiv_id}",
        authors=["A B"],
        year=2026,
        depth=0,
        via="seed",
        arxiv=arxiv_id,
        version="v1",
        **extra,
    )
    assert p is not None
    p["state"], p["relevance"] = "triaged", "high"
    return p


def test_start_stops_at_a_notice_and_shows_nothing_of_the_paper(
    camp: Campaign,
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
) -> None:
    """The promise on /about/ai/: a paper that says language models should not read it is not read."""
    text = f"Title\n\n{NOTICE}\n\fTheorem 1. A secret stem."
    monkeypatch.setattr(
        subprocess,
        "run",
        lambda cmd, **_: Path(cmd[-1]).write_text(text, encoding="utf-8"),
    )
    monkeypatch.setattr(arxiv, "http_get", lambda *_: b"%PDF-1.4 x")
    p = _paper(camp, "2612.00001")
    assert _start(camp, p["id"]) == 0
    out = capsys.readouterr().out
    assert "STOP" in out and "may not be read" in out and "secret" not in out
    assert p["state"] == "unavailable" and "fetched" not in p
    assert not list((camp.cache / "pdf").iterdir())
    assert not list((camp.cache / "text").iterdir())
    assert not (camp.dir / "findings" / f"{p['id']}.yaml").exists()
    assert not [j for j in lit.jobs(camp) if p["id"] in j[2]]
    assert _start(camp, p["id"]) == 2  # with --force neither

    # a local copy keeps its file, the cache keeps none
    q = _paper(camp, "2612.00002")
    src = tmp_path / "own.pdf"
    src.write_bytes(b"%PDF-1.4 y")
    assert _start(camp, q["id"], src) == 0
    assert refused(camp, q) and src.exists()
    assert not list((camp.cache / "pdf").iterdir())

    # only a person says that a notice is no refusal; then the paper is read
    lit.cmd_refuses(
        camp, argparse.Namespace(id=q["id"], why="Konrad: read", cleared=True)
    )
    assert q["state"] == "triaged" and _start(camp, q["id"], src) == 0
    assert q["state"] == "reading"


def test_a_paper_named_by_hand_is_never_fetched_nor_offered(
    camp: Campaign,
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
) -> None:
    def no_network(*_: Any, **__: Any) -> bytes:
        raise AssertionError("fetched a paper that refuses")

    monkeypatch.setattr(arxiv, "http_get", no_network)
    # by its arXiv number, before the campaign knows the paper
    lit.cmd_refuses(
        camp, argparse.Namespace(id="2612.00003", why="known", cleared=False)
    )
    p = _paper(camp, "2612.00003")
    p["state"] = "new"
    assert _start(camp, p["id"]) == 2
    capsys.readouterr()
    lit.cmd_triage_batch(camp, argparse.Namespace(n=20, shard=None))
    lit.cmd_library(camp, argparse.Namespace(n=20))
    assert p["id"] not in capsys.readouterr().out
    assert not [j for j in lit.jobs(camp) if j[1] in ("triage", "read")]

    # the notice stands in the abstract: nothing is downloaded
    q = _paper(camp, "2612.00004", abstract=NOTICE)
    assert _start(camp, q["id"]) == 0 and refused(camp, q)

    # met while reading: the cached text goes and is not shown again
    r = started(camp)
    lit.cmd_refuses(
        camp, argparse.Namespace(id=r["id"], why="page 9", cleared=False)
    )
    assert r["state"] == "unavailable"
    with pytest.raises(SystemExit, match="not read here"):
        fetched_text(camp, r)
