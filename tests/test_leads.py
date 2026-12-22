"""The daily leads program (research/leads-pipeline.md §3): contracts, parsers, the profile, and the
whole run replayed from recorded answers (`tests/fixtures/leads/`, synthetic; no network)."""

from __future__ import annotations

import json
import shutil
from collections.abc import Mapping
from pathlib import Path
from typing import Any

import deal
import find_leads
import pytest
from hypothesis import given, settings
from hypothesis import strategies as st
from leads import daily as D
from leads import sources as S
from leads.match import best_of_week, match_keywords, to_lead
from leads.model import (
    ABSTRACT_MAX,
    CAPS,
    Candidate,
    Known,
    Lead,
    Related,
    Run,
    Signal,
    SourceRun,
    dedupe,
    merge,
    parse_file,
    score_of,
    serialize,
)
from leads.net import FetchError, PoliteFetcher, ReplayFetcher
from leads.profile import (
    Keyword,
    Profile,
    build_profile,
    lean_words,
    normalize,
)
from literature.names import title_key

ROOT = Path(__file__).resolve().parents[1]
FX = ROOT / "tests" / "fixtures" / "leads"
HTTP = FX / "http"
DATE = "2026-12-07"
FAST = settings(max_examples=150, deadline=None)

CONFIG = D.load_config(FX / "config.yaml")
PROFILE = D.load_profile(FX / "repo", CONFIG)


def sig(
    kind: str = "keyword", where: str = "title", w: int = 3, t: str = "x"
) -> Signal:
    return Signal(kind, where, (t,), (), w)


def lead(key: str = "arxiv:2612.00001", **kw: Any) -> Lead:
    args: dict[str, Any] = {
        "key": key,
        "source": "arxiv",
        "id": key.split(":", 1)[1],
        "url": "https://arxiv.org/abs/x",
        "title": "A title",
        "date": "2026-12-01",
        "signals": (sig(),),
    }
    args.update(kw)
    return Lead(**args)


# ---- contracts ---------------------------------------------------------------------------------


def test_contracts_are_on() -> None:
    with pytest.raises(deal.PreContractError):
        score_of(["not a signal"])  # type: ignore[list-item]
    with pytest.raises(deal.InvContractError):
        Signal("rumour", "title", ("x",), (), 1)


@pytest.mark.parametrize(
    "make",
    [
        lambda: Signal("keyword", "title", ("b", "a"), (), 1),  # unsorted terms
        lambda: Signal("keyword", "title", (), (), 1),  # names nothing
        lambda: Signal("keyword", "title", ("a",), (), -1),  # negative weight
        lambda: lead(key="doi:10.1/x"),  # key does not fit the source
        lambda: lead(url="http://arxiv.org/abs/x"),  # not https
        lambda: lead(signals=()),  # no signal
        lambda: lead(score=99),  # score is not score_of(signals)
        lambda: lead(date="7.12.2026"),
        lambda: lead(abstract="x" * (ABSTRACT_MAX + 1)),
        lambda: lead(categories=("math.KT", "math.AT")),
        lambda: SourceRun(True, 1, 1, "an error"),  # ok with an error
        lambda: SourceRun(False, 1, 1, None),  # failed without one
        lambda: Run(DATE, {"gitlab": SourceRun(True)}, 0),
        lambda: Related(references=("b", "a")),
        lambda: Candidate(
            "arxiv:1", "arxiv", "1", "https://x", "t", DATE, (sig(),)
        ),
        lambda: Keyword("Stable stems", "wrong", 2),
        lambda: Keyword("stable stems", "stable stems", 4),
    ],
)
def test_invariants_refuse(make: Any) -> None:
    with pytest.raises(deal.InvContractError):
        make()


def test_serialize_refuses_a_wrong_count_or_order() -> None:
    a, b = lead("arxiv:1"), lead("arxiv:2", signals=(sig(w=1),))
    with pytest.raises(deal.PreContractError):
        serialize(Run(DATE, {}, 1), [a, b])
    with pytest.raises(deal.PreContractError):
        serialize(Run(DATE, {}, 2), [b, a])
    text = serialize(Run(DATE, {"arxiv": SourceRun(True, 2, 7)}, 2), [a, b])
    assert parse_file(text) == (
        Run(DATE, {"arxiv": SourceRun(True, 2, 7)}, 2),
        (a, b),
    )
    assert D.schema_errors(text) == []


def test_profile_contract_refuses_a_dangling_author() -> None:
    good = PROFILE
    with pytest.raises(deal.InvContractError):
        Profile(**{**good.__dict__, "authors": {"nobody-n": ("NoSuchRef",)}})


# ---- properties --------------------------------------------------------------------------------

WORDS = st.sampled_from(
    [
        "stable",
        "stems",
        "Toda",
        "brackets",
        "$\\eta$-periodic",
        "η-periodic",
        "eta",
        "periodic",
        "EHP",
        "sequence",
        "Milnor–Witt",
        "K-theory",
        "spectral",
        "the",
        "of",
        "A^1",
        "$v_1$",
        "—",
        "-",
        ",",
        "{",
        "}",
    ]
)
TEXT = st.lists(WORDS, max_size=14).map(" ".join)


@FAST
@given(TEXT)
def test_normalize_is_idempotent(text: str) -> None:
    assert normalize(normalize(text)) == normalize(text)


@FAST
@given(TEXT)
def test_match_keywords_contracts_hold(text: str) -> None:
    ks = match_keywords(text, PROFILE.keywords)  # the ensures run on every call
    assert set(ks) <= set(PROFILE.keywords)


def test_match_keywords_spellings_agree() -> None:
    terms = [
        [k.term for k in match_keywords(t, PROFILE.keywords)]
        for t in (
            "$\\eta$-periodic",
            "η-periodic",
            "eta-periodic",
            "eta–periodic",
        )
    ]
    assert terms == [["eta-periodic"]] * 4
    assert match_keywords("unstable stemsx", PROFILE.keywords) == ()


SIGNALS = st.builds(
    Signal,
    st.sampled_from(["keyword", "author", "citation", "lean"]),
    st.sampled_from(["title", "abstract", "openalex"]),
    st.just(("t",)),
    st.just(()),
    st.integers(0, 9),
)


@FAST
@given(st.lists(SIGNALS, max_size=8), SIGNALS)
def test_score_is_monotone_and_capped(
    signals: list[Signal], extra: Signal
) -> None:
    assert score_of([*signals, extra]) >= score_of(signals)
    assert score_of(signals) <= sum(CAPS.values())


CANDS = st.builds(
    lambda k, src, refs, d: Candidate(
        key=f"arxiv:2612.{k:05d}",
        source=src,
        id=f"2612.{k:05d}",
        url="https://arxiv.org/abs/x",
        title="t",
        date=d,
        signals=(
            (
                Signal(
                    "citation",
                    "openalex",
                    (),
                    tuple(sorted(set(refs))),
                    2 * len(set(refs)),
                ),
            )
            if src == "openalex" and refs
            else ()
        ),
    ),
    st.integers(0, 4),
    st.sampled_from(["arxiv", "openalex"]),
    st.lists(st.sampled_from(["R1", "R2", "R3"]), max_size=3),
    st.sampled_from(["2026-12-01", "2026-12-02"]),
)


@FAST
@given(st.lists(CANDS, max_size=10))
def test_merge_contracts_hold(cands: list[Candidate]) -> None:
    out = merge(
        cands
    )  # the ensures: unique keys, same key set, sorted, every signal survives
    for c in out:
        cites = [s for s in c.signals if s.kind == "citation"]
        assert len(cites) <= 1
        if cites:
            assert cites[0].weight == 2 * len(cites[0].refs)


@FAST
@given(
    st.lists(st.integers(0, 6), max_size=8),
    st.sets(st.integers(0, 6)),
    st.integers(0, 7),
)
def test_dedupe_contracts_hold(
    ws: list[int], seen: set[int], min_score: int
) -> None:
    leads = [
        lead(f"arxiv:2612.{i:05d}", signals=(sig(w=w),))
        for i, w in enumerate(ws)
    ]
    known = Known(seen_keys=frozenset(f"arxiv:2612.{i:05d}" for i in seen))
    out = dedupe(leads, known, title_key, min_score)
    assert all(x.score >= min_score for x in out)


def test_dedupe_drops_what_the_atlas_has() -> None:
    k = PROFILE.known
    assert dedupe([lead("arxiv:2001.00001")], k, title_key, 0) == ()
    assert dedupe([lead(doi="10.1000/beta.2021")], k, title_key, 0) == ()
    assert (
        dedupe(
            [lead(title="The toy spectral   sequence REVISITED")],
            k,
            title_key,
            0,
        )
        == ()
    )
    m = lead("mathlib:pr-39000", source="mathlib", url="https://github.com/x")
    assert dedupe([m], k, title_key, 0) == ()
    assert dedupe([lead()], k, title_key, 0) == (lead(),)


def test_best_of_week_keeps_the_strongest() -> None:
    weak = lead("arxiv:1", signals=(sig(w=1),), date="2026-12-01")
    strong = lead("arxiv:1", signals=(sig(w=3),), date="2026-12-03")
    early = lead("arxiv:1", signals=(sig(w=3),), date="2026-12-02")
    assert best_of_week([weak, strong, early]) == (early,)


# ---- the profile -------------------------------------------------------------------------------


def test_profile_of_the_fixture_atlas() -> None:
    p = PROFILE
    assert p.authors["alpha-a"] == ("Alpha2020", "Beta2021")
    assert p.author_weight("alpha-a", 2, 1) == 2
    assert p.author_weight("gamma-c", 2, 1) == 1
    assert p.items_by_ref["Gamma2019"] == ("toy.entry.two", "toy.table")
    assert p.ref_dois["10.48550/arxiv.2001.00001"] == "Alpha2020"
    assert p.lean_needs == {
        "TauCeti.Sphere.fooBar": ("toy.entry.one",),
        "ToyNeed.hurewiczIso": ("toy.entry.one",),
    }
    assert p.tauceti_used == {"TauCeti.Old.usedThing", "TauCeti.Sphere.stays"}
    assert p.tauceti_pin == "main-2026-12-01"
    assert p.mathlib_open_prs == {40001: ("toy.effort.open",)}
    assert p.known.mathlib_prs == {39000}
    assert p.lean_keywords == ("freudenthal", "homotopy group", "sphere")


def test_profile_of_the_real_atlas() -> None:
    config = D.load_config()
    p = D.load_profile(ROOT, config)  # the invariants and the ensure run here
    assert len(p.items_by_ref) > 100 and len(p.authors) > 50
    assert p.tauceti_pin.startswith("main-")
    assert p.lean_needs and p.tauceti_used
    assert {k.norm for k in p.keywords} >= {
        normalize("stable stems"),
        normalize("η-periodic"),
    }
    assert set(config["citation_ignore"]) <= set(p.items_by_ref)  # no stale ids


def test_lean_words() -> None:
    assert (
        lean_words("subsingleton_homotopyGroup_sphere")
        == "subsingleton homotopy group sphere"
    )
    assert lean_words("CWComplex.Subcomplex") == "cwcomplex subcomplex"


# ---- parsers -----------------------------------------------------------------------------------


def test_decls_in_patch() -> None:
    patch = (
        "--- a/X.lean\n+++ b/X.lean\n"
        "+@[simp] theorem foo : True := trivial\n"
        "+noncomputable def bar := 0\n"
        "-theorem bar := 1\n"
        "-lemma gone : True := trivial\n"
        " theorem context : True := trivial\n"
    )
    assert S.decls_in_patch(patch) == ({"foo"}, {"gone"})


def test_latest_tag_ignores_later_and_foreign_tags() -> None:
    tags = [
        {"name": "main-2026-12-09"},
        {"name": "v1.0"},
        {"name": "main-2026-12-06"},
    ]
    assert S.latest_tag(tags, DATE) == "main-2026-12-06"
    assert S.latest_tag([{"name": "v1"}], DATE) == ""


def test_parse_arxiv_fixture() -> None:
    total, cands = S.parse_arxiv((HTTP / "arxiv-p1.xml").read_bytes())
    assert total == 7 and [c.id for c in cands] == [
        "2612.90001",
        "2612.90002",
        "2612.90003",
        "2612.90004",
    ]
    c = cands[1]
    assert c.date == "2026-12-02" and c.categories == ("math.AT", "math.CO")
    assert c.authors == ("Ada Alpha", "Bert Beta")


def test_parse_citing_ignores_classics_and_keys_by_arxiv() -> None:
    wid_to_ref = {
        "W1001": "Alpha2020",
        "W1002": "Beta2021",
        "W1003": "Gamma2019",
        "W1004": "Hopf1931",
    }
    data = (HTTP / "openalex-cites-p1.json").read_bytes()
    count, cands = S.parse_citing(data, wid_to_ref, ["Hopf1931"])
    assert count == 3 and [c.key for c in cands] == ["arxiv:2612.90001"]
    assert cands[0].signals[0].refs == ("Beta2021", "Gamma2019")
    _, with_classic = S.parse_citing(data, wid_to_ref)
    assert [c.key for c in with_classic] == [
        "arxiv:2612.90001",
        "doi:10.1234/physics.1",
    ]


def test_mathlib_title_alone_gives_no_need() -> None:
    cm = {
        "sha": "e" * 40,
        "commit": {
            "message": "feat: hurewicz iso (#1)",
            "committer": {"date": DATE},
        },
    }
    assert S.mathlib_worth_detail(cm, PROFILE)
    assert S.mathlib_commit_candidate(cm, PROFILE) is None
    cand = S.mathlib_commit_candidate(cm, PROFILE, {"hurewiczIso"})
    assert cand is not None and cand.signals[0].terms == (
        "needs ToyNeed.hurewiczIso",
    )


def test_a_bad_answer_is_a_source_error_not_a_crash(tmp_path: Path) -> None:
    (tmp_path / "bad.xml").write_text("<feed", encoding="utf-8")
    url = S.arxiv_query_url(["math.AT", "math.GT"], DATE, 7, 0, 4)
    (tmp_path / "index.json").write_text(
        json.dumps({url: "bad.xml"}), encoding="utf-8"
    )
    cands, sr = S.collect_arxiv(ReplayFetcher(tmp_path), CONFIG, DATE)
    assert cands == [] and not sr.ok and "unexpected answer" in (sr.error or "")


# ---- fetchers ----------------------------------------------------------------------------------


def test_replay_refuses_an_unrecorded_url() -> None:
    f = ReplayFetcher(HTTP)
    with pytest.raises(FetchError, match="not recorded"):
        f.get("https://example.org/")


def test_polite_fetcher_refuses_plain_http_and_paces_per_host() -> None:
    slept: list[float] = []
    now = [100.0]
    f = PoliteFetcher(sleep=slept.append, clock=lambda: now[0])
    with pytest.raises(FetchError, match="https only"):
        f.get("http://export.arxiv.org/api/query")
    f._pause("export.arxiv.org")
    now[0] += 1.0
    f._pause("export.arxiv.org")
    f._pause("api.github.com")
    assert slept == [pytest.approx(2.1)]


# ---- the whole run, replayed -------------------------------------------------------------------

EXPECTED = [
    (12, "arxiv:2612.90001"),
    (8, "mathlib:pr-40100"),
    (6, "arxiv:2612.90007"),
    (4, "arxiv:2612.90002"),
    (4, "mathlib:pr-40001"),
    (4, "tauceti-removed:TauCeti.Old.usedThing"),
    (4, "tauceti:TauCeti.Sphere.fooBar"),
    (4, "tauceti:homotopyGroup_sphere_one"),
    (3, "arxiv:2611.80001"),
    (3, "arxiv:2612.90005"),
]


def run_fixture(
    out: Path, http: Path = HTTP
) -> tuple[Run, list[Lead], Path, ReplayFetcher]:
    f = ReplayFetcher(http)
    run, leads, path = D.daily(DATE, out, f, PROFILE, CONFIG)
    return run, list(leads), path, f


def test_daily_run_replayed(tmp_path: Path) -> None:
    run, leads, path, f = run_fixture(tmp_path)
    assert run.ok and run.leads == len(leads)
    assert [(x.score, x.key) for x in leads] == EXPECTED
    index: Mapping[str, Any] = json.loads(
        (HTTP / "index.json").read_text(encoding="utf-8")
    )
    assert sorted(f.asked) == sorted(
        index
    )  # every recorded answer used, nothing else asked
    text = path.read_text(encoding="utf-8")
    assert D.schema_errors(text) == []
    assert D.read_day(path) == (run, tuple(leads))
    first = leads[
        0
    ]  # the arXiv paper and the OpenAlex work merged into one lead
    assert first.source == "arxiv" and first.categories == ("math.AT",)
    assert {s.kind for s in first.signals} == {"author", "citation", "keyword"}
    assert first.related.items == ("toy.entry.two", "toy.table")
    assert first.related.atlases == ("classical_stable",)
    assert oct(path.stat().st_mode & 0o777) == "0o640"


def test_daily_run_is_idempotent_and_dedupes_earlier_days(
    tmp_path: Path,
) -> None:
    _, _, path, _ = run_fixture(tmp_path)
    once = path.read_bytes()
    _, _, path, _ = run_fixture(tmp_path)
    assert path.read_bytes() == once  # the day's own file is never read
    earlier = tmp_path / "2026-12-06.jsonl"
    old = lead("arxiv:2612.90007", signals=(sig(w=3),))
    earlier.write_text(
        serialize(Run("2026-12-06", {}, 1), [old]), encoding="utf-8"
    )
    later = tmp_path / "2026-12-08.jsonl"  # a later day's file does not count
    later.write_text(
        serialize(
            Run("2026-12-08", {}, 1),
            [lead("arxiv:2612.90002", signals=(sig(w=3),))],
        ),
        encoding="utf-8",
    )
    _, leads, _, _ = run_fixture(tmp_path)
    keys = [x.key for x in leads]
    assert "arxiv:2612.90007" not in keys and "arxiv:2612.90002" in keys


def test_a_failing_source_is_reported_and_the_rest_written(
    tmp_path: Path,
) -> None:
    http = tmp_path / "http"
    shutil.copytree(HTTP, http)
    index = json.loads((http / "index.json").read_text(encoding="utf-8"))
    for url in index:
        if "openalex" in url and "cites" in url:
            index[url] = {"status": 503}
    (http / "index.json").write_text(json.dumps(index), encoding="utf-8")
    run, leads, path, _ = run_fixture(tmp_path / "out", http)
    assert not run.ok and not run.sources["openalex"].ok
    assert "HTTP 503" in (run.sources["openalex"].error or "")
    assert run.sources["arxiv"].ok and path.exists()
    assert "arxiv:2611.80001" not in [x.key for x in leads]
    argv = [
        "--date",
        DATE,
        "--out",
        str(tmp_path / "cli"),
        "--repo",
        str(FX / "repo"),
        "--config",
        str(FX / "config.yaml"),
        "--replay",
        str(http),
    ]
    assert find_leads.main(argv) == 1


def test_cli_exit_codes(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    base = [
        "--out",
        str(tmp_path),
        "--repo",
        str(FX / "repo"),
        "--config",
        str(FX / "config.yaml"),
        "--replay",
        str(HTTP),
    ]
    assert find_leads.main(["--date", DATE, *base]) == 0
    assert "10 leads" in capsys.readouterr().out
    assert find_leads.main(["--date", "2999-01-01", *base]) == 2
    assert find_leads.main(["--date", "7.12.2026", *base]) == 2
    assert (
        find_leads.main(["--date", DATE, *base[:2], "--repo", str(tmp_path)])
        == 2
    )
    assert sorted(p.name for p in tmp_path.iterdir()) == [f"{DATE}.jsonl"]


def test_to_lead_keeps_authors_only_in_core_categories() -> None:
    c = Candidate(
        "arxiv:2612.00009",
        "arxiv",
        "2612.00009",
        "https://arxiv.org/abs/2612.00009",
        "Knots",
        DATE,
        authors=("Ada Alpha", "Bert Beta"),
        categories=("math.GT",),
    )
    assert to_lead(c, PROFILE, CONFIG) is None
    from dataclasses import replace

    got = to_lead(replace(c, categories=("math.AT",)), PROFILE, CONFIG)
    assert got is not None and got.score == 4


def test_only_a_pull_request_on_github_itself_is_a_mathlib_pull() -> None:
    path = "github.com/leanprover-community/mathlib4/pull/"
    urls = [
        f"https://{path}1#issuecomment-9",
        f"https://example.org/{path}2",
        f"https://not{path}3",
    ]
    effort = {
        "id": "e",
        "status": "mathlib_pr_open",
        "where": [{"url": u} for u in urls],
    }
    profile = build_profile({"efforts": [effort]}, {}, {}, "")
    assert set(profile.mathlib_open_prs) == {1}
