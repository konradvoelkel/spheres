"""The weekly run (B, C) and the merge gate (D), end to end with a fake Claude, a fake GitHub and a
copy of the repository (research/leads-pipeline.md §4-§6, §11). No network, no money."""

from __future__ import annotations

import datetime as dt
import json
import shutil
import subprocess
from pathlib import Path
from typing import Any

import deal
import leads_gate
import leads_pr
import pytest
from atlas import contrib
from atlas.lean import BEGIN, END, PROOF
from atlas.loader import to_plain, yaml_rt
from conftest import SMALL_AND_REAL, real_plain, small_repo
from leads import gate, weekly
from leads.claude import Budget, OverBudget, cost_of
from leads.daily import daily, load_config, load_profile
from leads.fake import FakeClaude, default_review
from leads.github import (
    APPROVED,
    NEEDS_HUMAN,
    PENDING,
    PR,
    Clone,
    FakeHub,
    RealHub,
    git_env,
    manifest_of,
)
from leads.net import ReplayFetcher
from leads.review import CHECKS, decide
from leads.runner import Env, run
from leads.weekly import (
    Decision,
    ReadRow,
    WeeklyError,
    enforce,
    fetch_pdf,
    iso_week,
    parse_triage,
    pdf_text,
    split_draft,
    to_read,
    tracked_files,
)
from ruamel.yaml import YAML

from service.store import Ledger

ROOT = Path(__file__).resolve().parents[1]
FX = ROOT / "tests" / "fixtures" / "leads"
TODAY = dt.date(2026, 12, 7)  # a Monday, ISO week 2026-W50
# one paper a week in the tests: on the real atlas, contrib.apply takes about 20 s a paper
CONFIG = {
    **load_config(),
    "weekly": {**load_config()["weekly"], "max_papers": 1},
}
PLAIN = real_plain()


@pytest.fixture(scope="module")
def leads_dir(tmp_path_factory: pytest.TempPathFactory) -> Path:
    out = tmp_path_factory.mktemp("leads")
    fx_config = load_config(FX / "config.yaml")
    daily(
        "2026-12-07",
        out,
        ReplayFetcher(FX / "http"),
        load_profile(FX / "repo", fx_config),
        fx_config,
    )
    return out


@pytest.fixture
def pdfs(tmp_path: Path) -> Path:
    d = tmp_path / "pdf"
    d.mkdir()
    (d / "p.pdf").write_bytes(b"%PDF-1.4\n% synthetic, for tests\n")
    (d / "html").write_bytes(b"<html>not a pdf</html>")
    ids = ["2612.90001", "2612.90007", "2612.90002", "2611.80001", "2612.90005"]
    index = {f"https://export.arxiv.org/pdf/{a}": "p.pdf" for a in ids}
    index["https://export.arxiv.org/pdf/2612.90002"] = "html"
    (d / "index.json").write_text(json.dumps(index), encoding="utf-8")
    return d


@pytest.fixture(autouse=True)
def text_of_pdfs(monkeypatch: pytest.MonkeyPatch) -> None:
    """The synthetic PDFs have no text, and CI no pdftotext."""
    monkeypatch.setattr(weekly, "pdf_text", lambda data: "We compute a stem.")


def small_tree(dest: Path) -> Path:
    """The small atlas with what a weekly run reads beside it: every draft is applied and validated (the real atlas takes
    ~25 s a paper; test_dry_run_cli_drafts_and_approves runs on it every night)."""
    tree = small_repo(dest)
    conventions = tree / "web/content/conventions.md"
    conventions.parent.mkdir(parents=True, exist_ok=True)
    shutil.copy(ROOT / "web/content/conventions.md", conventions)
    return tree


def make_env(
    tmp_path: Path,
    leads_dir: Path,
    pdfs: Path,
    claude: FakeClaude | None = None,
    run_budget: float = 4.0,
    ledger: Ledger | None = None,
    hub: FakeHub | None = None,
) -> Env:
    tree = small_tree(tmp_path / "tree")
    client = claude or FakeClaude()
    return Env(
        root=tree,
        leads_dir=leads_dir,
        out_dir=tmp_path / "out",
        today=TODAY,
        config=CONFIG,
        client_factory=lambda: client,
        budget=Budget(
            ledger or Ledger(tmp_path / "ledger.db"), 5.0, run_budget
        ),
        fetcher=ReplayFetcher(pdfs),
        hub=hub or FakeHub(),
    )


def actions(env: Env) -> list[str]:
    assert isinstance(env.hub, FakeHub)
    return [a["action"] for a in env.hub.actions]


# ---- end to end --------------------------------------------------------------------------------


@SMALL_AND_REAL
def test_dry_run_cli_drafts_and_approves(
    tmp_path: Path, leads_dir: Path, pdfs: Path, real: bool
) -> None:
    repo = ROOT if real else small_tree(tmp_path / "repo")
    out = tmp_path / "out"
    config = tmp_path / "config.yaml"
    YAML(typ="safe", pure=True).dump(CONFIG, config)
    argv = ["run", "--dry-run", "--leads", str(leads_dir), "--out", str(out)]
    argv += [
        "--today",
        TODAY.isoformat(),
        "--replay",
        str(pdfs),
        "--config",
        str(config),
        "--repo",
        str(repo),
    ]
    assert leads_pr.main(argv) == 0
    report = json.loads((out / "report.json").read_text(encoding="utf-8"))
    assert report["status"] == "reviewed" and report["approved"] is True
    assert [a["action"] for a in report["github"]] == [
        "open_pr",
        "add_labels",
        "add_labels",
        "remove_label",
        "comment",
        "enable_auto_merge",
    ]
    # max_papers is 1 in the tests (each apply validates the whole atlas)
    assert [(p["arxiv"], p["status"]) for p in report["papers"]] == [
        ("2612.90001", "applied")
    ]
    assert len(report["triage"]) == 5
    body = (out / "pr-body.md").read_text(encoding="utf-8")
    assert manifest_of(body)["week"] == "2026-W50"
    assert "tauceti:TauCeti.Sphere.fooBar" in body  # the Lean section
    tree = out / "tree"
    assert "FakeLeads261290001" in (tree / "data/atlas.yaml").read_text(
        encoding="utf-8"
    )
    before = {
        k: v for k, v in tracked_files(repo).items() if k in report["changed"]
    }
    after = {
        k: (tree / k).read_text(encoding="utf-8") for k in report["changed"]
    }
    assert gate.check(before, after, ["leads", APPROVED]) == []
    assert report["spent"] < 1.0 and [c["kind"] for c in report["calls"]] == [
        "triage",
        "draft",
        "review",
    ]


def test_a_page_that_is_not_a_pdf_is_refused(pdfs: Path) -> None:
    with pytest.raises(WeeklyError, match="not a PDF"):
        fetch_pdf(ReplayFetcher(pdfs), "2612.90002")
    assert fetch_pdf(ReplayFetcher(FX / "pdf"), "2612.90001").sha256


REFUSAL = "This paper may not be read by language models."


def test_no_model_gets_a_paper_that_refuses_language_models(
    tmp_path: Path,
    leads_dir: Path,
    pdfs: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """The promise on /about/ai/: the notice in the PDF. The public pull request would not say why."""
    monkeypatch.setattr(weekly, "pdf_text", lambda data: REFUSAL)
    env = make_env(tmp_path, leads_dir, pdfs)
    report = run(env)
    assert report["status"] == "no-changes"
    assert report["refused"] == ["arxiv:2612.90001"]
    assert [p["reason"] for p in report["papers"]] == ["not read here"]
    assert [c["kind"] for c in report["calls"]] == ["triage"]

    # a text that cannot be searched is not sent either
    monkeypatch.setattr(weekly, "pdf_text", lambda data: " \f")
    with pytest.raises(WeeklyError, match="no text"):
        fetch_pdf(ReplayFetcher(pdfs), "2612.90001")


def test_a_refusal_known_or_in_the_abstract_is_not_even_sorted(
    tmp_path: Path, leads_dir: Path
) -> None:
    own = tmp_path / "leads"
    shutil.copytree(leads_dir, own)
    wk = weekly.load_week(own, TODAY, CONFIG)
    first, second = wk.papers[0], wk.papers[1]
    assert wk.refused == () and first.key.startswith("arxiv:")
    row = {"id": first.key.replace(":", "-"), "why": "x", "cleared": False}
    (own / "refusals.jsonl").write_text(json.dumps(row) + "\n", "utf-8")
    day = own / f"{TODAY.isoformat()}.jsonl"
    day.write_text(
        day.read_text("utf-8").replace(
            json.dumps(second.abstract, ensure_ascii=False),
            json.dumps(REFUSAL),
        ),
        "utf-8",
    )
    wk = weekly.load_week(own, TODAY, CONFIG)
    assert set(wk.refused) == {first.key, second.key}
    assert not set(wk.refused) & {x.key for x in wk.papers}


@pytest.mark.skipif(not shutil.which("pdftotext"), reason="needs pdftotext")
def test_pdf_text_reads_a_pdf() -> None:
    assert "synthetic" in pdf_text((FX / "pdf" / "paper.pdf").read_bytes())
    with pytest.raises(WeeklyError, match="pdftotext"):
        pdf_text(b"no pdf")


def test_runs_once_a_week_and_not_before_the_weekday(
    tmp_path: Path, leads_dir: Path, pdfs: Path
) -> None:
    hub = FakeHub([PR(1, "leads/2026-W50", "closed", (APPROVED,))])
    env = make_env(tmp_path, leads_dir, pdfs, hub=hub)
    assert run(env)["status"] == "done-this-week"
    env = make_env(tmp_path, leads_dir, pdfs)
    env.config = {**CONFIG, "weekly": {**CONFIG["weekly"], "weekday": 3}}
    assert run(env)["status"] == "not-yet"


def test_review_asks_for_a_human(
    tmp_path: Path, leads_dir: Path, pdfs: Path
) -> None:
    def doubtful(_: Any) -> str:
        data = json.loads(default_review({}))
        data["checks"][1] = {
            "name": "values",
            "ok": False,
            "detail": "a value looks garbled",
        }
        return json.dumps(data)

    env = make_env(tmp_path, leads_dir, pdfs, FakeClaude({"review": doubtful}))
    report = run(env)
    assert report["status"] == "reviewed" and report["approved"] is False
    assert "enable_auto_merge" not in actions(env)
    assert actions(env)[-1] == "request_review"
    assert isinstance(env.hub, FakeHub)
    assert (
        NEEDS_HUMAN in env.hub.get(1).labels
        and PENDING not in env.hub.get(1).labels
    )
    comment = next(
        a["body"] for a in env.hub.actions if a["action"] == "comment"
    )
    assert "check values failed" in comment


def test_the_cap_stops_the_run_before_any_call(
    tmp_path: Path, leads_dir: Path, pdfs: Path
) -> None:
    ledger = Ledger(tmp_path / "ledger.db")
    lid = ledger.reserve(
        5.0, 4.8, 7, "claude-opus-5-5"
    )  # moderation spent most of today
    assert lid is not None
    ledger.settle(lid, 4.8, {})
    claude = FakeClaude()
    env = make_env(tmp_path, leads_dir, pdfs, claude, ledger=ledger)
    report = run(env)
    assert report["status"] == "over-budget" and claude.calls == []
    assert actions(env) == []


def test_review_waits_when_the_run_budget_is_spent(
    tmp_path: Path, leads_dir: Path, pdfs: Path
) -> None:
    env = make_env(tmp_path, leads_dir, pdfs, run_budget=2.55)
    report = run(env)
    assert report["status"] == "review-waits"
    assert isinstance(env.hub, FakeHub)
    assert PENDING in env.hub.get(1).labels
    # the next day: the pending PR is reviewed first (in a dry run there is no clone to read it from)
    env.today = TODAY + dt.timedelta(days=1)
    assert run(env)["status"] == "failed"


def test_a_refusal_skips_the_paper(
    tmp_path: Path, leads_dir: Path, pdfs: Path
) -> None:
    env = make_env(
        tmp_path, leads_dir, pdfs, FakeClaude(stop={"draft": "refusal"})
    )
    report = run(env)
    assert report["status"] == "no-changes"
    assert {
        p["reason"] for p in report["papers"] if p["status"] == "skipped"
    } >= {"the model refused"}
    assert actions(env) == []


def test_a_draft_cut_off_is_not_used(
    tmp_path: Path, leads_dir: Path, pdfs: Path
) -> None:
    env = make_env(
        tmp_path, leads_dir, pdfs, FakeClaude(stop={"draft": "max_tokens"})
    )
    assert run(env)["status"] == "no-changes"


def test_a_contribution_that_does_not_apply_is_dropped(
    tmp_path: Path, leads_dir: Path, pdfs: Path
) -> None:
    bad = "```yaml\nchanges:\n  - action: replace\n    collection: references\n    item: {id: NoSuchRef}\n```\n"
    env = make_env(tmp_path, leads_dir, pdfs, FakeClaude({"draft": bad}))
    report = run(env)
    assert report["status"] == "no-changes"
    assert all(
        "does not apply" in p["reason"]
        for p in report["papers"]
        if p["status"] == "dropped"
    )


def test_failing_calls_keep_their_booking(tmp_path: Path) -> None:
    class Broken:
        def __init__(self) -> None:
            self.beta = self

        @property
        def messages(self) -> Broken:
            return self

        def stream(self, **kw: Any) -> Any:
            raise RuntimeError("connection reset")

    ledger = Ledger(tmp_path / "ledger.db")
    b = Budget(ledger, 5.0, 4.0)
    with pytest.raises(RuntimeError):
        b.call(
            Broken(),
            kind="draft",
            model="claude-sonnet-5-5",
            effort="high",
            system=[{"type": "text", "text": "<task>draft</task>"}],
            content=[],
            max_tokens=10,
        )
    assert ledger.spent_today() == pytest.approx(
        1.0
    ) and b.spent == pytest.approx(1.0)
    with pytest.raises(OverBudget):
        Budget(ledger, 1.2, 4.0).call(
            Broken(),
            kind="draft",
            model="claude-sonnet-5-5",
            effort="high",
            system=[],
            content=[],
            max_tokens=10,
        )


# ---- what the code enforces --------------------------------------------------------------------


def _entry(i: str) -> dict[str, Any]:
    return next(dict(e) for e in PLAIN["entries"] if e["id"] == i)


def _contribution(item: dict[str, Any], ref: bool = True) -> str:
    changes: list[dict[str, Any]] = [
        {"action": "replace", "collection": "entries", "item": item}
    ]
    if ref:
        changes.append(
            {
                "action": "add",
                "collection": "references",
                "item": {
                    "id": "Toy2026",
                    "type": "article",
                    "authors": ["A. Toy"],
                    "title": "Toy",
                    "year": 2026,
                    "arxiv": "2612.90001",
                },
            }
        )
    return json.dumps({"changes": changes})  # JSON is YAML


def _levels(text: str) -> dict[str, dict[str, Any]]:
    doc = to_plain(yaml_rt().load(text))
    return {
        c["item"]["id"]: c["item"].get("verification") or {}
        for c in doc["changes"]
    }


ROW = ReadRow("gm_pi_1_1", "Toy2026", "Theorem 1.1", "v1", "the group is Z")


def _checked_item(value: str = "Z") -> dict[str, Any]:
    e = _entry("gm_pi_1_1")
    e["value"] = {"sheaf": value}
    e["citations"] = [
        *e["citations"],
        {"ref": "Toy2026", "locator": "Theorem 1.1"},
    ]
    e["verification"] = {"level": "citation_checked", "note": "read"}
    return e


def test_enforce_keeps_a_check_backed_by_the_read_log() -> None:
    out = enforce(
        _contribution(_checked_item("Gm")),
        [ROW],
        "2612.90001",
        PLAIN,
        "2026-12-07",
        "bot",
    )
    v = _levels(out.text)["gm_pi_1_1"]
    assert (
        v["level"] == "citation_checked"
        and v["by"] == "bot"
        and v["date"] == "2026-12-07"
    )
    assert out.checked == ("gm_pi_1_1",) and out.rows == (ROW,)


@pytest.mark.parametrize(
    "rows",
    [
        [],  # no read-log
        [
            ReadRow("gm_pi_1_1", "Toy2026", "Theorem 9.9", "v1", "x")
        ],  # another locator
        [
            ReadRow(
                "gm_pi_1_1",
                "Morel2012",
                "ms Introduction, Remark 8(1) (p. 9)",
                "",
                "x",
            )
        ],  # not this paper
        [
            ReadRow("other_item", "Toy2026", "Theorem 1.1", "v1", "x")
        ],  # another item
    ],
)
def test_enforce_lowers_an_unsupported_check(rows: list[ReadRow]) -> None:
    out = enforce(
        _contribution(_checked_item("Gm")),
        rows,
        "2612.90001",
        PLAIN,
        "2026-12-07",
        "bot",
    )
    v = _levels(out.text)["gm_pi_1_1"]
    assert v["level"] == "unverified" and v["note"].startswith(
        "Lowered by the leads pipeline"
    )
    assert out.checked == () and len(out.lowered) == 1


def test_enforce_lowers_a_level_the_atlas_does_not_have() -> None:
    # expert_reviewed was retired on 2026-12-07; a draft may still try it
    e = _checked_item()
    e["verification"] = {"level": "expert_reviewed"}
    out = enforce(
        _contribution(e), [ROW], "2612.90001", PLAIN, "2026-12-07", "bot"
    )
    assert _levels(out.text)["gm_pi_1_1"]["level"] == "unverified"


def test_enforce_keeps_an_old_check_when_only_citations_are_added() -> None:
    e = _entry("gm_pi_1_1")
    e["citations"] = [
        *e["citations"],
        {"ref": "Toy2026", "locator": "Remark 2"},
    ]
    out = enforce(
        _contribution(e), [], "2612.90001", PLAIN, "2026-12-07", "bot"
    )
    assert _levels(out.text)["gm_pi_1_1"] == _entry("gm_pi_1_1")["verification"]
    assert out.lowered == ()


def test_enforce_refuses_a_second_hand_citation() -> None:
    e = _checked_item("Gm")
    e["citations"][-1] = {
        "ref": "Toy2026",
        "locator": "Theorem 1.1",
        "second_hand": True,
    }
    out = enforce(
        _contribution(e), [ROW], "2612.90001", PLAIN, "2026-12-07", "bot"
    )
    assert _levels(out.text)["gm_pi_1_1"]["level"] == "unverified"


def test_enforce_and_cost_contracts() -> None:
    with pytest.raises(contrib.ContributionError):  # the declared domain error
        enforce("changes: [", [], "1", PLAIN, "2026-12-07", "bot")
    with pytest.raises(deal.PreContractError):
        cost_of(object(), "gpt-4")  # not a model this pipeline prices


def test_parse_triage_and_to_read() -> None:
    text = json.dumps(
        {
            "decisions": [
                {"key": "arxiv:1", "decision": "read", "reason": "a"},
                {"key": "arxiv:1", "decision": "skip", "reason": "dup"},
                {"key": "doi:10.1/x", "decision": "read", "reason": "no arXiv"},
                {
                    "key": "arxiv:unknown",
                    "decision": "read",
                    "reason": "not a lead",
                },
                {
                    "key": "arxiv:2",
                    "decision": "read",
                    "reason": "ping @someone",
                },
                {"key": "arxiv:3", "decision": "read", "reason": "c"},
            ]
        }
    )
    ds = parse_triage(text, ["arxiv:1", "arxiv:2", "arxiv:3", "doi:10.1/x"])
    assert [d.key for d in ds] == [
        "arxiv:1",
        "doi:10.1/x",
        "arxiv:2",
        "arxiv:3",
    ]
    assert "@​someone" in ds[2].reason
    assert to_read(ds, 2) == ["1", "2"]
    with pytest.raises(WeeklyError):
        parse_triage("not json", [])
    assert to_read([Decision("arxiv:9", "later", "")], 3) == []


def test_split_draft() -> None:
    text = (
        "intro\n```yaml\nchanges: []\n```\n```read-log\n"
        "- {item: a, ref: R, locator: Thm 1, version: v2, paraphrase: p}\n- {item: b}\n```\nnotes"
    )
    y, rows, notes = split_draft(text)
    assert y == "changes: []\n" and rows == [
        ReadRow("a", "R", "Thm 1", "v2", "p")
    ]
    assert notes == "intro\n\n\nnotes"
    assert split_draft("nothing to add") == ("", [], "nothing to add")


def test_iso_week() -> None:
    assert iso_week(dt.date(2026, 12, 7)) == "2026-W50"
    assert iso_week(dt.date(2027, 1, 1)) == "2026-W53"


# ---- the review's verdict ----------------------------------------------------------------------


def test_decide() -> None:
    ok = default_review({})
    assert decide(ok, []).approve
    assert not decide(ok, ["STATUS.md: changed outside the block"]).approve
    data = json.loads(ok)
    data["checks"] = data["checks"][:-1]
    assert not decide(json.dumps(data), []).approve
    data = json.loads(ok)
    data["items"] = [{"id": "x", "ok": False, "note": "wrong value"}]
    assert not decide(json.dumps(data), []).approve
    data = json.loads(ok)
    data["verdict"] = "request_human_review"
    assert not decide(json.dumps(data), []).approve
    v = decide("{", [])
    assert not v.approve and "unusable" in v.reasons[0]
    assert len(CHECKS) == 8


# ---- the gate ----------------------------------------------------------------------------------

ATLAS0 = """references:
  - {id: R1, type: article, authors: [A], title: T, year: 2020}
entries:
  - {id: e1, value: {plain: '0'}, verification: {level: unverified}}
"""


def block(key: str, proof: str = "  sorry") -> str:
    return f"{BEGIN}{key}  sha256:0123456789abcdef\n/-- doc -/\ntheorem {key} : True := by\n{PROOF}\n{proof}\n{END}{key}\n"


LEAN = "lean/AtlasOfSpheres/ClassicalStable/Entries.lean"


def test_gate_passes_a_good_bot_pr() -> None:
    after_atlas = (
        ATLAS0.replace(
            "verification: {level: unverified}",
            "verification: {level: citation_checked}",
        )
        + "  - {id: e2, value: {plain: '1'}}\n"
    )
    before = {
        gate.ATLAS: ATLAS0,
        gate.VERIFICATION: "# Log\n",
        LEAN: "head\n" + block("e1", "  exact trivial"),
    }
    after = {
        gate.ATLAS: after_atlas,
        gate.VERIFICATION: "# Log\n\n- read ... `e1`\n",
        LEAN: "head\n" + block("e1", "  exact trivial") + block("e2"),
    }
    assert gate.check(before, after, ["leads", APPROVED]) == []
    assert gate.check(before, after, None) == []
    assert gate.check(before, after, ["leads"]) == [
        "label leads-approved missing (the reviewer has not approved)"
    ]
    assert gate.check(before, after, [APPROVED, NEEDS_HUMAN]) == [
        "label needs-human present"
    ]


@pytest.mark.parametrize(
    ("path", "old", "new", "expect"),
    [
        ("scripts/x.py", "a", "b", "not a path the bot may change"),
        (".github/workflows/ci.yml", "a", "b", "not a path"),
        ("lean/AtlasOfSpheres/Core.lean", "a", "b", "not a path"),
        ("lean/AtlasOfSpheres/Interface/Motivic.lean", "a", "b", "not a path"),
        (
            "lean/AtlasOfSpheres/Theory/Classical/FirstStem.lean",
            "a",
            "b",
            "not a path",
        ),
        ("lean/AtlasOfSpheres/TauCeti.lean", "a", "b", "not a path"),
        (gate.VERIFICATION, "a\nb\n", "a\nc\n", "append only"),
        (
            gate.STATUS,
            "x\n<!-- status-numbers:begin -->\n1\n<!-- status-numbers:end -->\n",
            "y\n<!-- status-numbers:begin -->\n2\n<!-- status-numbers:end -->\n",
            "outside the status",
        ),
        (
            gate.ATLAS,
            ATLAS0,
            ATLAS0.replace(
                "  - {id: e1, value: {plain: '0'}, verification: {level: unverified}}\n",
                "",
            ),
            "items removed",
        ),
        (
            gate.ATLAS,
            ATLAS0,
            ATLAS0.replace("{level: unverified}", "{level: expert_reviewed}"),
            "is not a level of the atlas",
        ),
        (
            gate.ATLAS,
            ATLAS0,
            ATLAS0.replace("{level: unverified}", "{level: citation_checked}"),
            "not named in the lines added",
        ),
        (
            gate.ATLAS,
            ATLAS0,
            ATLAS0.replace(
                "verification:", "lean: {statement: 'x'}, verification:"
            ),
            "lean.statement",
        ),
        (
            LEAN,
            block("e1", "  exact trivial"),
            block("e1", "  sorry"),
            "proof of e1 changed",
        ),
        (LEAN, block("e1"), "", "block e1 removed"),
        (
            LEAN,
            "",
            block("e9", "  exact (by decide)"),
            "does not start with `sorry`",
        ),
    ],
)
def test_gate_refuses(path: str, old: str, new: str, expect: str) -> None:
    problems = gate.check({path: old}, {path: new}, [APPROVED])
    assert any(expect in p for p in problems), problems


def test_gate_size_limits() -> None:
    many = ATLAS0 + "".join(
        f"  - {{id: n{i}, value: {{plain: '{i}'}}}}\n" for i in range(21)
    )
    problems = gate.check({gate.ATLAS: ATLAS0}, {gate.ATLAS: many}, None)
    assert any("21 items added or changed" in p for p in problems)
    log = "x\n" * 201
    problems = gate.check(
        {gate.VERIFICATION: ""}, {gate.VERIFICATION: log}, None
    )
    assert any("201 lines added" in p for p in problems)


def test_gate_applies_to_bot_prs_only() -> None:
    bot = "spheres-leads-bot"
    assert gate.is_bot_pr(bot, "o/r", "o/r", "leads/2026-W50", bot)
    assert not gate.is_bot_pr("someone", "o/r", "o/r", "leads/2026-W50", bot)
    assert not gate.is_bot_pr(bot, "fork/r", "o/r", "leads/2026-W50", bot)
    assert not gate.is_bot_pr(bot, "o/r", "o/r", "main", bot)


def test_git_env_never_points_at_another_repository(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    # as under a pre-push hook: git would otherwise work on this repository, not the clone
    monkeypatch.setenv("GIT_DIR", str(tmp_path / "outer.git"))
    monkeypatch.setenv("GIT_WORK_TREE", str(tmp_path))
    env = git_env("t")
    assert "GIT_DIR" not in env and "GIT_WORK_TREE" not in env
    assert env["GIT_TERMINAL_PROMPT"] == "0"


def test_gate_cli_on_a_git_repository(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    def g(*args: str) -> None:
        subprocess.run(
            ["git", *args],
            cwd=tmp_path,
            check=True,
            capture_output=True,
            env={**git_env(None), "HOME": str(tmp_path)},
        )

    g("init", "-q", "-b", "main")
    (tmp_path / "data").mkdir()
    (tmp_path / gate.ATLAS).write_text(ATLAS0, encoding="utf-8")
    g("add", ".")
    g("commit", "-qm", "base")
    g("checkout", "-qb", "leads/2026-W50")
    (tmp_path / gate.ATLAS).write_text(
        ATLAS0 + "  - {id: e2, value: {plain: '1'}}\n", encoding="utf-8"
    )
    (tmp_path / "evil.sh").write_text("echo\n", encoding="utf-8")
    g("add", ".")
    g("commit", "-qm", "leads")
    monkeypatch.chdir(tmp_path)
    common = [
        "--base",
        "main",
        "--head",
        "leads/2026-W50",
        "--bot",
        "bot",
        "--branch",
        "leads/2026-W50",
    ]
    assert (
        leads_gate.main([*common, "--author", "bot", "--labels", APPROVED]) == 1
    )
    assert leads_gate.main([*common, "--author", "a-human"]) == 0
    g("rm", "-q", "evil.sh")
    g("commit", "-qm", "fix")
    assert (
        leads_gate.main([*common, "--author", "bot", "--labels", APPROVED]) == 0
    )
    assert leads_gate.main([*common, "--author", "bot"]) == 1


# ---- secrets and the CLI's refusals ------------------------------------------------------------


def test_tokens_stay_out_of_reprs_and_argv() -> None:
    secret = "ghp_example_not_a_real_token"
    assert secret not in repr(RealHub("o/r", secret)) and secret not in repr(
        Clone(Path("x"), "o/r", secret)
    )
    env = git_env(secret)
    assert (
        secret not in env["GIT_CONFIG_VALUE_0"]
    )  # base64 in a header, never a URL
    assert env["GIT_CONFIG_KEY_0"] == "http.https://github.com/.extraheader"


def test_cli_refuses_unsafe_combinations(
    tmp_path: Path, leads_dir: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.delenv("CREDENTIALS_DIRECTORY", raising=False)
    base = [
        "run",
        "--leads",
        str(leads_dir),
        "--out",
        str(tmp_path / "o"),
        "--today",
        "2026-12-07",
    ]
    assert leads_pr.main([*base, "--dry-run", "--github", "real"]) == 2
    assert (
        leads_pr.main(
            [*base, "--github", "real", "--ledger", str(tmp_path / "l.db")]
        )
        == 2
    )
    assert leads_pr.main([*base]) == 2  # a real run needs the ledger
    assert (
        leads_pr.main([*base, "--dry-run", "--claude", "real"]) == 2
    )  # no key file
