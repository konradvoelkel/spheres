"""The Claude draft's prompt stays within a fixed budget for every submission (SPEC §14.2).

Submission #1 (2026-12-17) failed with "prompt is too long: 1120591 tokens > 1000000 maximum": the
whole dataset went into the prompt. These tests build the prompt with the real dataset for a
submission on every item, on every atlas without an item and with every field at its length limit.
"""

from __future__ import annotations

import json
from pathlib import Path
from typing import Any
from urllib.parse import urlsplit

import pytest

from service import draft_context, drafting, web
from service.fake_claude import FakeClient
from service.store import Ledger, Store

ROOT = Path(__file__).resolve().parents[1]
SCHEMA = (ROOT / "schema/atlas.schema.json").read_text(encoding="utf-8")
CONVENTIONS = (ROOT / "web/content/conventions.md").read_text(encoding="utf-8")


@pytest.fixture(scope="module")
def ds() -> draft_context.Dataset:
    return drafting.dataset(ROOT)


def prompt(
    ds: draft_context.Dataset, s: dict[str, Any]
) -> tuple[str, dict[str, Any]]:
    user = drafting.submission_message(s)
    system, report = drafting.context_blocks(ds, s, SCHEMA, CONVENTIONS, user)
    return "".join(b["text"] for b in system) + user, report


def longest(**over: str) -> dict[str, Any]:
    """A submission with every free-text field at the length the public form allows."""
    s: dict[str, Any] = {"id": 9999, "created": "2026-12-21T00:00:00Z"}
    for k in drafting.SUBMISSION_FIELDS:
        s[k] = "x" * web.LIMITS[k]
    s["description"] = (
        "https://github.com/a/b/blob/main/README.md 10.1007/abc arXiv 2101.00001 "
    ) * (web.LIMITS["description"] // 75)
    s.update(over)
    return s


def test_every_item_stays_within_the_budget(ds: draft_context.Dataset) -> None:
    worst = (0, "")
    for it in ds.items:
        s = longest(item=it.id, atlas=it.atlas or "classical_stable")
        text, report = prompt(ds, s)
        n = draft_context.estimate_tokens(text)
        assert n <= draft_context.TOKEN_BUDGET, (it.id, n)
        assert report["est_tokens"] == n
        assert report.get("shown", {}).get("item") == 1, it.id
        worst = max(worst, (n, it.id))
    # the budget is used, not left empty
    assert worst[0] > draft_context.TOKEN_BUDGET * 0.8, worst


def test_every_atlas_without_an_item(ds: draft_context.Dataset) -> None:
    atlases = {it.atlas for it in ds.items if it.atlas} | {"", "nonsense"}
    for a in sorted(atlases):
        text, _ = prompt(ds, longest(item="", atlas=a))
        assert draft_context.estimate_tokens(text) <= draft_context.TOKEN_BUDGET


def test_the_whole_dataset_would_not_fit() -> None:
    """The reason for the excerpt: if this ever fails, the excerpt may no longer be needed."""
    text = (ROOT / "data/atlas.yaml").read_text(encoding="utf-8")
    assert draft_context.estimate_tokens(text) > draft_context.TOKEN_BUDGET


def test_submission_one_sees_its_item_and_its_neighbours(
    ds: draft_context.Dataset,
) -> None:
    s = {
        "id": 1,
        "created": "2026-12-17T00:00:00Z",
        "atlas": "classical_stable",
        "source": '{"k": 11}',
        "base": "integral",
        "item": "toda_stable_stems",
        "reference": "Cubical Agda formalization (2026)",
        "ref_id": "https://github.com/someone/somerepo/blob/main/README.md",
        "proposed_value": r"\mathbb{Z}/504\mathbb{Z}",
    }
    text, report = prompt(ds, s)
    assert "  - id: toda_stable_stems\n" in text
    assert "  - id: Toda1962\n" in text  # cited by the item
    assert "github.com/someone/somerepo" in report["source_needles"]
    assert report["shown"]["naming_item"] >= 3  # efforts and notes on it
    # every id of the dataset is named somewhere, in full or in the index
    for it in ds.items:
        assert it.id in text, it.id
    # the item's text is exactly the file's
    raw = (ROOT / "data/atlas.yaml").read_text(encoding="utf-8")
    assert ds.by_id["toda_stable_stems"].text in raw


def test_an_existing_record_of_the_same_source_is_shown(
    ds: draft_context.Dataset,
) -> None:
    """A second submission about a source the atlas already has finds the record."""
    it, url = next(
        (it, u)
        for it in ds.items
        if it.collection == "efforts"
        for u in draft_context.URL.findall(it.text)
        if urlsplit(u).hostname == "github.com"
    )
    s = longest(item="", atlas="motivic_stable", ref_id=url, description="")
    text, report = prompt(ds, s)
    assert report["shown"].get("same_source", 0) >= 1
    assert it.text in text


@pytest.mark.parametrize(
    ("url", "repository"),
    [
        ("https://github.com/a/repo/blob/main/x.md", "github.com/a/repo"),
        ("https://www.github.com/a/repo.git", "github.com/a/repo"),
        ("https://example.org/github.com/a/repo/x", None),
        ("https://github.com.example.org/a/repo/x", None),
        ("https://notgithub.com/a/repo/x", None),
        ("https://github.com@example.org/a/repo/x", None),
    ],
)
def test_only_a_code_host_itself_names_a_repository(
    url: str, repository: str | None
) -> None:
    """A URL that merely contains "github.com" is searched for as a whole, not as a repository."""
    whole = url.removeprefix("https://").removeprefix("www.")
    expected = [whole] + ([repository] if repository else [])
    assert draft_context.source_needles({"ref_id": url}) == expected


def test_the_draft_sends_the_excerpt_and_records_its_size(
    tmp_path: Path,
) -> None:
    store = Store(tmp_path / "s.db")
    ledger = Ledger(tmp_path / "ledger.db")
    sid = store.add_submission(
        {
            "reference": "Toda 1962",
            "description": "D",
            "item": "toda_stable_stems",
        }
    )
    fake = FakeClient()
    drafting.run(store, ledger, sid, ROOT, lambda: fake)
    s = store.submission(sid)
    assert s is not None and s["draft_state"] == "done"
    meta = json.loads(s["draft_meta"])
    assert 0 < meta["context"]["est_tokens"] <= draft_context.TOKEN_BUDGET
    system = fake.calls[0]["system"]
    assert 'excerpt="yes"' in system[1]["text"]
    assert system[1]["cache_control"] == {"type": "ephemeral"}


class _TooLong(Exception):
    status_code = 400

    def __str__(self) -> str:
        return (
            "Error code: 400 - {'type': 'error', 'error': {'type': "
            "'invalid_request_error', 'message': 'prompt is too long: 1120591 "
            "tokens > 1000000 maximum'}, 'request_id': 'req_x'}"
        )


def test_a_refused_request_is_explained_and_frees_its_booking(
    tmp_path: Path,
) -> None:
    store = Store(tmp_path / "s.db")
    ledger = Ledger(tmp_path / "ledger.db")
    sid = store.add_submission({"reference": "R", "description": "D"})

    class Refusing(FakeClient):
        def _stream(self, **kw: Any) -> Any:
            raise _TooLong

    drafting.run(store, ledger, sid, ROOT, Refusing)
    s = store.submission(sid)
    assert s is not None
    state = s["draft_state"]
    assert state.startswith("error: _TooLong")
    assert drafting.short_state(state) == (
        "error: _TooLong: prompt is too long: 1120591 tokens > 1000000 maximum"
    )
    assert "larger than the model's context" in drafting.explain_state(state)
    assert ledger.spent_today() == 0  # a 400 is not billed
    assert "context" in json.loads(s["draft_meta"])  # kept after the error


@pytest.mark.parametrize(
    ("state", "word"),
    [
        ("error: AuthenticationError: Error code: 401", "key"),
        ("error: RateLimitError: Error code: 429", "rate limit"),
        (
            "error: InternalServerError: Error code: 529 overloaded",
            "overloaded",
        ),
        ("error: APITimeoutError: Request timed out.", "timed out"),
        ("over_cap: today's $5.00 for Claude drafts is used up", "budget"),
        ("interrupted (the moderation process restarted)", "restarted"),
        ("refused", "declined"),
        ("error: ValueError: something else", "failed"),
        ("done", ""),
    ],
)
def test_error_states_read_as_sentences(state: str, word: str) -> None:
    hint = drafting.explain_state(state)
    assert (word in hint) if word else hint == ""


# ---------- a contribution may add an efforts record (submission #1) ------------------------------
EFFORT = """changes:
  - action: add
    collection: efforts
    item:
      id: test_cubical_effort
      kind: formalization
      title: A test formalization
      system: cubical_agda
      status: project_in_progress
      what: Some statements.
      where:
        - url: https://example.org/repo
      checked: {on: '2026-12-21', by: claude-opus-5-5}
"""


def test_a_contribution_adds_an_effort() -> None:
    from atlas.contrib import apply
    from atlas.loader import to_plain, yaml_rt
    from conftest import SCHEMA, small_text

    r = apply(small_text(), EFFORT, SCHEMA)
    assert r.ok, r.errors
    assert r.applied == [("add", "efforts", "test_cubical_effort")]
    after = to_plain(yaml_rt().load(r.text))
    assert after["efforts"][-1]["id"] == "test_cubical_effort"
