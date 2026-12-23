"""The write path (SPEC §14): store, limits, public API, Claude drafting (fake client only),
moderation, publisher. No test talks to the network or to the Claude API."""

from __future__ import annotations

import json
import os
import shutil
import subprocess
import sys
import threading
import urllib.error
import urllib.parse
import urllib.request
from collections.abc import Iterator
from http.server import ThreadingHTTPServer
from pathlib import Path
from typing import Any

import pytest
from conftest import SMALL_AND_REAL, small_repo

from service import drafting, web
from service import mod as modmod
from service.fake_claude import FakeClient
from service.limits import Limiter, Limits
from service.publish import Publisher
from service.store import Ledger, Store, today

ROOT = Path(__file__).resolve().parents[1]
CONTRIB = (ROOT / "tests/fixtures/contribution_ok.yaml").read_text(
    encoding="utf-8"
)
TOKEN_A, TOKEN_B = "a" * 32, "b" * 32


@pytest.fixture
def store(tmp_path: Path) -> Store:
    return Store(tmp_path / "s.db")


@pytest.fixture
def ledger(tmp_path: Path) -> Ledger:
    return Ledger(tmp_path / "ledger.db")


def serve(handler: Any) -> tuple[ThreadingHTTPServer, str]:
    srv = ThreadingHTTPServer(("127.0.0.1", 0), handler)
    threading.Thread(target=srv.serve_forever, daemon=True).start()
    return srv, f"http://127.0.0.1:{srv.server_address[1]}"


def sub(store: Store, sid: int) -> dict[str, Any]:
    s = store.submission(sid)
    assert s is not None, "the submission was just added by the test"
    return s


def req(
    url: str,
    data: Any = None,
    headers: dict[str, str] | None = None,
    method: str | None = None,
) -> tuple[int, str]:
    h = {"Sec-Fetch-Site": "same-origin", **(headers or {})}
    if isinstance(data, dict):
        data = urllib.parse.urlencode(data).encode()
        h.setdefault("Content-Type", "application/x-www-form-urlencoded")
    elif isinstance(data, (list, tuple)) or data is None:
        pass
    r = urllib.request.Request(url, data=data, headers=h, method=method)
    try:
        with urllib.request.urlopen(r) as resp:
            return resp.status, resp.read().decode()
    except urllib.error.HTTPError as e:
        return e.code, e.read().decode()


def post_json(url: str, obj: Any, **kw: Any) -> tuple[int, str]:
    return req(
        url,
        json.dumps(obj).encode(),
        {"Content-Type": "application/json", **kw.get("headers", {})},
    )


# ---------- limits ----------------------------------------------------------------------
def test_limiter_window_and_both_or_none() -> None:
    t = [0.0]
    lim = Limiter(2, 10, clock=lambda: t[0])
    assert lim.take("x") and lim.take("x") and not lim.take("x")
    t[0] = 10.5
    assert lim.take("x")
    per, overall = (
        Limiter(5, 10, clock=lambda: t[0]),
        Limiter(1, 10, clock=lambda: t[0]),
    )
    ls = Limits(per, overall)
    assert ls.take("c1") and not ls.take("c2")
    assert (
        len(per.events["c2"]) == 0
    )  # the refused request was not counted per client


# ---------- store -------------------------------------------------------------------------
def show_all(store: Store) -> None:
    for v in store.vote_list("doubt", moderation=True):
        if not v["shown"]:
            store.show_doubt(v["id"])


def test_doubts_wait_for_moderation(store: Store) -> None:
    store.vote("e1", TOKEN_A, "doubt", "spam")
    store.vote("e1", TOKEN_B, "doubt", None)
    assert (
        store.vote_list("doubt") == []
        and store.counts(["e1"])["e1"]["doubt"] == 0
    )
    a, b = sorted(
        store.vote_list("doubt", moderation=True),
        key=lambda v: v["reason"] or "",
    )
    store.discard_doubt(b["id"])  # "spam"
    store.show_doubt(a["id"])
    assert [v["reason"] for v in store.vote_list("doubt", moderation=True)] == [
        None
    ]
    assert (
        len(store.vote_list("doubt")) == 1
        and store.counts(["e1"])["e1"]["doubt"] == 1
    )
    store.vote(
        "e1", TOKEN_B, "confirm", None
    )  # a doubt turned into a confirmation
    store.vote("e1", TOKEN_B, "doubt", None)  # and back: waits again
    assert store.counts(["e1"])["e1"] == {
        "confirm": 0,
        "doubt": 0,
        "doubt_resolved": 0,
    }
    store.vote("e1", TOKEN_A, "confirm", None)
    store.show_doubt(
        store.vote_list("confirm", moderation=True)[0]["id"]
    )  # no effect on a confirmation
    assert store.counts(["e1"])["e1"]["confirm"] == 1


def test_votes_one_per_browser(store: Store) -> None:
    assert store.vote("e1", TOKEN_A, "confirm", None) == {
        "confirm": 1,
        "doubt": 0,
        "doubt_resolved": 0,
    }
    assert (
        store.vote("e1", TOKEN_A, "confirm", None)["confirm"] == 1
    )  # idempotent
    assert store.vote("e1", TOKEN_A, "doubt", "wrong sign") == {
        "confirm": 0,
        "doubt": 0,
        "doubt_resolved": 0,
    }  # a doubt waits for moderation
    show_all(store)
    assert store.counts(["e1"])["e1"]["doubt"] == 1
    assert store.vote("e1", TOKEN_B, "doubt", None)["doubt"] == 1
    show_all(store)
    assert store.counts(["e1"])["e1"]["doubt"] == 2
    assert store.resolve_doubts("e1", "re-read, fine") == 2
    assert store.counts(["e1"])["e1"] == {
        "confirm": 0,
        "doubt": 0,
        "doubt_resolved": 2,
    }
    assert (
        store.vote("e1", TOKEN_B, "doubt", "still")["doubt"] == 0
    )  # a changed reason waits for moderation again
    show_all(store)
    assert store.counts(["e1"])["e1"]["doubt"] == 1  # and reopens
    assert store.vote("e1", TOKEN_B, None, None)["doubt"] == 0  # withdrawn
    rows = store.vote_list("doubt")
    assert rows and all("token" not in r for r in rows)
    with store.connect() as c:  # never the token itself
        assert TOKEN_A not in json.dumps(
            [dict(r) for r in c.execute("SELECT * FROM votes")]
        )


def test_public_submissions_hide_until_decided(store: Store) -> None:
    sid = store.add_submission(
        {
            "reference": "R",
            "description": "secret D",
            "name": "N. N.",
            "email": "n@x",
            "target": json.dumps({"p": 2, "q": 1}),
        }
    )
    pub = store.public_submissions()[0]
    assert (
        pub["target"] == {"p": 2, "q": 1}
        and "description" not in pub
        and "credit" not in pub
        and "email" not in pub
    )
    store.decide(sid, "rejected", "not a source")
    pub = store.public_submissions()[0]
    assert (
        pub["description"] == "secret D"
        and pub["reason"] == "not a source"
        and "credit" not in pub
    )
    store.update_submission(sid, status="failed")
    pub = store.public_submissions()[0]
    assert (
        pub["status"] == "accepted"
        and pub["credit"] == "N. N."
        and "email" not in pub
        and "error" not in pub
    )


def test_ledger_cap_is_hard(ledger: Ledger) -> None:
    a = ledger.reserve(5.0, 1.5, 1, "m")
    b = ledger.reserve(5.0, 1.5, 2, "m")
    c = ledger.reserve(5.0, 1.5, 3, "m")
    assert a and b and c and ledger.reserve(5.0, 1.5, 4, "m") is None
    ledger.settle(a, 0.2, {"input_tokens": 10})
    assert ledger.spent_today() == pytest.approx(3.2)
    assert ledger.reserve(5.0, 1.5, 4, "m") is not None


def test_the_ledger_is_its_own_database(tmp_path: Path) -> None:
    """Split of 2026-12-21: spheres.db (submissions with e-mail addresses) has no ledger, so the leads
    pipeline, which books in the ledger, needs no access to it (research/leads-pipeline.md §8)."""
    import sqlite3

    Store(tmp_path / "s.db")
    with sqlite3.connect(tmp_path / "s.db") as c:
        tables = {
            r[0]
            for r in c.execute(
                "SELECT name FROM sqlite_master WHERE type = 'table'"
            )
        }
    assert "ledger" not in tables and {"submissions", "votes"} <= tables


def test_the_old_ledger_moves_out_of_spheres_db_once(tmp_path: Path) -> None:
    import sqlite3

    old = tmp_path / "s.db"
    c = sqlite3.connect(
        old
    )  # spheres.db as it was before the split: the ledger inside
    c.execute(
        "CREATE TABLE ledger (id INTEGER PRIMARY KEY, day TEXT NOT NULL, created TEXT NOT NULL, submission INTEGER, "
        "model TEXT, reserved REAL NOT NULL, dollars REAL, input_tokens INTEGER, output_tokens INTEGER, "
        "cache_read INTEGER, cache_write INTEGER, web_searches INTEGER, web_fetches INTEGER, "
        "settled INTEGER NOT NULL DEFAULT 0, note TEXT)"
    )
    c.execute(
        "INSERT INTO ledger (id, day, created, submission, model, reserved, dollars, settled, note) "
        "VALUES (3, '2026-12-01', 't', 1, 'm', 1.5, 0.7, 1, 'old'), (4, ?, 't', 2, 'm', 1.5, NULL, 0, NULL)",
        (today(),),
    )
    c.commit()
    c.close()
    store = Store(
        old
    )  # opening it as before keeps the rows until the ledger takes them
    led = Ledger(tmp_path / "ledger.db")
    assert led.adopt(store.path) == 2
    rows = led.rows()
    assert (
        [r["id"] for r in rows] == [4, 3]
        and rows[1]["note"] == "old"
        and rows[1]["dollars"] == 0.7
    )
    assert led.spent_today() == pytest.approx(
        1.5
    )  # today's open booking still counts against the cap
    with sqlite3.connect(old) as c:
        assert not c.execute(
            "SELECT 1 FROM sqlite_master WHERE name = 'ledger'"
        ).fetchone()
    assert led.adopt(store.path) == 0 and len(led.rows()) == 2  # once
    assert led.reserve(5.0, 1.0, 5, "m") == 5  # ids go on after the old ones
    assert Ledger(tmp_path / "other.db").adopt(tmp_path / "missing.db") == 0


# ---------- public API ----------------------------------------------------------------------
@pytest.fixture
def api(tmp_path: Path, store: Store) -> Iterator[tuple[str, Store, web.App]]:
    aj = tmp_path / "atlas.json"
    aj.write_text(
        json.dumps(
            {
                "atlases": [{"id": "mot"}],
                "entries": [{"id": "e1"}],
                "tables": [{"id": "t1"}],
            }
        )
    )
    app = web.App(store, web.Keys(aj), None)
    srv, base = serve(web.make_handler(app))
    yield base, store, app
    srv.shutdown()


FORM = {
    "reference": "Morel 2012",
    "description": "says so",
    "consent": "2",
    "atlas": "mot",
    "target": "p=2, q=1",
    "source": "a=1,b=0",
    "name": "Ann",
    "email": "ann@example.org",
}


def test_submit(api: tuple[str, Store, web.App]) -> None:
    base, store, _ = api
    assert req(base + "/api/submit", {**FORM, "consent": ""})[0] == 400
    assert (
        req(base + "/api/submit", {**FORM, "consent": "yes"})[0] == 400
    )  # version 1 is no longer accepted
    assert req(base + "/api/submit", {**FORM, "target": "p=2;rm -rf"})[0] == 400
    assert req(base + "/api/submit", {**FORM, "target": "p=inf"})[0] == 400
    assert web.parse_index("n=inf") == '{"n": "inf"}'  # the stable group
    assert (
        req(base + "/api/submit", FORM, {"Sec-Fetch-Site": "cross-site"})[0]
        == 403
    )
    assert req(base + "/api/submit", {**FORM, "website": "spam"})[0] == 200
    st, body = req(base + "/api/submit", FORM)
    assert st == 200 and "#1" in body
    s = sub(store, 1)
    assert (
        json.loads(s["target"]) == {"p": 2, "q": 1}
        and s["email"] == "ann@example.org"
    )
    assert (s["consent"], s["licence"]) == (2, "CC0-1.0")
    assert len(store.submissions()) == 1  # the honeypot one was dropped


def test_submit_rate_limit(api: tuple[str, Store, web.App]) -> None:
    base, _store, _ = api
    codes = [req(base + "/api/submit", FORM)[0] for _ in range(11)]
    assert codes[:10] == [200] * 10 and codes[10] == 429


def test_vote_api(api: tuple[str, Store, web.App]) -> None:
    base, store, _ = api
    assert (
        post_json(
            base + "/api/vote",
            {"key": "e1", "token": "short", "kind": "confirm"},
        )[0]
        == 400
    )
    assert (
        post_json(
            base + "/api/vote",
            {"key": "nope", "token": TOKEN_A, "kind": "confirm"},
        )[0]
        == 400
    )
    assert (
        post_json(
            base + "/api/vote",
            {"key": "e1#1.2", "token": TOKEN_A, "kind": "confirm"},
        )[0]
        == 400
    )  # cells only for tables
    assert (
        post_json(
            base + "/api/vote",
            {"key": "e1", "token": TOKEN_A, "kind": "confirm"},
            headers={"Sec-Fetch-Site": "cross-site"},
        )[0]
        == 403
    )
    assert (
        post_json(
            base + "/api/vote",
            {
                "key": "t1#_.3.0",
                "token": TOKEN_A,
                "kind": "doubt",
                "reason": "typo",
            },
        )[0]
        == 400
    )  # no declaration
    st, body = post_json(
        base + "/api/vote",
        {
            "key": "t1#_.3.0",
            "token": TOKEN_A,
            "kind": "doubt",
            "reason": "typo",
            "consent": "2",
        },
    )
    assert st == 200 and json.loads(body)["counts"]["doubt"] == 0  # waits
    assert store.vote_list("doubt", moderation=True)[0]["reason"] == "typo"
    st, body = req(base + "/api/votes/doubts")
    assert json.loads(body) == []
    show_all(store)
    post_json(
        base + "/api/vote", {"key": "e1", "token": TOKEN_A, "kind": "confirm"}
    )
    st, body = req(
        base + "/api/votes?keys=" + urllib.parse.quote("e1,t1#_.3.0,bogus")
    )
    assert json.loads(body) == {
        "e1": {"confirm": 1, "doubt": 0, "doubt_resolved": 0},
        "t1#_.3.0": {"confirm": 0, "doubt": 1, "doubt_resolved": 0},
    }
    st, body = req(base + "/api/votes/doubts")
    assert (
        json.loads(body)[0]["reason"] is None
        and "typo" not in body
        and "token" not in body
    )  # not yet read
    store.set_reason_public(
        store.vote_list("doubt", moderation=True)[0]["id"], True
    )
    st, body = req(base + "/api/votes/doubts")
    assert json.loads(body)[0]["reason"] == "typo"


# ---------- drafting (fake client) -------------------------------------------------------------
def test_draft_with_fake_claude(store: Store, ledger: Ledger) -> None:
    sid = store.add_submission(
        {
            "reference": "Morel 2012",
            "description": "D",
            "name": "Secret Name",
            "email": "secret@x",
        }
    )
    fake = FakeClient()
    drafting.run(store, ledger, sid, ROOT, lambda: fake)
    s = sub(store, sid)
    assert s["draft_state"] == "done"
    d = json.loads(s["draft"])
    assert (
        d["yaml"].startswith("changes:")
        and "Notes for the moderator" in d["notes"]
    )
    call = fake.calls[0]
    assert call["model"] == "claude-opus-5-5" and call["fallbacks"] == "default"
    assert (
        call["output_config"] == {"effort": "high"}
        and "server-side-fallback-2026-07-01" in call["betas"]
    )
    sent = json.dumps(call["messages"]) + json.dumps(call["system"])
    assert (
        "Secret Name" not in sent
        and "secret@x" not in sent
        and "Morel 2012" in sent
    )
    led = ledger.rows()[0]
    assert led["settled"] == 1 and led["dollars"] == pytest.approx(
        1000 * 4e-6 + 500 * 20e-6 + 30000 * 5e-6
    )


def test_draft_over_cap_does_not_call(store: Store, ledger: Ledger) -> None:
    sid = store.add_submission({"reference": "R", "description": "D"})
    fake = FakeClient()
    drafting.run(store, ledger, sid, ROOT, lambda: fake, cap=1.0)
    assert (
        sub(store, sid)["draft_state"].startswith("over_cap") and not fake.calls
    )


def test_draft_error_is_recorded_and_settled(
    store: Store, ledger: Ledger
) -> None:
    sid = store.add_submission({"reference": "R", "description": "D"})

    def boom() -> None:
        raise RuntimeError("network down")

    drafting.run(store, ledger, sid, ROOT, boom)
    assert sub(store, sid)["draft_state"].startswith("error: RuntimeError")
    assert ledger.rows()[0]["settled"] == 1 and ledger.spent_today() == 0


def test_a_draft_that_fails_midway_keeps_its_reservation(
    store: Store, ledger: Ledger
) -> None:
    """The API may have charged for a call that then failed: book the worst case, not $0."""
    sid = store.add_submission({"reference": "R", "description": "D"})

    class Broken:
        @property
        def beta(self) -> Any:
            raise TimeoutError("stream cut off")

    drafting.run(store, ledger, sid, ROOT, Broken)
    assert sub(store, sid)["draft_state"].startswith("error: TimeoutError")
    assert ledger.spent_today() == drafting.RESERVE


# ---------- moderation ---------------------------------------------------------------------------
@pytest.fixture
def moderation(
    tmp_path: Path, store: Store
) -> Iterator[tuple[str, Store, modmod.Mod]]:
    # the small atlas: an accepted contribution is validated against it (the real one takes ~25 s)
    m = modmod.Mod(
        store,
        Ledger(tmp_path / "ledger.db"),
        small_repo(tmp_path / "small"),
        b"k" * 32,
        FakeClient,
    )
    srv, base = serve(modmod.make_handler(m))
    yield base, store, m
    srv.shutdown()


def test_mod_accept_needs_valid_yaml_and_tokens(
    moderation: tuple[str, Store, modmod.Mod],
) -> None:
    base, store, m = moderation
    sid = store.add_submission(
        {"reference": "R", "description": "D", "item": "deg"}
    )
    st, page = req(f"{base}/mod/s/{sid}")
    assert (
        st == 200 and "action: replace" in page
    )  # skeleton from the item it started from
    acc = f"/mod/s/{sid}/accept"
    assert req(base + acc, {"yaml": CONTRIB, "csrf2": "wrong"})[0] == 403
    assert (
        req(
            base + acc,
            {"yaml": CONTRIB, "csrf2": m.csrf(acc)},
            {"Sec-Fetch-Site": "cross-site"},
        )[0]
        == 403
    )
    st, page = req(
        base + acc,
        {
            "yaml": "changes: [{action: add, collection: entries, item: {id: x}}]",
            "csrf2": m.csrf(acc),
        },
    )
    assert (
        st == 200 and "error" in page and sub(store, sid)["status"] == "pending"
    )
    st, _ = req(base + acc, {"yaml": CONTRIB, "csrf2": m.csrf(acc)})
    s = sub(store, sid)
    assert s["status"] == "accepted" and s["final_yaml"] == CONTRIB
    assert json.loads(s["applied"]) == [
        ["add", "references", "TestRef2026"],
        ["add", "entries", "test_pi_4_0_of_s_3_2"],
    ]


def test_mod_reject_and_resolve(
    moderation: tuple[str, Store, modmod.Mod],
) -> None:
    base, store, m = moderation
    sid = store.add_submission({"reference": "R", "description": "D"})
    rej = f"/mod/s/{sid}/reject"
    req(base + rej, {"reason": "", "csrf": m.csrf(rej)})
    assert (
        sub(store, sid)["status"] == "pending"
    )  # a rejection needs a public reason
    req(base + rej, {"reason": "no such theorem", "csrf": m.csrf(rej)})
    assert sub(store, sid)["status"] == "rejected"
    store.vote("e1", TOKEN_A, "doubt", "?")
    store.vote("e1", TOKEN_B, "doubt", "buy pills")
    rows = store.vote_list("doubt", moderation=True)
    vid = next(v["id"] for v in rows if v["reason"] == "?")
    spam = next(v["id"] for v in rows if v["reason"] == "buy pills")
    req(base + "/mod/doubts/show", {"id": str(vid), "csrf": "forged"})
    assert store.vote_list("doubt") == []
    req(
        base + "/mod/doubts/show",
        {"id": str(vid), "csrf": m.csrf("/mod/doubts/show")},
    )
    req(
        base + "/mod/doubts/discard",
        {"id": str(spam), "csrf": m.csrf("/mod/doubts/discard")},
    )
    assert len(store.vote_list("doubt")) == 1
    assert [v["reason"] for v in store.vote_list("doubt", moderation=True)] == [
        "?"
    ]
    req(
        base + "/mod/doubts/reason",
        {"id": str(vid), "public": "1", "csrf": "forged"},
    )
    assert store.vote_list("doubt")[0]["reason"] is None
    req(
        base + "/mod/doubts/reason",
        {"id": str(vid), "public": "1", "csrf": m.csrf("/mod/doubts/reason")},
    )
    assert store.vote_list("doubt")[0]["reason"] == "?"
    req(
        base + "/mod/doubts/resolve",
        {
            "key": "e1",
            "resolution": "fixed in abc",
            "csrf": m.csrf("/mod/doubts/resolve"),
        },
    )
    assert store.vote_list("doubt")[0]["resolution"] == "fixed in abc"


# ---------- publisher -------------------------------------------------------------------------------
@pytest.fixture(autouse=True)
def _no_outer_git(monkeypatch: pytest.MonkeyPatch) -> None:
    """Under a git hook, GIT_DIR and friends point at the real repository: the
    repositories made here would act on it (`git init --bare` made it bare,
    2026-12-07)."""
    for k in (
        "GIT_DIR",
        "GIT_WORK_TREE",
        "GIT_INDEX_FILE",
        "GIT_OBJECT_DIRECTORY",
        "GIT_ALTERNATE_OBJECT_DIRECTORIES",
        "GIT_COMMON_DIR",
        "GIT_PREFIX",
        "GIT_QUARANTINE_PATH",
        "GIT_NAMESPACE",
    ):
        monkeypatch.delenv(k, raising=False)


def git(cwd: Path, *a: str) -> str:
    return subprocess.run(
        ["git", "-C", str(cwd), *a], check=True, capture_output=True, text=True
    ).stdout


def make_repos(tmp_path: Path, real: bool) -> tuple[Path, Path]:
    """origin (bare) and a clone of it, seeded with the small atlas or with the real one."""
    origin = tmp_path / "origin.git"
    subprocess.run(
        ["git", "init", "--bare", "-q", "-b", "main", str(origin)], check=True
    )
    seed = tmp_path / "seed"
    if real:
        (seed / "data").mkdir(parents=True)
        (seed / "schema").mkdir()
        shutil.copy(ROOT / "data/atlas.yaml", seed / "data/atlas.yaml")
        shutil.copy(
            ROOT / "schema/atlas.schema.json",
            seed / "schema/atlas.schema.json",
        )
        shutil.copytree(
            ROOT / "lean",
            seed / "lean",
            ignore=shutil.ignore_patterns(".lake", "AtlasAudit.lean"),
        )
    else:
        small_repo(seed)
    git(seed.parent, "init", "-q", "-b", "main", str(seed))
    git(seed, "add", ".")
    git(
        seed,
        "-c",
        "user.name=t",
        "-c",
        "user.email=t@t",
        "commit",
        "-qm",
        "seed",
    )
    git(seed, "remote", "add", "origin", str(origin))
    git(seed, "push", "-q", "origin", "main")
    clone = tmp_path / "clone"
    subprocess.run(["git", "clone", "-q", str(origin), str(clone)], check=True)
    return origin, clone


@pytest.fixture
def repos(tmp_path: Path) -> tuple[Path, Path]:
    return make_repos(tmp_path, real=False)


@SMALL_AND_REAL
def test_publisher_commits_pushes_and_builds(
    store: Store, tmp_path: Path, real: bool
) -> None:
    """End to end; every night also on the real atlas and its Lean tree."""
    origin, clone = make_repos(tmp_path, real)
    sid = store.add_submission({"reference": "R", "description": "D"})
    store.decide(sid, "accepted", None, CONTRIB)
    built = tmp_path / "built"
    p = Publisher(
        store, clone, tmp_path / "www", build_cmd=["touch", str(built)]
    )
    assert p.run_once()
    s = sub(store, sid)
    assert s["status"] == "published", s["error"]
    log = git(origin, "log", "-1", "--format=%an|%s", "main")
    assert log.startswith(
        "Atlas of Spheres moderation|Contribution #1: add references/TestRef2026"
    )
    assert (
        git(origin, "rev-parse", "main").strip() == s["commit_sha"]
        and built.exists()
    )
    assert "test_pi_4_0_of_s_3_2" in git(origin, "show", "main:data/atlas.yaml")
    # the new entry's Lean statement is in the same commit (SPEC §15.5)
    changed = git(origin, "show", "--name-only", "--format=", "main")
    assert "lean/AtlasOfSpheres/Unstable/S_3_2.lean" in changed, changed
    assert "theorem test_pi_4_0_of_s_3_2" in git(
        origin, "show", "main:lean/AtlasOfSpheres/Unstable/S_3_2.lean"
    )
    assert not p.run_once()


def test_publisher_sync_fetches_new_tags(
    store: Store, repos: tuple[Path, Path], tmp_path: Path
) -> None:
    """The build names its release by `git describe`: a tag pushed after the clone must arrive."""
    _origin, clone = repos
    seed = tmp_path / "seed"
    git(
        seed,
        "-c",
        "user.name=t",
        "-c",
        "user.email=t@t",
        "tag",
        "-a",
        "v9.9.9",
        "-m",
        "t",
    )
    git(seed, "push", "-q", "origin", "v9.9.9")
    p = Publisher(store, clone, tmp_path / "www", build_cmd=["true"])
    p.sync()
    assert git(clone, "describe", "--tags").strip() == "v9.9.9"


def test_publisher_fails_cleanly_and_retries_build_without_recommitting(
    store: Store, repos: tuple[Path, Path], tmp_path: Path
) -> None:
    origin, clone = repos
    s1 = store.add_submission({"reference": "R", "description": "D"})
    store.decide(s1, "accepted", None, CONTRIB)
    s2 = store.add_submission({"reference": "R2", "description": "D2"})
    store.decide(
        s2, "accepted", None, CONTRIB
    )  # the same ids again: cannot apply twice
    p = Publisher(store, clone, tmp_path / "www", build_cmd=["false"])
    p.run_once()
    a = sub(store, s1)
    assert a["status"] == "failed" and a["commit_sha"] and "build" in a["error"]
    p.run_once()
    assert (
        sub(store, s2)["status"] == "failed"
        and "already has id" in sub(store, s2)["error"]
    )
    head = git(origin, "rev-parse", "main")
    store.update_submission(s1, status="accepted")  # the moderator's "retry"
    p.build_cmd = ["true"]
    p.run_once()
    assert (
        sub(store, s1)["status"] == "published"
        and git(origin, "rev-parse", "main") == head
    )


def test_an_unexpected_error_fails_the_item_not_the_publisher(
    store: Store,
    repos: tuple[Path, Path],
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """A bug in one item (here a KeyError from commit) marks it failed; the next item is served."""
    _, clone = repos
    s1 = store.add_submission({"reference": "R", "description": "D"})
    store.decide(s1, "accepted", None, CONTRIB)
    p = Publisher(store, clone, tmp_path / "www", build_cmd=["true"])

    def broken(_s: dict[str, Any]) -> tuple[str, list[Any]]:
        raise KeyError("lean")

    monkeypatch.setattr(p, "commit", broken)
    p.run_once()
    a = sub(store, s1)
    assert a["status"] == "failed" and "unexpected KeyError" in a["error"]
    assert not p.run_once()  # nothing left: the failed item is not picked again


def test_rebuild_request_is_served_once(
    store: Store, repos: tuple[Path, Path], tmp_path: Path
) -> None:
    _origin, clone = repos
    inc = tmp_path / "incoming"
    inc.mkdir()
    calls = tmp_path / "calls"
    p = Publisher(
        store,
        clone,
        tmp_path / "www",
        incoming=inc,
        build_cmd=["sh", "-c", f"echo x >> {calls}"],
    )
    assert not p.run_once()
    (inc / "rebuild").touch()
    assert p.run_once() and not p.run_once()
    assert calls.read_text().count("x") == 1 and "built" in p.marker.read_text()


def test_contacts_are_purged_after_the_decision(store: Store) -> None:
    sid = store.add_submission(
        {"reference": "R", "description": "D", "email": "a@b", "name": "A"}
    )
    store.decide(sid, "rejected", "r")
    assert store.purge_contacts(180) == 0
    store.update_submission(sid, decided_at="2020-01-01T00:00:00+00:00")
    assert store.purge_contacts(180) == 1
    s = sub(store, sid)
    assert s["email"] is None and s["name"] == "A"


def test_changed_reason_needs_moderation_again(store: Store) -> None:
    store.vote("e1", TOKEN_A, "doubt", "first")
    show_all(store)
    store.set_reason_public(
        store.vote_list("doubt", moderation=True)[0]["id"], True
    )
    store.vote("e1", TOKEN_A, "doubt", "first")  # same text: stays published
    assert store.vote_list("doubt")[0]["reason"] == "first"
    store.vote("e1", TOKEN_A, "doubt", "something else")
    assert store.vote_list("doubt") == []  # the doubt waits again
    v = store.vote_list("doubt", moderation=True)[0]
    assert v["shown"] == 0 and v["reason_public"] == 0


def test_migration_adds_columns(tmp_path: Path) -> None:
    import sqlite3

    db = tmp_path / "old.db"
    c = sqlite3.connect(db)
    c.execute(
        "CREATE TABLE votes (key TEXT NOT NULL, token TEXT NOT NULL, kind TEXT NOT NULL, reason TEXT, "
        "created TEXT NOT NULL, updated TEXT NOT NULL, resolved_at TEXT, resolution TEXT, PRIMARY KEY (key, token))"
    )
    c.execute(
        "INSERT INTO votes VALUES ('e1', 'h', 'doubt', 'r', 't', 't', NULL, NULL)"
    )
    c.commit()
    c.close()
    st = Store(db)
    old = st.vote_list("doubt", moderation=True)[0]
    assert old["reason_public"] == 0 and old["shown"] == 0
    assert st.vote_list("doubt") == []


def test_limit_key_buckets_ipv6_by_64() -> None:
    from service.httputil import limit_key

    assert (
        limit_key("2001:db8:1:2:aaaa::1")
        == limit_key("2001:db8:1:2:bbbb::7")
        == "2001:db8:1:2::/64"
    )
    assert limit_key("2001:db8:1:3::1") != limit_key("2001:db8:1:2::1")
    assert (
        limit_key("::ffff:192.0.2.7") == "192.0.2.7"
        and limit_key("192.0.2.7") == "192.0.2.7"
    )
    assert limit_key("not an ip") == "not an ip"


def test_bounded_server_caps_handler_threads() -> None:
    import socket
    import time
    from http.server import BaseHTTPRequestHandler

    from service.httputil import BoundedServer

    inside, peak, lock = [0], [0], threading.Lock()

    class Slow(BaseHTTPRequestHandler):
        timeout = 5.0

        def log_message(self, *a: Any) -> None:
            pass

        def do_GET(self) -> None:
            with lock:
                inside[0] += 1
                peak[0] = max(peak[0], inside[0])
            time.sleep(0.2)
            with lock:
                inside[0] -= 1
            self.send_response(204)
            self.end_headers()

    srv = BoundedServer(("127.0.0.1", 0), Slow, at_once=2)
    threading.Thread(target=srv.serve_forever, daemon=True).start()
    url = f"http://127.0.0.1:{srv.server_address[1]}/"
    ts = [
        threading.Thread(target=lambda: urllib.request.urlopen(url).read())
        for _ in range(6)
    ]
    for t in ts:
        t.start()
    for t in ts:
        t.join()
    assert peak[0] == 2
    # a client that connects and says nothing is dropped after the handler's timeout, freeing its place
    Slow.timeout = 0.3
    s1 = socket.create_connection(("127.0.0.1", int(srv.server_address[1])))
    s2 = socket.create_connection(("127.0.0.1", int(srv.server_address[1])))
    time.sleep(0.6)
    assert urllib.request.urlopen(url, timeout=3).status == 204
    s1.close()
    s2.close()
    srv.shutdown()


VERIFIED = CONTRIB.replace(
    "verification: {level: unverified, note: test}",
    "verification: {level: citation_checked, by: konrad, date: 2026-12-04}",
)


def test_accept_refuses_raised_verification_without_statement(
    moderation: tuple[str, Store, modmod.Mod],
    store: Store,
    repos: tuple[Path, Path],
    tmp_path: Path,
) -> None:
    base, store, m = moderation
    assert VERIFIED != CONTRIB
    sid = store.add_submission({"reference": "R", "description": "D"})
    acc = f"/mod/s/{sid}/accept"
    _st, page = req(base + acc, {"yaml": VERIFIED, "csrf2": m.csrf(acc)})
    assert (
        "Not accepted" in page
        and "test_pi_4_0_of_s_3_2 (citation_checked)" in page
    )
    assert sub(store, sid)["status"] == "pending"
    req(
        base + acc,
        {
            "yaml": VERIFIED,
            "csrf2": m.csrf(acc),
            "read_locator": "yes",
            "read_note": "",
        },
    )
    assert sub(store, sid)["status"] == "pending"  # the note is required too
    req(
        base + acc,
        {
            "yaml": VERIFIED,
            "csrf2": m.csrf(acc),
            "read_locator": "yes",
            "read_note": "TestRef v2, Thm 1, p. 3",
        },
    )
    s = sub(store, sid)
    assert (
        s["status"] == "accepted"
        and s["read_note"] == "TestRef v2, Thm 1, p. 3"
    )
    # the publisher writes the note into docs/VERIFICATION.md in the same commit
    origin, clone = repos
    Publisher(store, clone, tmp_path / "www", build_cmd=["true"]).run_once()
    assert sub(store, sid)["status"] == "published"
    changed = git(origin, "show", "--name-only", "--format=", "main").split()
    assert sorted(changed) == [
        "data/atlas.yaml",
        "docs/VERIFICATION.md",
        "lean/AtlasOfSpheres/Unstable/S_3_2.lean",  # the new entry's statement
    ]
    log = git(origin, "show", "main:docs/VERIFICATION.md")
    assert (
        "contribution #1" in log
        and "> TestRef v2, Thm 1, p. 3" in log
        and "`test_pi_4_0_of_s_3_2` (citation_checked)" in log
    )


def test_unverified_contribution_needs_no_statement(
    moderation: tuple[str, Store, modmod.Mod],
) -> None:
    base, store, m = moderation
    sid = store.add_submission({"reference": "R", "description": "D"})
    req(
        f"{base}/mod/s/{sid}/accept",
        {"yaml": CONTRIB, "csrf2": m.csrf(f"/mod/s/{sid}/accept")},
    )
    s = sub(store, sid)
    assert s["status"] == "accepted" and s["read_note"] is None


def test_mod_on_a_socket_file(tmp_path: Path, store: Store) -> None:
    import http.client
    import socket
    import stat

    from service.httputil import BoundedUnixServer

    path = tmp_path / "mod.sock"
    path.write_text("stale")  # a regular file is never removed
    with pytest.raises(OSError):
        BoundedUnixServer(
            str(path),
            modmod.make_handler(
                modmod.Mod(
                    store,
                    Ledger(tmp_path / "ledger.db"),
                    ROOT,
                    b"k" * 32,
                    FakeClient,
                )
            ),
        )
    path.unlink()
    srv = BoundedUnixServer(
        str(path),
        modmod.make_handler(
            modmod.Mod(
                store,
                Ledger(tmp_path / "ledger.db"),
                ROOT,
                b"k" * 32,
                FakeClient,
            )
        ),
    )
    threading.Thread(target=srv.serve_forever, daemon=True).start()
    assert stat.S_IMODE(path.stat().st_mode) == 0o660

    class Conn(http.client.HTTPConnection):
        def connect(self) -> None:
            self.sock = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
            self.sock.connect(str(path))

    c = Conn("localhost")
    c.request("GET", "/mod/")
    r = c.getresponse()
    assert r.status == 200 and b"Moderation" in r.read()
    srv.shutdown()
    srv.server_close()
    srv2 = BoundedUnixServer(
        str(path),
        modmod.make_handler(
            modmod.Mod(
                store,
                Ledger(tmp_path / "ledger.db"),
                ROOT,
                b"k" * 32,
                FakeClient,
            )
        ),
    )  # stale socket replaced
    srv2.server_close()


@pytest.mark.skipif(shutil.which("uv") is None, reason="needs uv")
def test_server_requirements_match_the_lockfile() -> None:
    """site/deploy-app.sh installs service/requirements.txt on the server; it must be uv.lock's."""
    want = subprocess.run(
        [
            "uv",
            "export",
            "--frozen",
            "--no-dev",
            "--no-emit-project",
            "--format",
            "requirements-txt",
            "--no-header",
        ],
        cwd=ROOT,
        capture_output=True,
        text=True,
        check=True,
    ).stdout
    have = "".join(
        line
        for line in (ROOT / "service/requirements.txt")
        .read_text()
        .splitlines(keepends=True)
        if not line.startswith("#")
    )
    assert have == want, (
        "re-export service/requirements.txt (command in its first lines)"
    )
    assert "--hash=sha256:" in have


@pytest.fixture(scope="module")
def shipped(tmp_path_factory: pytest.TempPathFactory) -> Path:
    """What site/deploy-app.sh puts on the server: its own lines from the first `mkdir` to the first connection."""
    app = tmp_path_factory.mktemp("app")
    text = (ROOT / "site/deploy-app.sh").read_text(encoding="utf-8")
    start, end = (
        text.index('mkdir -p "$out/service"'),
        text.index("step='connect'"),
    )
    assert start < end and "ssh" not in text[start:end].lower()
    subprocess.run(
        ["bash", "-euc", text[start:end]],
        cwd=ROOT,
        env={**os.environ, "out": str(app)},
        check=True,
    )
    return app


def isolated(app: Path, *args: str) -> None:
    """Python in the copy, with no path to this checkout."""
    r = subprocess.run(
        [sys.executable, "-I", *args], cwd=app, capture_output=True, text=True
    )
    assert r.returncode == 0, r.stderr


def test_deploy_app_ships_every_script_the_service_imports(
    shipped: Path,
) -> None:
    """The allowlist of site/deploy-app.sh is all the server gets: import from a copy of it."""
    isolated(
        shipped,
        "-c",
        f"import sys; sys.path.insert(0, {str(shipped)!r})\n"
        "import service.web, service.mod, service.publish, service.drafting\n"
        "import fmt_atlas, validate_atlas, sync_lean_stubs\n",
    )


def test_deploy_app_ships_every_script_the_leads_import(shipped: Path) -> None:
    """Each module of the leads pipeline and of what it ships with can be imported from the copy alone."""
    modules = [
        f"{package}.{f.stem}"
        for package in ("leads", "literature", "atlas")
        for f in sorted((shipped / "scripts" / package).glob("[!_]*.py"))
    ]
    assert {"leads.daily", "leads.weekly", "literature.arxiv"} <= set(modules)
    isolated(
        shipped,
        "-c",
        "import importlib, sys\n"
        f"sys.path[:0] = [{str(shipped / 'scripts')!r}, {str(shipped)!r}]\n"
        f"for name in {modules!r}:\n"
        "    importlib.import_module(name)\n"
        "from leads.daily import load_config, schema_errors\n"
        "load_config(), schema_errors('')  # the two files they read\n",
    )


@pytest.mark.parametrize(
    "program", ["find_leads", "leads_pr", "status_numbers"]
)
def test_the_leads_programs_start_from_what_is_shipped(
    shipped: Path, program: str
) -> None:
    isolated(shipped, f"scripts/{program}.py", "--help")
