"""The write path (SPEC §14): store, limits, public API, Claude drafting (fake client only),
moderation, publisher. No test talks to the network or to the Claude API."""

from __future__ import annotations

import json
import os
import re
import shutil
import sqlite3
import subprocess
import sys
import threading
import urllib.error
import urllib.parse
import urllib.request
from collections.abc import Iterator
from concurrent.futures import ThreadPoolExecutor
from http.server import ThreadingHTTPServer
from pathlib import Path
from typing import Any

import pytest
from atlas import contrib
from atlas.loader import yaml_rt
from conftest import SMALL_AND_REAL, small_repo

from service import drafting, web
from service import mod as modmod
from service.fake_claude import FakeClient
from service.limits import Limiter, Limits
from service.publish import Publisher
from service.store import MIGRATIONS, SCHEMA, Ledger, Store, today

ROOT = Path(__file__).resolve().parents[1]
CONTRIB = (ROOT / "tests/fixtures/contribution_ok.yaml").read_text(
    encoding="utf-8"
)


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


def test_two_programs_share_one_cap(ledger: Ledger) -> None:
    """The moderation and the leads pipeline book in the same file, each with a `Ledger` of its own, so the
    lock inside the object does not help: the database has to refuse what would pass the cap."""
    ready = threading.Barrier(8)
    got: list[int | None] = []

    def book() -> None:
        own = Ledger(ledger.path)
        ready.wait()
        got.append(own.reserve(5.0, 1.5, 1, "m"))

    threads = [threading.Thread(target=book) for _ in range(8)]
    for t in threads:
        t.start()
    for t in threads:
        t.join()
    assert len(got) == 8 and sum(x is not None for x in got) == 3
    assert ledger.spent_today() == pytest.approx(4.5)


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
    assert (
        "ledger" not in tables
        and tables >= {"submissions"}
        and "votes" not in tables
    )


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
def api(store: Store) -> Iterator[tuple[str, Store, web.App]]:
    app = web.App(store, None)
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


def test_the_form_says_what_is_wrong(api: tuple[str, Store, web.App]) -> None:
    base, store, _ = api
    for wrong, said in (
        ({"proposed_status": "certain"}, "<li>status</li>"),
        ({"description": ""}, "reference and description are required"),
        ({"description": "", "about": "mistake"}, "a description is required"),
        ({"about": "praise"}, "kind of submission"),
        ({"name": "n" * 201}, "<li>name</li>"),
    ):
        st, body = req(base + "/api/submit", {**FORM, **wrong})
        assert st == 400 and said in body, (wrong, body)
    assert store.submissions() == []


def test_a_malformed_request_gets_an_answer(
    api: tuple[str, Store, web.App],
) -> None:
    base, store, _ = api
    many = {**FORM, **{f"x{i}": "1" for i in range(100)}}
    assert req(base + "/api/submit", many)[0] == 413
    for twice in ("p=2,p=3", "n=3,n=inf", "n=inf,n=3"):
        assert req(base + "/api/submit", {**FORM, "target": twice})[0] == 400
    assert store.submissions() == []


def test_submit_rate_limit(api: tuple[str, Store, web.App]) -> None:
    base, _store, _ = api
    codes = [req(base + "/api/submit", FORM)[0] for _ in range(11)]
    assert codes[:10] == [200] * 10 and codes[10] == 429


def test_report_a_mistake(api: tuple[str, Store, web.App]) -> None:
    """SPEC §14.3: the same form and queue; only here may the reference be missing."""
    base, store, _ = api
    report = {
        "about": "mistake",
        "description": "wrong sign",
        "consent": "2",
        "item": "e1",
    }
    assert req(base + "/api/submit", {**report, "about": ""})[0] == 400
    assert req(base + "/api/submit", {**report, "about": "praise"})[0] == 400
    assert req(base + "/api/submit", {**report, "description": ""})[0] == 400
    assert req(base + "/api/submit", report)[0] == 200
    s = sub(store, 1)
    assert (s["about"], s["reference"], s["item"]) == ("mistake", "", "e1")
    public = json.loads(req(base + "/api/submissions")[1])[0]
    assert public["about"] == "mistake" and "description" not in public
    assert "reports a mistake" in drafting.submission_message(s)
    assert "reports a mistake" not in drafting.submission_message(
        {**s, "about": None}
    )


def test_the_votes_are_gone(api: tuple[str, Store, web.App]) -> None:
    base, _store, _ = api
    assert (
        post_json(base + "/api/vote", {"key": "e1", "kind": "confirm"})[0]
        == 404
    )
    for path in ("/api/votes", "/api/votes/doubts", "/api/votes/confirmations"):
        assert req(base + path)[0] == 404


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


def test_the_queue_lists_each_submission_under_its_state(
    moderation: tuple[str, Store, modmod.Mod],
) -> None:
    base, store, _ = moderation
    new = store.add_submission(
        {"reference": "Toda <1962>", "description": "D", "atlas": "cl"}
    )
    slip = store.add_submission(
        {"reference": "R2", "description": "D", "about": "mistake"}
    )
    old = store.add_submission({"reference": "R3", "description": "D"})
    store.decide(old, "rejected", "no")
    st, page = req(f"{base}/mod/")
    assert st == 200
    heads = re.findall(r"<h2>(\w+) \((\d+)\)</h2>", page)
    assert heads == [
        ("Pending", "2"),
        ("Failed", "0"),
        ("Accepted", "0"),
        ("Published", "0"),
        ("Noted", "0"),
        ("Rejected", "1"),
    ]
    rows = dict(re.findall(r'<tr><td><a href="/mod/s/(\d+)">(.*?)</tr>', page))
    assert set(rows) == {str(new), str(slip), str(old)}
    assert "Toda &lt;1962&gt;" in rows[str(new)]
    assert ["Mistake" in rows[str(i)] for i in (new, slip, old)] == [
        False,
        True,
        False,
    ]
    assert page.count("<table") == page.count("</table>") == 2


def test_the_template_is_the_item_that_the_sender_started_from(
    moderation: tuple[str, Store, modmod.Mod],
) -> None:
    _, store, m = moderation
    sid = store.add_submission(
        {"reference": "R", "description": "D", "item": "vanish"}
    )
    text = modmod.skeleton(sub(store, sid), m.atlas_text())
    (change,) = yaml_rt().load(text)["changes"]
    assert (change["action"], change["collection"]) == ("replace", "rules")
    assert change["item"]["id"] == "vanish"
    # sent back as it is, it changes nothing and is valid
    assert contrib.apply(m.atlas_text(), text, m.schema).ok


def test_a_draft_does_not_survive_a_restart(
    moderation: tuple[str, Store, modmod.Mod],
) -> None:
    _, store, m = moderation
    one, two = (
        store.add_submission({"reference": "R", "description": "D"})
        for _ in range(2)
    )
    store.update_submission(one, draft_state="running")
    store.update_submission(two, draft_state="done")
    modmod.Mod(store, m.ledger_db, m.repo, b"k" * 32, FakeClient)
    assert str(sub(store, one)["draft_state"]).startswith("interrupted")
    assert sub(store, two)["draft_state"] == "done"


def test_the_cost_page_says_what_was_paid_and_what_is_booked(
    moderation: tuple[str, Store, modmod.Mod],
) -> None:
    base, _, m = moderation
    paid = m.ledger_db.reserve(5.0, 1.5, 7, "claude-x")
    m.ledger_db.reserve(5.0, 1.25, 0, "claude-y")
    assert paid
    m.ledger_db.settle(paid, 0.2, {"input_tokens": 10})
    st, page = req(f"{base}/mod/ledger")
    rows = re.findall(r"<tr><td>(.*?)</tr>", page)
    assert st == 200 and len(rows) == 2 and "Today $1.45 of" in page
    assert "leads pipeline" in rows[0] and "booked $1.25" in rows[0]
    assert "#7" in rows[1] and "<td>$0.20</td>" in rows[1]


def test_mod_answers_a_malformed_request(
    moderation: tuple[str, Store, modmod.Mod],
) -> None:
    base, store, m = moderation
    sid = store.add_submission({"reference": "R", "description": "D"})
    huge = f"{base}/mod/s/{'9' * 20}"
    assert req(huge)[0] == 404 and req(huge + "/reject", {})[0] == 404
    for act, field in (("validate", "csrf"), ("accept", "csrf2")):
        path = f"/mod/s/{sid}/{act}"
        assert req(base + path, {"yaml": "x", field: "é"})[0] == 403
    path = f"/mod/s/{sid}/validate"
    st, page = req(base + path, {"yaml": "a: 2026-13-40", "csrf": m.csrf(path)})
    assert st == 200 and "Cannot apply" in page


def test_mod_reject(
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


def test_mod_note(
    moderation: tuple[str, Store, modmod.Mod],
) -> None:
    base, store, m = moderation
    sid = store.add_submission(
        {"reference": "R", "description": "D", "name": "N. N."}
    )
    note = f"/mod/s/{sid}/note"
    assert "Noted, no change" in req(f"{base}/mod/s/{sid}")[1]
    assert req(base + note, {"reason": "x", "csrf": "foreign"})[0] == 403
    req(base + note, {"reason": " ", "csrf": m.csrf(note)})
    assert sub(store, sid)["status"] == "pending"  # it needs a public answer
    req(base + note, {"reason": "we have it", "csrf": m.csrf(note)})
    pub = store.public_submissions()[0]
    assert (pub["status"], pub["reason"]) == ("noted", "we have it")
    assert pub["description"] == "D" and pub["decided_at"]
    assert "credit" not in pub  # the name is credit for an accepted one only
    assert store.next_accepted() is None  # nothing for the publisher
    rej = f"/mod/s/{sid}/reject"
    req(base + rej, {"reason": "no", "csrf": m.csrf(rej)})
    assert sub(store, sid)["status"] == "noted"  # decided once


def test_a_database_from_before_the_state_noted(tmp_path: Path) -> None:
    db = tmp_path / "spheres.db"
    old = SCHEMA.replace("'noted',", "")
    assert old != SCHEMA
    with sqlite3.connect(db) as c:
        # as on the server; the switch itself does not wait for a lock, so three starts could collide on it
        c.execute("PRAGMA journal_mode=WAL")
        c.executescript(old)
        for _, col, decl in MIGRATIONS:
            c.execute(f"ALTER TABLE submissions ADD COLUMN {col} {decl}")
        c.execute(
            "INSERT INTO submissions (id, created, status, reference, description, email, about) "
            "VALUES (7, 't', 'pending', 'R', 'D', 'n@x', 'mistake')"
        )
    c.close()
    # the three services start at the same time
    with ThreadPoolExecutor(3) as pool:
        stores = list(pool.map(lambda _: Store(db), range(3)))
    (row,) = stores[0].submissions()
    assert (row["id"], row["email"], row["about"]) == (7, "n@x", "mistake")
    stores[1].decide(7, "noted", "we have it")
    assert sub(stores[2], 7)["status"] == "noted"
    assert stores[0].add_submission({"reference": "R", "description": "D"}) == 8
    with pytest.raises(sqlite3.IntegrityError):
        stores[0].update_submission(8, status="else")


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


def push_from_elsewhere(seed: Path, name: str) -> str:
    """Somebody else's commit on origin/main, which the publisher's clone does not have yet."""
    (seed / name).write_text("x\n", encoding="utf-8")
    git(seed, "fetch", "-q", "origin")
    git(seed, "reset", "-q", "--soft", "origin/main")
    git(seed, "add", name)
    who = ("-c", "user.name=t", "-c", "user.email=t@t")
    git(seed, *who, "commit", "-qm", name, "--", name)
    git(seed, "push", "-q", "origin", "main")
    return git(seed, "rev-parse", "HEAD").strip()


def test_publisher_builds_nothing_from_a_state_it_could_not_fetch(
    store: Store, repos: tuple[Path, Path], tmp_path: Path
) -> None:
    origin, clone = repos
    before = git(clone, "rev-parse", "HEAD")
    sid = store.add_submission({"reference": "R", "description": "D"})
    store.decide(sid, "accepted", None, CONTRIB)
    p = Publisher(store, clone, tmp_path / "www", build_cmd=["touch", "built"])
    away = origin.rename(tmp_path / "away.git")
    p.run_once()
    s = sub(store, sid)
    assert s["status"] == "failed" and "git fetch" in s["error"]
    assert not s["commit_sha"] and git(clone, "rev-parse", "HEAD") == before
    assert not (clone / "built").exists()
    # published but not built: the retry builds what is on origin by then
    away.rename(origin)
    store.update_submission(sid, status="accepted")
    p.build_cmd = ["false"]
    p.run_once()
    assert sub(store, sid)["commit_sha"]
    newer = push_from_elsewhere(tmp_path / "seed", "later.txt")
    store.update_submission(sid, status="accepted")
    p.build_cmd = ["test", "-f", "later.txt"]
    p.run_once()
    assert sub(store, sid)["status"] == "published"
    assert git(clone, "rev-parse", "HEAD").strip() == newer


def test_publisher_starts_from_origin_whatever_its_clone_holds(
    store: Store, repos: tuple[Path, Path], tmp_path: Path
) -> None:
    """Left over from a run that broke off: a changed file, a commit never pushed, a new file. None of it
    may reach the site or the repository, and what others pushed meanwhile must."""
    origin, clone = repos
    other = push_from_elsewhere(tmp_path / "seed", "other.txt")
    (clone / "unpushed.txt").write_text("x\n", encoding="utf-8")
    git(clone, "add", "unpushed.txt")
    who = ("-c", "user.name=t", "-c", "user.email=t@t")
    git(clone, *who, "commit", "-qm", "never pushed")
    with (clone / "data/atlas.yaml").open("a", encoding="utf-8") as fh:
        fh.write("broken: [\n")
    (clone / "untracked.txt").write_text("x\n", encoding="utf-8")
    sid = store.add_submission({"reference": "R", "description": "D"})
    store.decide(sid, "accepted", None, CONTRIB)
    p = Publisher(store, clone, tmp_path / "www", build_cmd=["true"])
    p.run_once()
    s = sub(store, sid)
    assert s["status"] == "published", s["error"]
    assert git(origin, "rev-parse", "main~1").strip() == other
    files = git(origin, "ls-tree", "--name-only", "main").split()
    assert "other.txt" in files and "unpushed.txt" not in files
    assert not (clone / "untracked.txt").exists()


@pytest.mark.parametrize("times", [1, 2])
def test_a_rejected_push_starts_over_once(
    store: Store,
    repos: tuple[Path, Path],
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
    times: int,
) -> None:
    """Somebody pushes between the publisher's fetch and its push: once, and it commits again on top of that;
    twice, and the submission fails with the reason, nothing is built and nothing of it is on main."""
    origin, clone = repos
    built = tmp_path / "built"
    p = Publisher(
        store, clone, tmp_path / "www", build_cmd=["touch", str(built)]
    )
    plain = p.git
    others: list[str] = []

    def git_with_a_rival(
        *args: str, check: bool = True
    ) -> subprocess.CompletedProcess[str]:
        if args[0] == "push" and len(others) < times:
            name = f"other{len(others)}.txt"
            others.append(push_from_elsewhere(tmp_path / "seed", name))
        return plain(*args, check=check)

    monkeypatch.setattr(p, "git", git_with_a_rival)
    sid = store.add_submission({"reference": "R", "description": "D"})
    store.decide(sid, "accepted", None, CONTRIB)
    p.run_once()
    s, head = sub(store, sid), git(origin, "rev-parse", "main").strip()
    if times == 1:
        assert s["status"] == "published" and s["commit_sha"] == head
        assert git(origin, "rev-parse", "main~1").strip() == others[0]
    else:
        assert s["status"] == "failed" and "push:" in s["error"]
        assert not s["commit_sha"]  # so a retry commits again
        assert head == others[1] and not built.exists()


def test_publisher_refuses_what_the_validator_refuses_today(
    store: Store, repos: tuple[Path, Path], tmp_path: Path
) -> None:
    """The moderator validated against an older state; the check before the commit is the one that counts."""
    origin, clone = repos
    before = git(origin, "rev-parse", "main")
    bad = CONTRIB.replace("{ref: TestRef2026", "{ref: NoSuchRef2026")
    assert bad != CONTRIB
    sid = store.add_submission({"reference": "R", "description": "D"})
    store.decide(sid, "accepted", None, bad)
    p = Publisher(store, clone, tmp_path / "www", build_cmd=["true"])
    p.run_once()
    s = sub(store, sid)
    assert s["status"] == "failed", s
    assert "invalid on the current dataset" in s["error"]
    assert git(origin, "rev-parse", "main") == before


def test_a_rebuild_takes_origin_and_a_failing_one_is_not_repeated(
    store: Store, repos: tuple[Path, Path], tmp_path: Path
) -> None:
    """A deploy builds what is on GitHub now. If the build fails, the marker says so and the request counts as
    served: it is written before the build, so that a publisher killed in the middle does not loop either."""
    _origin, clone = repos
    inc = tmp_path / "incoming"
    inc.mkdir()
    p = Publisher(store, clone, tmp_path / "www", incoming=inc)
    push_from_elsewhere(tmp_path / "seed", "other.txt")
    p.build_cmd = ["sh", "-c", f"test -f other.txt && test -s {p.marker}"]
    (inc / "rebuild").touch()
    assert p.run_once()
    assert "built" in p.marker.read_text(), p.marker.read_text()
    p.build_cmd = ["sh", "-c", "echo no room >&2; exit 1"]
    asked = (
        (inc / "rebuild").stat().st_mtime
    )  # a second deploy, after the first
    os.utime(p.marker, (asked - 5, asked - 5))
    assert p.run_once()
    said = p.marker.read_text()
    assert "FAILED" in said and "no room" in said
    assert not p.run_once()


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


def test_an_old_database_loses_its_votes_and_keeps_its_submissions(
    tmp_path: Path,
) -> None:
    import sqlite3

    db = tmp_path / "old.db"
    Store(db).add_submission({"reference": "R", "description": "D"})
    with sqlite3.connect(db) as c:
        c.execute("ALTER TABLE submissions DROP COLUMN about")
        c.execute(
            "CREATE TABLE votes (key TEXT, token TEXT, kind TEXT, reason TEXT)"
        )
        c.execute("INSERT INTO votes VALUES ('e1', 'h', 'doubt', 'r')")
    st = Store(db)
    assert sub(st, 1)["reference"] == "R" and sub(st, 1)["about"] is None
    with st.connect() as c:
        assert not c.execute(
            "SELECT 1 FROM sqlite_master WHERE name = 'votes'"
        ).fetchone()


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
        "import service.web, service.mod, service.publish, service.drafting, service.notify\n"
        "import fmt_atlas, validate_atlas, sync_lean_stubs\n",
    )


def test_what_deploy_app_ships_can_check_the_atlas(shipped: Path) -> None:
    """The validator also reads files (the Ext tables): run it on the whole atlas from the copy, as /mod does."""
    isolated(
        shipped,
        "scripts/validate_atlas.py",
        str(ROOT / "data/atlas.yaml"),
        str(ROOT / "schema/atlas.schema.json"),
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


def test_a_deleted_address_is_gone_from_the_file_too(tmp_path: Path) -> None:
    """The privacy page: the e-mail address is deleted six months after the decision. SQLite only marks the place of what is
    deleted as free, unless it is told to overwrite it."""
    store = Store(tmp_path / "s.db")
    address = "somebody.with.a.long.address@example.org"
    sid = store.add_submission(
        {"reference": "R", "description": "D", "email": address}
    )
    store.decide(sid, "rejected", "no")

    def files() -> bytes:
        return b"".join(p.read_bytes() for p in tmp_path.iterdir())

    assert address.encode() in files()
    assert store.purge_contacts(days=-1) == 1
    assert address.encode() not in files()
