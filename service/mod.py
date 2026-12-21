"""The moderation app under /mod/ (SPEC §14.2). Caddy puts basic_auth in front of it; this process
listens on 127.0.0.1 only. It is the only process with a way out (to api.anthropic.com).

    uv run python -m service.mod --state DIR --repo /srv/spheres/repo [--port 4325 | --socket PATH] [--anthropic-key-file F]

On the server it listens on a socket file only Caddy may open (--socket): on a port, every other local
service could reach the moderation past basic auth.
"""

from __future__ import annotations

import argparse
import difflib
import hashlib
import hmac
import io
import json
import re
import secrets
import sys
import threading
import urllib.parse
from collections.abc import Callable
from http.server import BaseHTTPRequestHandler
from pathlib import Path
from typing import Any

from ruamel.yaml.comments import CommentedMap, CommentedSeq

from service import draft_context, drafting
from service.httputil import (
    HANDLER_TIMEOUT,
    BodyTooLarge,
    BoundedServer,
    BoundedUnixServer,
    esc,
    page,
    parse_form,
    read_body,
    same_origin,
    send,
)
from service.store import Ledger, Store, today

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT / "scripts") not in sys.path:
    sys.path.insert(0, str(ROOT / "scripts"))

from atlas import contrib  # noqa: E402
from atlas.loader import yaml_rt  # noqa: E402

HTML = "text/html; charset=utf-8"
COLLECTION_OF = (
    "entries",
    "families",
    "tables",
    "rules",
    "map_rules",
    "references",
    "problems",
    "errata",
    "efforts",
)


def secret_of(state: Path) -> bytes:
    f = state / "mod-secret"
    if not f.exists():
        f.write_text(secrets.token_hex(32), encoding="ascii")
        f.chmod(0o600)
    return f.read_text(encoding="ascii").strip().encode()


def find_item(atlas_text: str, item_id: str) -> tuple[str, object] | None:
    doc = yaml_rt().load(atlas_text)
    for coll in COLLECTION_OF:
        for it in doc.get(coll) or []:
            if isinstance(it, dict) and it.get("id") == item_id:
                return coll, it
    return None


def skeleton(s: dict[str, Any], atlas_text: str) -> str:
    """A starting point for the moderator when there is no Claude draft: the item the submitter
    started from as a `replace`, else a new entry filled from the form."""
    y = yaml_rt()
    note = f"from submission #{s['id']}"
    if s.get("item"):
        found = find_item(atlas_text, s["item"])
        if found:
            coll, it = found
            buf = io.StringIO()
            y.dump(
                {
                    "changes": [
                        {"action": "replace", "collection": coll, "item": it}
                    ]
                },
                buf,
            )
            return (
                f"# {note}: the item the submitter started from, to amend\n"
                + buf.getvalue()
            )
    tgt = json.loads(s["target"]) if s.get("target") else {}
    src = json.loads(s["source"]) if s.get("source") else {}

    def flow(d: dict[str, Any]) -> CommentedMap:
        m = CommentedMap(d)
        m.fa.set_flow_style()
        return m

    # Built as data and dumped, never pasted into YAML text: what the submitter typed (atlas,
    # base, cells, value, locator) cannot change the document's structure.
    item = CommentedMap(
        [
            ("id", "TODO_new_id"),
            ("atlas", str(s.get("atlas") or "TODO")),
            ("title", "TODO"),
            ("target", flow(tgt if isinstance(tgt, dict) else {})),
            ("source", flow(src if isinstance(src, dict) else {})),
            ("base", flow({"id": str(s.get("base") or "TODO")})),
            ("level", "TODO"),
            ("group_kind", "TODO"),
            ("regime", "TODO"),
            ("status", str(s.get("proposed_status") or "TODO")),
            ("value", flow({"latex": str(s.get("proposed_value") or "")})),
            ("statement", "TODO"),
            ("techniques", CommentedSeq()),
            (
                "citations",
                CommentedSeq(
                    [
                        flow(
                            {
                                "ref": "TODO",
                                "locator": str(s.get("locator") or "TODO"),
                            }
                        )
                    ]
                ),
            ),
            (
                "verification",
                flow(
                    {
                        "level": "unverified",
                        "note": f"{note}; not yet checked against the source",
                    }
                ),
            ),
            ("lean", flow({"status": "none"})),
            ("added", today()),
        ]
    )
    item["techniques"].fa.set_flow_style()
    buf = io.StringIO()
    y.dump(
        {"changes": [{"action": "add", "collection": "entries", "item": item}]},
        buf,
    )
    return f"# {note}: fill in, then Validate\n" + buf.getvalue()


# what the page of a submission lists, where it is given
FIELDS = (
    "status",
    "created",
    "atlas",
    "target",
    "source",
    "base",
    "item",
    "reference",
    "ref_id",
    "description",
    "proposed_value",
    "proposed_status",
    "locator",
    "name",
    "email",
    "decided_at",
    "reason",
    "commit_sha",
    "error",
)


def _submitted(s: dict[str, Any]) -> str:
    dl = "".join(
        f"<dt>{k}</dt><dd>{esc(s[k])}</dd>" for k in FIELDS if s.get(k)
    )
    return (
        f'<h1>Submission #{s["id"]}</h1><dl class="fields">{dl}</dl>'
        '<p class="muted">Name and e-mail are private. The public list shows the reference and cell now, '
        "the rest after the decision; a name, if given, is shown as credit once accepted.</p>"
    )


def _draft_cost(meta: dict[str, Any]) -> str:
    """Model, price and searches of a draft, as far as it got."""
    if not meta.get("model"):
        return ""
    return (
        f" · {esc(meta.get('model'))} · ${meta.get('dollars', 0):.2f}"
        f" · {meta.get('web_fetches', 0)} fetches, {meta.get('web_searches', 0)} searches"
        + (" · served by the fallback model" if meta.get("fallback") else "")
    )


def _ledger_amount(r: dict[str, Any]) -> str:
    """Dollars of a settled draft, or the amount still booked for an open one."""
    if r["settled"]:
        return f"${r['dollars']:.2f}"
    return f"booked ${r['reserved']:.2f}"


def _ledger_who(r: dict[str, Any]) -> str:
    """The submission a row was booked for; 0 is the leads pipeline (scripts/leads/claude.py)."""
    return "leads pipeline" if not r["submission"] else f"#{r['submission']}"


class Mod:
    def __init__(
        self,
        store: Store,
        ledger: Ledger,
        repo: Path,
        secret: bytes,
        client_factory: Callable[[], Any],
        origin: str | None = None,
        cap: float = drafting.DAILY_CAP,
    ) -> None:
        self.store, self.ledger_db, self.repo, self.secret = (
            store,
            ledger,
            Path(repo),
            secret,
        )
        self.client_factory, self.origin, self.cap = client_factory, origin, cap
        self.threads: dict[int, threading.Thread] = {}
        for s in store.submissions(
            "pending"
        ):  # a draft cannot survive a restart of this process
            if s.get("draft_state") == "running":
                store.update_submission(
                    s["id"],
                    draft_state="interrupted (the moderation process restarted)",
                )

    # -- helpers --------------------------------------------------------------------------
    @property
    def schema(self) -> Path:
        return self.repo / "schema/atlas.schema.json"

    def atlas_text(self) -> str:
        return (self.repo / "data/atlas.yaml").read_text(encoding="utf-8")

    def csrf(self, action: str) -> str:
        return hmac.new(
            self.secret, action.encode(), hashlib.sha256
        ).hexdigest()[:32]

    def form(self, action: str, inner: str, label: str, cls: str = "") -> str:
        return (
            f'<form method="post" action="{esc(action)}" class="modform {cls}">'
            f'<input type="hidden" name="csrf" value="{self.csrf(action)}">{inner}'
            f'<button type="submit">{esc(label)}</button></form>'
        )

    def check(
        self, h: BaseHTTPRequestHandler, action: str
    ) -> dict[str, Any] | None:
        if not same_origin(h, self.origin):
            return None
        try:
            f = parse_form(read_body(h, 400_000))
        except BodyTooLarge:
            return None
        if not hmac.compare_digest(f.get("csrf", ""), self.csrf(action)):
            return None
        return f

    def out(
        self,
        h: BaseHTTPRequestHandler,
        title: str,
        body: str,
        status: int = 200,
        head: str = "",
    ) -> None:
        nav = (
            '<nav class="modnav"><a href="/mod/">Queue</a> · <a href="/mod/doubts">Doubts</a> · '
            '<a href="/mod/ledger">Claude ledger</a> · <a href="/submissions/">Public list</a></nav>'
        )
        send(h, status, page(title, nav + body, head=head), HTML)

    def redirect(self, h: BaseHTTPRequestHandler, to: str) -> None:
        send(h, 303, b"", HTML, {"Location": to})

    # -- pages ----------------------------------------------------------------------------
    def index(self, h: BaseHTTPRequestHandler) -> None:
        rows = self.store.submissions()
        groups: dict[str, list[dict[str, Any]]] = {}
        for s in rows:
            groups.setdefault(s["status"], []).append(s)
        spent = self.ledger_db.spent_today()
        body = [
            f"<h1>Moderation</h1><p>Claude drafts today: ${spent:.2f} of ${self.cap:.2f}.</p>"
        ]
        for st in ("pending", "failed", "accepted", "published", "rejected"):
            items = groups.get(st, [])
            body.append(f"<h2>{st.capitalize()} ({len(items)})</h2>")
            if not items:
                continue
            body.append(
                '<table class="modlist"><tr><th>#</th><th>Received</th><th>Atlas · cell</th><th>Reference</th><th>Draft</th></tr>'
            )
            for s in items:
                cell = " ".join(
                    x for x in (s["atlas"], s["target"], s["source"]) if x
                )
                body.append(
                    f'<tr><td><a href="/mod/s/{s["id"]}">#{s["id"]}</a></td><td>{esc(s["created"][:16])}</td>'
                    f"<td>{esc(cell)}</td><td>{esc(s['reference'][:120])}</td><td>{esc(drafting.short_state(s['draft_state'] or '')[:160])}</td></tr>"
                )
            body.append("</table>")
        self.out(h, "Moderation", "".join(body))

    def detail(
        self,
        h: BaseHTTPRequestHandler,
        sid: int,
        yaml_text: str | None = None,
        result_html: str = "",
    ) -> None:
        s = self.store.submission(sid)
        if not s:
            return self.out(h, "Not found", "<h1>Not found</h1>", 404)
        draft = json.loads(s["draft"]) if s.get("draft") else {}
        parts = [
            _submitted(s),
            "<h2>Claude draft</h2>",
            self.draft_section(s, draft),
        ]
        if s["status"] == "pending":
            if yaml_text is None:
                yaml_text = draft.get("yaml") or skeleton(s, self.atlas_text())
            parts += [
                f'<h2 id="contribution">Contribution</h2>{result_html}',
                self.contribution_form(sid, yaml_text),
                "<h2>Reject</h2>",
                self.form(
                    f"/mod/s/{sid}/reject",
                    '<label>Public reason<textarea name="reason" rows="3" required></textarea></label>',
                    "Reject",
                ),
            ]
        elif s.get("final_yaml"):
            parts.append(
                f'<h2>Accepted contribution</h2><pre class="yaml">{esc(s["final_yaml"])}</pre>'
            )
        if s["status"] == "failed":
            parts.append(
                self.form(f"/mod/s/{sid}/retry", "", "Retry publishing")
            )
        running = s.get("draft_state") == "running"
        head = '<meta http-equiv="refresh" content="5">' if running else ""
        return self.out(h, f"Submission #{sid}", "".join(parts), head=head)

    def draft_section(self, s: dict[str, Any], draft: dict[str, Any]) -> str:
        """What Claude made of a submission, and the button to ask for a draft."""
        state = s.get("draft_state") or ""
        if state == "running":
            return "<p>Claude is reading the source. This page reloads every 5 seconds.</p>"
        meta = json.loads(s["draft_meta"]) if s.get("draft_meta") else {}
        parts = []
        if state:
            parts.append(
                f"<p>State: <strong>{esc(drafting.short_state(state))}</strong>"
                f"{_draft_cost(meta)}</p>"
            )
            hint = drafting.explain_state(state)
            if hint:
                parts.append(f'<p class="hint">{esc(hint)}</p>')
            if drafting.short_state(state) != state:
                parts.append(
                    "<details><summary>The API's full answer</summary>"
                    f'<pre class="notes">{esc(state)}</pre></details>'
                )
        if meta.get("context"):
            parts.append(
                '<p class="muted">What the draft saw of the dataset: '
                f"{esc(draft_context.summary(meta['context']))}.</p>"
            )
        if draft.get("notes"):
            parts.append(f'<pre class="notes">{esc(draft["notes"])}</pre>')
        if meta.get("sources"):
            sources = ", ".join(esc(u) for u in meta["sources"])
            parts.append(f"<p>Fetched: {sources}</p>")
        if s["status"] == "pending":
            left = self.cap - self.ledger_db.spent_today()
            parts += [
                self.form(
                    f"/mod/s/{s['id']}/draft",
                    "",
                    "Draft again with Claude" if draft else "Draft with Claude",
                ),
                (
                    '<p class="muted">Sends the submission (not name or e-mail), an excerpt of the dataset '
                    "(the item, the items naming the same source or the item, their references, the atlas's "
                    "other items, every id), the schema and the "
                    f"conventions to {drafting.MODEL}; it may fetch the cited paper. About $0.30–1.50; "
                    f"${max(left, 0):.2f} left today.</p>"
                ),
            ]
        return "".join(parts)

    def contribution_form(self, sid: int, text: str) -> str:
        """The YAML to edit, validate and accept. Accepting submits the same form with a token of its own."""
        validate, accept = f"/mod/s/{sid}/validate", f"/mod/s/{sid}/accept"
        return (
            f'<form method="post" class="modform" action="{validate}#contribution">'
            f'<input type="hidden" name="csrf" value="{self.csrf(validate)}">'
            f'<textarea name="yaml" rows="30" spellcheck="false" class="yaml">{esc(text)}</textarea>'
            '<fieldset class="readcheck"><legend>Verification above <code>unverified</code></legend>'
            '<p class="muted">Only needed if an item in the YAML says <code>citation_checked</code> '
            "(the one rule of CLAUDE.md). The note goes into docs/VERIFICATION.md "
            "with the commit.</p>"
            '<label><input type="checkbox" name="read_locator" value="yes"> I read each cited statement at its '
            "locator in the source, for every item marked above <code>unverified</code>.</label>"
            '<label>What was read (source version, theorem/table, pages)<textarea name="read_note" rows="3"></textarea></label>'
            "</fieldset>"
            '<div class="buttons"><button type="submit">Validate</button>'
            f'<button type="submit" formaction="{accept}#contribution" name="csrf2" value="{self.csrf(accept)}">'
            "Validate and accept</button></div></form>"
        )

    def validate(self, text: str) -> tuple[bool, str, contrib.Result | None]:
        before = self.atlas_text()
        try:
            r = contrib.apply(before, text, self.schema)
        except contrib.ContributionError as ex:
            return (
                False,
                f'<div class="finding error">Cannot apply: {esc(ex)}</div>',
                None,
            )
        rows = "".join(
            f'<li class="{esc(f["severity"])}"><code>{esc(f["code"])}</code> line {f["line"]} '
            f"{esc(f['path'])}: {esc(f['message'])}</li>"
            for f in r.findings
        )
        diff = "".join(
            difflib.unified_diff(
                before.splitlines(True),
                r.text.splitlines(True),
                "data/atlas.yaml",
                "data/atlas.yaml (after)",
                n=2,
            )
        )
        verdict = (
            '<p class="ok">Valid: no errors.</p>'
            if r.ok
            else f'<p class="error">{len(r.errors)} error(s): not accepted.</p>'
        )
        applied = ", ".join(f"{a} {c}/{i}" for a, c, i in r.applied)
        html_ = (
            f'<div class="result">{verdict}<p>Changes: {esc(applied)}</p>'
            + (f'<ul class="findings">{rows}</ul>' if rows else "")
            + f'<details open><summary>Diff</summary><pre class="diff">{esc(diff[:200_000])}</pre></details></div>'
        )
        return r.ok, html_, r

    # -- actions ----------------------------------------------------------------------------
    def post(self, h: BaseHTTPRequestHandler, path: str) -> None:
        m = re.fullmatch(
            r"/mod/s/(\d+)/(draft|validate|accept|reject|retry)", path
        )
        if m:
            return self.post_submission(h, path, int(m.group(1)), m.group(2))
        m = re.fullmatch(r"/mod/doubts/(reason|show|discard|resolve)", path)
        if not m:
            return self.out(h, "Not found", "<h1>Not found</h1>", 404)
        f = self.check(h, path)
        if f is None:
            return self.out(h, "Refused", "<h1>Refused</h1>", 403)
        self.change_doubts(m.group(1), f)
        return self.redirect(h, "/mod/doubts")

    def post_submission(
        self, h: BaseHTTPRequestHandler, path: str, sid: int, act: str
    ) -> None:
        s = self.store.submission(sid)
        if not s:
            return self.out(h, "Not found", "<h1>Not found</h1>", 404)
        # the accept button submits the validate form with a second token
        f = (
            self.check_accept(h, sid)
            if act == "accept"
            else self.check(h, path)
        )
        if f is None:
            return self.out(
                h,
                "Refused",
                "<h1>Refused</h1><p>Stale or foreign form.</p>",
                403,
            )
        getattr(self, "do_" + act)(h, s, f)
        return None

    def change_doubts(self, act: str, f: dict[str, Any]) -> None:
        if act == "resolve":
            resolution = (f.get("resolution") or "").strip()
            if f.get("key") and resolution:
                self.store.resolve_doubts(f["key"], resolution[:2000])
            return
        if not (f.get("id") or "").isdigit():
            return
        doubt = int(f["id"])
        if act == "reason":
            self.store.set_reason_public(doubt, f.get("public") == "1")
        elif act == "show":
            self.store.show_doubt(doubt)
        else:
            self.store.discard_doubt(doubt)

    def check_accept(
        self, h: BaseHTTPRequestHandler, sid: int
    ) -> dict[str, Any] | None:
        if not same_origin(h, self.origin):
            return None
        try:
            f = parse_form(read_body(h, 400_000))
        except BodyTooLarge:
            return None
        if not hmac.compare_digest(
            f.get("csrf2", ""), self.csrf(f"/mod/s/{sid}/accept")
        ):
            return None
        return f

    def do_draft(
        self, h: BaseHTTPRequestHandler, s: dict[str, Any], f: dict[str, Any]
    ) -> None:
        sid = s["id"]
        t = self.threads.get(sid)
        if (
            s["status"] != "pending"
            or (t and t.is_alive())
            or s.get("draft_state") == "running"
        ):
            return self.redirect(h, f"/mod/s/{sid}")
        t = threading.Thread(
            target=drafting.run,
            args=(
                self.store,
                self.ledger_db,
                sid,
                self.repo,
                self.client_factory,
                self.cap,
            ),
            daemon=True,
        )
        self.threads[sid] = t
        self.store.update_submission(sid, draft_state="running")
        t.start()
        return self.redirect(h, f"/mod/s/{sid}")

    def do_validate(
        self, h: BaseHTTPRequestHandler, s: dict[str, Any], f: dict[str, Any]
    ) -> None:
        _, html_, _ = self.validate(f.get("yaml", ""))
        return self.detail(h, s["id"], f.get("yaml", ""), html_)

    def do_accept(
        self, h: BaseHTTPRequestHandler, s: dict[str, Any], f: dict[str, Any]
    ) -> None:
        if s["status"] != "pending":
            return self.redirect(h, f"/mod/s/{s['id']}")
        ok, html_, r = self.validate(f.get("yaml", ""))
        if not ok or r is None:
            return self.detail(h, s["id"], f.get("yaml", ""), html_)
        raised = contrib.verified_items(f["yaml"])
        note = (f.get("read_note") or "").strip()
        if raised and (f.get("read_locator") != "yes" or not note):
            msg = (
                '<div class="result"><p class="error">Not accepted: '
                + esc(", ".join(f"{i} ({lvl})" for i, lvl in raised))
                + " would be marked above <code>unverified</code>. Tick that you read each cited statement at its "
                "locator and say what was read, or set the items to <code>unverified</code>.</p></div>"
            )
            return self.detail(h, s["id"], f.get("yaml", ""), msg + html_)
        self.store.decide(s["id"], "accepted", None, f["yaml"])
        self.store.update_submission(
            s["id"],
            applied=json.dumps(r.applied),
            read_note=note[:4000] if raised else None,
        )
        return self.redirect(h, f"/mod/s/{s['id']}")

    def do_reject(
        self, h: BaseHTTPRequestHandler, s: dict[str, Any], f: dict[str, Any]
    ) -> None:
        reason = (f.get("reason") or "").strip()
        if s["status"] == "pending" and reason:
            self.store.decide(s["id"], "rejected", reason[:2000])
        return self.redirect(h, f"/mod/s/{s['id']}")

    def do_retry(
        self, h: BaseHTTPRequestHandler, s: dict[str, Any], f: dict[str, Any]
    ) -> None:
        if s["status"] == "failed":
            self.store.update_submission(s["id"], status="accepted", error=None)
        return self.redirect(h, f"/mod/s/{s['id']}")

    def doubts(self, h: BaseHTTPRequestHandler) -> None:
        open_: dict[str, list[dict[str, Any]]] = {}
        done: list[dict[str, Any]] = []
        for v in self.store.vote_list("doubt", moderation=True):
            (
                done if v["resolved_at"] else open_.setdefault(v["key"], [])
            ).append(v)
        parts = [
            (
                "<h1>Doubts</h1><p>Open doubts by statement. A doubt is counted and listed in public only once you "
                "show it; until then nobody but you sees it. Discard spam. A reason is free text from anyone: it stays "
                "private until you publish it, also on a shown doubt. Resolve a statement's doubts once they are cleared "
                "(the item fixed, or the source re-read); the resolution is public on the doubts page.</p>"
            )
        ]

        def idform(vid: int, action: str, label: str, extra: str = "") -> str:
            return self.form(
                action,
                f'<input type="hidden" name="id" value="{vid}">' + extra,
                label,
                "inline",
            )

        def reason_row(v: dict[str, Any]) -> str:
            moderation = (
                '<span class="badge">shown</span>'
                if v["shown"]
                else '<span class="badge">waiting</span>'
                + idform(v["id"], "/mod/doubts/show", "Show")
                + idform(v["id"], "/mod/doubts/discard", "Discard")
            )
            if not v["reason"]:
                return f"<li>{esc(v['updated'][:10])} {moderation}: (no reason given)</li>"
            flip = "Hide reason" if v["reason_public"] else "Publish reason"
            state = "reason public" if v["reason_public"] else "reason private"
            return (
                f'<li>{esc(v["updated"][:10])} {moderation} <span class="badge">{state}</span> {esc(v["reason"])}'
                + idform(
                    v["id"],
                    "/mod/doubts/reason",
                    flip,
                    f'<input type="hidden" name="public" value="{0 if v["reason_public"] else 1}">',
                )
                + "</li>"
            )

        for key, vs in sorted(open_.items(), key=lambda kv: -len(kv[1])):
            parts.append(
                f"<h3><code>{esc(key)}</code> · {len(vs)}"
                + (
                    f" · {sum(1 for v in vs if not v['shown'])} waiting"
                    if any(not v["shown"] for v in vs)
                    else ""
                )
                + "</h3>"
                f"<ul>{''.join(reason_row(v) for v in vs)}</ul>"
                + self.form(
                    "/mod/doubts/resolve",
                    f'<input type="hidden" name="key" value="{esc(key)}">'
                    '<label>Resolution (public)<textarea name="resolution" rows="2" required></textarea></label>',
                    "Resolve these doubts",
                )
            )
        if not open_:
            parts.append("<p>No open doubts.</p>")
        parts.append(
            f"<h2>Resolved ({len(done)})</h2><ul>"
            + "".join(
                f"<li><code>{esc(v['key'])}</code> {esc(v['resolved_at'][:10])}: {esc(v['resolution'])}"
                + (
                    f' <span class="muted">(reason, {"public" if v["reason_public"] else "private"}: {esc(v["reason"])})</span>'
                    if v["reason"]
                    else ""
                )
                + "</li>"
                for v in done
            )
            + "</ul>"
        )
        self.out(h, "Doubts", "".join(parts))

    def ledger(self, h: BaseHTTPRequestHandler) -> None:
        rows = self.ledger_db.rows()
        t = "".join(
            f"<tr><td>{esc(r['created'][:16])}</td><td>{_ledger_who(r)}</td><td>{esc(r['model'])}</td>"
            f"<td>{_ledger_amount(r)}</td>"
            f"<td>{r['input_tokens'] or 0}/{r['cache_read'] or 0}/{r['cache_write'] or 0}/{r['output_tokens'] or 0}</td>"
            f"<td>{r['web_fetches'] or 0}/{r['web_searches'] or 0}</td><td>{esc(r['note'] or '')}</td></tr>"
            for r in rows
        )
        self.out(
            h,
            "Claude ledger",
            f"<h1>Claude ledger</h1><p>Today ${self.ledger_db.spent_today():.2f} of ${self.cap:.2f} (hard cap, UTC day).</p>"
            '<table class="modlist"><tr><th>When</th><th>Submission</th><th>Model</th><th>Cost</th>'
            f"<th>Tokens in/cache read/cache write/out</th><th>Fetches/searches</th><th>Note</th></tr>{t}</table>",
        )

    def get(self, h: BaseHTTPRequestHandler, path: str) -> None:
        if path in ("/mod", "/mod/"):
            return self.index(h)
        m = re.fullmatch(r"/mod/s/(\d+)", path)
        if m:
            return self.detail(h, int(m.group(1)))
        if path == "/mod/doubts":
            return self.doubts(h)
        if path == "/mod/ledger":
            return self.ledger(h)
        return self.out(h, "Not found", "<h1>Not found</h1>", 404)


def make_handler(mod: Mod) -> type[BaseHTTPRequestHandler]:
    class Handler(BaseHTTPRequestHandler):
        timeout = HANDLER_TIMEOUT

        def version_string(self) -> str:
            return "spheres"

        def log_message(self, *args: Any) -> None:
            pass

        def do_GET(self) -> None:
            return mod.get(self, urllib.parse.urlsplit(self.path).path)

        def do_POST(self) -> None:
            return mod.post(self, urllib.parse.urlsplit(self.path).path)

    return Handler


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--state", type=Path, required=True)
    ap.add_argument(
        "--repo",
        type=Path,
        required=True,
        help="the publisher's clone; read-only here",
    )
    ap.add_argument("--port", type=int, default=4325)
    ap.add_argument(
        "--socket",
        type=Path,
        default=None,
        help="a socket file instead of the port (on the server)",
    )
    ap.add_argument("--origin", default=None)
    ap.add_argument("--anthropic-key-file", type=Path, default=None)
    ap.add_argument(
        "--ledger",
        type=Path,
        default=None,
        help="the cost ledger, shared with the leads pipeline (default: STATE/ledger.db)",
    )
    ap.add_argument("--cap", type=float, default=drafting.DAILY_CAP)
    args = ap.parse_args(argv)
    args.state.mkdir(parents=True, exist_ok=True)
    store = Store(args.state / "spheres.db")
    ledger = Ledger(args.ledger or args.state / "ledger.db")
    moved = ledger.adopt(store.path)  # once, after the split of 2026-12-21
    if moved:
        print(
            f"spheres mod: moved {moved} ledger rows out of spheres.db",
            file=sys.stderr,
        )
    mod = Mod(
        store,
        ledger,
        args.repo,
        secret_of(args.state),
        drafting.anthropic_client_factory(args.anthropic_key_file),
        args.origin,
        args.cap,
    )
    srv: BoundedServer
    if args.socket:
        srv = BoundedUnixServer(str(args.socket), make_handler(mod), at_once=8)
    else:
        srv = BoundedServer(
            ("127.0.0.1", args.port), make_handler(mod), at_once=8
        )
    print(
        f"spheres mod on {args.socket or f'127.0.0.1:{args.port}'}",
        file=sys.stderr,
    )
    srv.serve_forever()
    return 0


if __name__ == "__main__":
    sys.exit(main())
